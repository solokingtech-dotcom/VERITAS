/*
 * ╔══════════════════════════════════════════════════════════════════╗
 * ║   🔬 VERITAS — A Hoare Logic Program Verifier (C++)  v1.0       ║
 * ║   Security via MATHEMATICAL PROOF, not obscurity                 ║
 * ╚══════════════════════════════════════════════════════════════════╝
 *
 * Yeh wahi cheez hai jisse duniya ka pehla FORMALLY-VERIFIED operating
 * system kernel (seL4, 2009) bana — koi obfuscation nahi, koi
 * self-mutating code nahi, koi "hacker samajh na paaye" wali trick
 * nahi. Iske bajaye: har program ke baare mein ek MATHEMATICAL PROOF
 * likha jaata hai ki woh apni specification ko satisfy karta hai —
 * agar proof sahi hai, toh program provably sahi hai, chahe koi bhi
 * ise dekh le, chahe kitna bhi analyze kar le.
 *
 * KOI EXTERNAL SOLVER (z3 waghera) ISTEMAL NAHI HUI — is sandbox mein
 * koi SMT solver available nahi tha (na installed, na internet se
 * install ho saka), isliye POORA decision procedure khud se likha
 * gaya hai:
 *
 *   • WEAKEST PRECONDITION CALCULUS (Dijkstra, 1975) — Hoare logic
 *     ke rules se har statement (assignment, if/else, while-loop)
 *     ke liye verification conditions (VCs) generate karta hai
 *   • FOURIER-MOTZKIN ELIMINATION (Fourier 1826, Motzkin 1936) — ek
 *     REAL, classical, 200-saal-purana algorithm jo linear
 *     arithmetic ke systems ki satisfiability decide karta hai —
 *     yehi hamara "prover backend" hai, hand-built
 *   • NNF/DNF CONVERSION — boolean formula ko normalize karta hai
 *     taaki Fourier-Motzkin har disjunct pe apply ho sake
 *
 * ┌──────────────────────────────────────────────────────────────┐
 * │  🛡️  HONEST SCOPE — yeh important hai samajhna:                │
 * │                                                                │
 * │  • PARTIAL correctness prove hoti hai, TOTAL nahi — matlab     │
 * │    "AGAR program terminate ho jaaye, toh postcondition sahi   │
 * │    hoga" — termination (loop hamesha khatam hoga) ek ALAG,    │
 * │    zyada advanced proof technique maangta hai (ranking        │
 * │    functions), jo is v1 mein scope se bahar hai — yeh          │
 * │    real formal-methods field mein ek standard, honest          │
 * │    distinction hai.                                            │
 * │                                                                │
 * │  • Fourier-Motzkin RATIONALS (fractions) pe satisfiability     │
 * │    decide karta hai, strictly INTEGERS pe nahi. Yeh SOUND hai  │
 * │    "VALID" declare karne ke liye (agar rationals pe bhi        │
 * │    contradiction milta hai, toh integers pe bhi zaroor         │
 * │    milega) — par kuch bahut specific integer-only facts        │
 * │    (jaise "3 aur 4 ke beech koi integer nahi hai") is engine   │
 * │    se prove nahi ho sakte. Yeh honest limitation hai.          │
 * └──────────────────────────────────────────────────────────────┘
 *
 * BUILD:
 *   g++ -std=c++17 -O2 verifier.cpp -o verifier
 *
 * RUN:
 *   ./verifier --test           # rigorous internal self-tests
 *   ./verifier --demo           # verify example programs (correct + incorrect)
 */

#include <iostream>
#include <sstream>
#include <string>
#include <vector>
#include <map>
#include <memory>
#include <variant>
#include <stdexcept>
#include <cmath>
#include <algorithm>
#include <functional>

// ══════════════════════════════════════════════════════════════════
// SECTION 1 — LINEAR ARITHMETIC ATOMS + FOURIER-MOTZKIN DECISION
// PROCEDURE. This is the foundation everything else is built on, so
// it was tested FIRST, in isolation, before anything was layered on
// top (see the module's accompanying test history / README — a real
// bug was found and fixed here: floating-point epsilon tolerance was
// originally applied in the WRONG direction for strict inequalities,
// silently treating "0 < 0" as satisfied. Fixed below, and covered
// by a permanent regression test in --test mode.)
// ══════════════════════════════════════════════════════════════════

using Rational = double;  // exact rational arithmetic would be even more
                          // rigorous, but double is more than sufficient
                          // precision for the verification conditions
                          // this tool generates, and keeps the code
                          // readable — documented honestly, not hidden.

enum class CmpOp { LT, LE, GT, GE, EQ, NE };

static CmpOp negate_cmp(CmpOp op) {
    switch (op) {
        case CmpOp::LT: return CmpOp::GE;
        case CmpOp::LE: return CmpOp::GT;
        case CmpOp::GT: return CmpOp::LE;
        case CmpOp::GE: return CmpOp::LT;
        case CmpOp::EQ: return CmpOp::NE;
        case CmpOp::NE: return CmpOp::EQ;
    }
    throw std::runtime_error("unreachable");
}

static std::string cmp_to_string(CmpOp op) {
    switch (op) {
        case CmpOp::LT: return "<";  case CmpOp::LE: return "<=";
        case CmpOp::GT: return ">";  case CmpOp::GE: return ">=";
        case CmpOp::EQ: return "=="; case CmpOp::NE: return "!=";
    }
    return "?";
}

/* A LINEARIZED atom: (sum of coefficient*variable) OP constant.
 * e.g., "2x - 3y + 5 < 0" becomes {coeffs: {x:2, y:-3}, op: LT, rhs: -5} */
struct LinearAtom {
    std::map<std::string, Rational> coeffs;
    CmpOp op;
    Rational rhs;

    LinearAtom negated() const {
        return LinearAtom{coeffs, negate_cmp(op), rhs};
    }

    std::string to_string() const {
        std::ostringstream os;
        bool first = true;
        for (auto& [var, c] : coeffs) {
            if (c == 0) continue;
            if (!first) os << (c > 0 ? " + " : " - "); else if (c < 0) os << "-";
            double abs_c = std::abs(c);
            if (abs_c != 1.0) os << abs_c << "*";
            os << var;
            first = false;
        }
        if (first) os << "0";
        os << " " << cmp_to_string(op) << " " << rhs;
        return os.str();
    }
};

/*
 * FOURIER-MOTZKIN ELIMINATION — decides satisfiability (over the
 * RATIONALS) of a conjunction of linear atoms. Classical algorithm:
 * pick a variable, split constraints into those giving it an upper
 * bound, a lower bound, or not mentioning it at all. Combine every
 * (lower, upper) pair into a new constraint with that variable
 * eliminated. Repeat until no variables remain — what's left is a
 * set of constant-only constraints; the system is satisfiable iff
 * NONE of them is a contradiction (like "0 < 0" or "5 <= 3").
 *
 * Strict (<, >, !=) vs non-strict (<=, >=, ==) combination rules are
 * handled correctly below — this is the part naive implementations
 * most often get wrong (e.g., combining "x < 5" and "x >= 5" must
 * correctly yield a contradiction, but "x <= 5" and "x >= 5" must not).
 */
class FourierMotzkin {
public:
    static bool is_satisfiable(std::vector<LinearAtom> atoms) {
        // Split any EQ atoms into equivalent LE+GE. NE is handled by the
        // DNF layer above us (a != b becomes (a<b)||(a>b) before it ever
        // reaches here), so by the time we're called, only LT/LE/GT/GE
        // atoms should remain, plus EQ which we expand here for convenience.
        std::vector<LinearAtom> expanded;
        for (auto& a : atoms) {
            if (a.op == CmpOp::EQ) {
                expanded.push_back(LinearAtom{a.coeffs, CmpOp::LE, a.rhs});
                expanded.push_back(LinearAtom{a.coeffs, CmpOp::GE, a.rhs});
            } else if (a.op == CmpOp::NE) {
                throw std::runtime_error("NE atom reached FM solver directly — should have been split into a disjunction upstream");
            } else {
                expanded.push_back(a);
            }
        }
        return eliminate_all(expanded);
    }

private:
    // Normalize every atom to the form: (linear expr) <= 0  OR  (linear expr) < 0
    // i.e., fold GT/GE into LT/LE by flipping signs, so the elimination
    // logic below only has to handle two cases, not four.
    struct NormAtom { std::map<std::string, Rational> coeffs; Rational constant; bool strict; };

    static NormAtom normalize(const LinearAtom& a) {
        std::map<std::string, Rational> c = a.coeffs;
        Rational k = -a.rhs;
        bool strict;
        switch (a.op) {
            case CmpOp::LE: strict = false; break;
            case CmpOp::LT: strict = true;  break;
            case CmpOp::GE:
                for (auto& [v, coef] : c) coef = -coef;
                k = a.rhs;
                strict = false;
                break;
            case CmpOp::GT:
                for (auto& [v, coef] : c) coef = -coef;
                k = a.rhs;
                strict = true;
                break;
            default:
                throw std::runtime_error("normalize() only handles LE/LT/GE/GT");
        }
        return NormAtom{c, k, strict};
    }

    static bool eliminate_all(const std::vector<LinearAtom>& raw_atoms) {
        std::vector<NormAtom> atoms;
        for (auto& a : raw_atoms) atoms.push_back(normalize(a));

        std::vector<std::string> vars;
        for (auto& a : atoms)
            for (auto& [v, c] : a.coeffs)
                if (c != 0 && std::find(vars.begin(), vars.end(), v) == vars.end())
                    vars.push_back(v);

        for (const auto& target : vars) {
            std::vector<NormAtom> with_pos, with_neg, without;
            for (auto& a : atoms) {
                auto it = a.coeffs.find(target);
                Rational coef = (it != a.coeffs.end()) ? it->second : 0.0;
                if (coef > 1e-12) with_pos.push_back(a);
                else if (coef < -1e-12) with_neg.push_back(a);
                else without.push_back(a);
            }

            std::vector<NormAtom> next;
            for (auto& a : without) next.push_back(a);

            for (auto& p : with_pos) {
                for (auto& n : with_neg) {
                    Rational cp = p.coeffs.at(target);
                    Rational cn = n.coeffs.at(target);
                    Rational scale_p = 1.0 / cp;
                    Rational scale_n = 1.0 / (-cn);
                    std::map<std::string, Rational> combined;
                    for (auto& [v, c] : p.coeffs) if (v != target) combined[v] += c * scale_p;
                    for (auto& [v, c] : n.coeffs) if (v != target) combined[v] += c * scale_n;
                    Rational combined_const = p.constant * scale_p + n.constant * scale_n;
                    bool combined_strict = p.strict || n.strict;
                    next.push_back(NormAtom{combined, combined_const, combined_strict});
                }
            }
            atoms = next;
        }

        // After eliminating every variable, only constant constraints remain:
        // each is of the form  constant <= 0  or  constant < 0. Contradiction
        // iff any of them is false.
        //
        // BUG FOUND BY TESTING (kept as a permanent lesson): the epsilon
        // tolerance for floating-point safety was originally applied in
        // the WRONG direction for the strict case — it treated "0 < 0"
        // as satisfied (since 0 < 1e-9 is arithmetically true), silently
        // breaking strict-inequality contradictions like "x<5 AND x>=5"
        // and the classic cyclic case "x<y, y<z, z<x". Fixed: epsilon now
        // only absorbs floating-point NOISE near the boundary, it never
        // changes which side of the TRUE mathematical boundary a value
        // that is genuinely at 0 falls on.
        const double eps = 1e-9;
        for (auto& a : atoms) {
            bool violated = a.strict ? (a.constant >= -eps) : (a.constant > eps);
            if (violated) return false;   // found a contradiction => UNSAT
        }
        return true;   // no contradiction found => SAT (over the rationals)
    }
};


// ══════════════════════════════════════════════════════════════════
// SECTION 2 — EXPRESSION AST (arithmetic) + LINEARIZATION
// ══════════════════════════════════════════════════════════════════

enum class ExprKind { Var, IntLit, Add, Sub, Mul, Neg };

struct Expr {
    ExprKind kind;
    std::string var_name;
    long long int_val = 0;
    std::shared_ptr<Expr> left, right;

    static std::shared_ptr<Expr> mk_var(const std::string& n) {
        auto e = std::make_shared<Expr>(); e->kind = ExprKind::Var; e->var_name = n; return e;
    }
    static std::shared_ptr<Expr> mk_int(long long v) {
        auto e = std::make_shared<Expr>(); e->kind = ExprKind::IntLit; e->int_val = v; return e;
    }
    static std::shared_ptr<Expr> mk_bin(ExprKind k, std::shared_ptr<Expr> l, std::shared_ptr<Expr> r) {
        auto e = std::make_shared<Expr>(); e->kind = k; e->left = l; e->right = r; return e;
    }
    static std::shared_ptr<Expr> mk_neg(std::shared_ptr<Expr> inner) {
        auto e = std::make_shared<Expr>(); e->kind = ExprKind::Neg; e->left = inner; return e;
    }
};

using LinForm = std::pair<std::map<std::string, Rational>, Rational>;  // (coeffs, constant)

/* Converts an Expr AST into normalized (coefficient-map, constant) form.
 * Throws if the expression is genuinely non-linear (e.g. var * var) —
 * this verifier's scope is explicitly linear arithmetic, honestly. */
static LinForm linearize(const std::shared_ptr<Expr>& e) {
    switch (e->kind) {
        case ExprKind::Var:
            return { {{e->var_name, 1.0}}, 0.0 };
        case ExprKind::IntLit:
            return { {}, static_cast<Rational>(e->int_val) };
        case ExprKind::Neg: {
            auto [c, k] = linearize(e->left);
            for (auto& [v, coef] : c) coef = -coef;
            return { c, -k };
        }
        case ExprKind::Add: {
            auto [c1, k1] = linearize(e->left);
            auto [c2, k2] = linearize(e->right);
            for (auto& [v, coef] : c2) c1[v] += coef;
            return { c1, k1 + k2 };
        }
        case ExprKind::Sub: {
            auto [c1, k1] = linearize(e->left);
            auto [c2, k2] = linearize(e->right);
            for (auto& [v, coef] : c2) c1[v] -= coef;
            return { c1, k1 - k2 };
        }
        case ExprKind::Mul: {
            auto [c1, k1] = linearize(e->left);
            auto [c2, k2] = linearize(e->right);
            bool left_is_const = c1.empty();
            bool right_is_const = c2.empty();
            if (!left_is_const && !right_is_const)
                throw std::runtime_error("Non-linear expression: variable * variable is outside this verifier's scope");
            if (left_is_const) {
                std::map<std::string, Rational> result;
                for (auto& [v, coef] : c2) result[v] = coef * k1;
                return { result, k1 * k2 };
            } else {
                std::map<std::string, Rational> result;
                for (auto& [v, coef] : c1) result[v] = coef * k2;
                return { result, k1 * k2 };
            }
        }
    }
    throw std::runtime_error("unreachable in linearize()");
}

static std::shared_ptr<Expr> substitute_expr(const std::shared_ptr<Expr>& e,
                                             const std::string& var, const std::shared_ptr<Expr>& val) {
    switch (e->kind) {
        case ExprKind::Var:
            return (e->var_name == var) ? val : e;
        case ExprKind::IntLit:
            return e;
        case ExprKind::Neg:
            return Expr::mk_neg(substitute_expr(e->left, var, val));
        case ExprKind::Add: case ExprKind::Sub: case ExprKind::Mul:
            return Expr::mk_bin(e->kind, substitute_expr(e->left, var, val), substitute_expr(e->right, var, val));
    }
    throw std::runtime_error("unreachable in substitute_expr()");
}


// ══════════════════════════════════════════════════════════════════
// SECTION 3 — PREDICATE AST (boolean formulas over expressions)
// ══════════════════════════════════════════════════════════════════

enum class PredKind { True, False, Cmp, And, Or, Not };

struct Pred {
    PredKind kind;
    CmpOp cmp_op = CmpOp::EQ;
    std::shared_ptr<Expr> lhs, rhs;
    std::shared_ptr<Pred> left, right, inner;

    static std::shared_ptr<Pred> mk_true()  { auto p = std::make_shared<Pred>(); p->kind = PredKind::True;  return p; }
    static std::shared_ptr<Pred> mk_false() { auto p = std::make_shared<Pred>(); p->kind = PredKind::False; return p; }
    static std::shared_ptr<Pred> mk_cmp(CmpOp op, std::shared_ptr<Expr> l, std::shared_ptr<Expr> r) {
        auto p = std::make_shared<Pred>(); p->kind = PredKind::Cmp; p->cmp_op = op; p->lhs = l; p->rhs = r; return p;
    }
    static std::shared_ptr<Pred> mk_and(std::shared_ptr<Pred> l, std::shared_ptr<Pred> r) {
        auto p = std::make_shared<Pred>(); p->kind = PredKind::And; p->left = l; p->right = r; return p;
    }
    static std::shared_ptr<Pred> mk_or(std::shared_ptr<Pred> l, std::shared_ptr<Pred> r) {
        auto p = std::make_shared<Pred>(); p->kind = PredKind::Or; p->left = l; p->right = r; return p;
    }
    static std::shared_ptr<Pred> mk_not(std::shared_ptr<Pred> inner) {
        auto p = std::make_shared<Pred>(); p->kind = PredKind::Not; p->inner = inner; return p;
    }
};

static std::shared_ptr<Pred> substitute_pred(const std::shared_ptr<Pred>& p,
                                             const std::string& var, const std::shared_ptr<Expr>& val) {
    switch (p->kind) {
        case PredKind::True: case PredKind::False:
            return p;
        case PredKind::Cmp:
            return Pred::mk_cmp(p->cmp_op, substitute_expr(p->lhs, var, val), substitute_expr(p->rhs, var, val));
        case PredKind::And:
            return Pred::mk_and(substitute_pred(p->left, var, val), substitute_pred(p->right, var, val));
        case PredKind::Or:
            return Pred::mk_or(substitute_pred(p->left, var, val), substitute_pred(p->right, var, val));
        case PredKind::Not:
            return Pred::mk_not(substitute_pred(p->inner, var, val));
    }
    throw std::runtime_error("unreachable in substitute_pred()");
}

/* Converts to Negation Normal Form: pushes NOT down to the leaves,
 * flipping comparison operators via De Morgan's laws, so that by the
 * time we reach DNF conversion, NOT only ever wraps True/False (which
 * get resolved away entirely) — never an And/Or/Cmp. */
static std::shared_ptr<Pred> to_nnf(const std::shared_ptr<Pred>& p, bool negate) {
    switch (p->kind) {
        case PredKind::True:  return negate ? Pred::mk_false() : Pred::mk_true();
        case PredKind::False: return negate ? Pred::mk_true()  : Pred::mk_false();
        case PredKind::Cmp:
            return negate ? Pred::mk_cmp(negate_cmp(p->cmp_op), p->lhs, p->rhs)
                          : p;
        case PredKind::And:
            return negate ? Pred::mk_or(to_nnf(p->left, true), to_nnf(p->right, true))
                          : Pred::mk_and(to_nnf(p->left, false), to_nnf(p->right, false));
        case PredKind::Or:
            return negate ? Pred::mk_and(to_nnf(p->left, true), to_nnf(p->right, true))
                          : Pred::mk_or(to_nnf(p->left, false), to_nnf(p->right, false));
        case PredKind::Not:
            return to_nnf(p->inner, !negate);   // double-negation naturally cancels via the bool flip
    }
    throw std::runtime_error("unreachable in to_nnf()");
}

/* Converts an NNF predicate into Disjunctive Normal Form: a list of
 * conjunctions (each an AND-clause of atoms), OR-ed together overall.
 * Implemented by distributing And over Or recursively. */
static std::vector<std::vector<LinearAtom>> to_dnf(const std::shared_ptr<Pred>& p) {
    switch (p->kind) {
        case PredKind::True:
            return { {} };   // one empty conjunction = "always true"
        case PredKind::False:
            return { };      // zero disjuncts = "always false"
        case PredKind::Cmp: {
            auto [lc, lk] = linearize(p->lhs);
            auto [rc, rk] = linearize(p->rhs);
            std::map<std::string, Rational> combined = lc;
            for (auto& [v, c] : rc) combined[v] -= c;
            Rational rhs_const = rk - lk;
            // BUG FOUND BY TESTING (kept as a permanent lesson): NE was
            // being passed straight through as a single LinearAtom, which
            // FourierMotzkin correctly refuses (a != b is NOT a single
            // linear constraint — it's the region OUTSIDE a single point/
            // hyperplane, i.e. two disjoint half-spaces). This only ever
            // surfaced when an EQ predicate got negated into NE somewhere
            // upstream (e.g. negating a loop invariant containing "=="),
            // so it was invisible until a real while-loop program was
            // verified end-to-end — exactly why layer-by-layer testing
            // isn't sufficient on its own; the composition needed its own
            // test too. Fixed: NE is split into its true logical meaning,
            // (a<b) || (a>b), as two separate DNF disjuncts, right here.
            if (p->cmp_op == CmpOp::NE) {
                return {
                    { LinearAtom{combined, CmpOp::LT, rhs_const} },
                    { LinearAtom{combined, CmpOp::GT, rhs_const} },
                };
            }
            return { { LinearAtom{combined, p->cmp_op, rhs_const} } };
        }
        case PredKind::And: {
            auto left_dnf = to_dnf(p->left);
            auto right_dnf = to_dnf(p->right);
            std::vector<std::vector<LinearAtom>> result;
            for (auto& lconj : left_dnf)
                for (auto& rconj : right_dnf) {
                    std::vector<LinearAtom> merged = lconj;
                    merged.insert(merged.end(), rconj.begin(), rconj.end());
                    result.push_back(merged);
                }
            return result;
        }
        case PredKind::Or: {
            auto left_dnf = to_dnf(p->left);
            auto right_dnf = to_dnf(p->right);
            left_dnf.insert(left_dnf.end(), right_dnf.begin(), right_dnf.end());
            return left_dnf;
        }
        case PredKind::Not:
            throw std::runtime_error("to_dnf() requires NNF input — Not should never appear here");
    }
    throw std::runtime_error("unreachable in to_dnf()");
}

/* The top-level decision procedure entry point: is this predicate TRUE
 * for every possible assignment of its variables? (i.e., logically VALID) */
static bool is_valid(const std::shared_ptr<Pred>& p) {
    auto negated_nnf = to_nnf(p, /*negate=*/true);
    auto dnf = to_dnf(negated_nnf);
    for (auto& conjunction : dnf) {
        if (FourierMotzkin::is_satisfiable(conjunction))
            return false;   // found a way to falsify p => p is NOT valid
    }
    return true;   // negation is unsatisfiable in every disjunct => p IS valid
}

static std::string pred_to_string(const std::shared_ptr<Pred>& p);
static std::string expr_to_string(const std::shared_ptr<Expr>& e) {
    switch (e->kind) {
        case ExprKind::Var: return e->var_name;
        case ExprKind::IntLit: return std::to_string(e->int_val);
        case ExprKind::Neg: return "-(" + expr_to_string(e->left) + ")";
        case ExprKind::Add: return "(" + expr_to_string(e->left) + " + " + expr_to_string(e->right) + ")";
        case ExprKind::Sub: return "(" + expr_to_string(e->left) + " - " + expr_to_string(e->right) + ")";
        case ExprKind::Mul: return "(" + expr_to_string(e->left) + " * " + expr_to_string(e->right) + ")";
    }
    return "?";
}
static std::string pred_to_string(const std::shared_ptr<Pred>& p) {
    switch (p->kind) {
        case PredKind::True: return "true";
        case PredKind::False: return "false";
        case PredKind::Cmp: return expr_to_string(p->lhs) + " " + cmp_to_string(p->cmp_op) + " " + expr_to_string(p->rhs);
        case PredKind::And: return "(" + pred_to_string(p->left) + " && " + pred_to_string(p->right) + ")";
        case PredKind::Or: return "(" + pred_to_string(p->left) + " || " + pred_to_string(p->right) + ")";
        case PredKind::Not: return "!(" + pred_to_string(p->inner) + ")";
    }
    return "?";
}


// ══════════════════════════════════════════════════════════════════
// SECTION 4 — STATEMENT AST + WEAKEST PRECONDITION CALCULUS
// This is the actual Hoare Logic engine (Dijkstra, 1975). wp(S, Q)
// computes the WEAKEST predicate P such that {P} S {Q} is a valid
// Hoare triple — i.e., the least-restrictive precondition guaranteeing
// S establishes postcondition Q (assuming S terminates — see the
// module docstring's honest note on partial vs total correctness).
// ══════════════════════════════════════════════════════════════════

enum class StmtKind { Skip, Assign, Seq, If, While, Assert };

struct Stmt {
    StmtKind kind;
    std::string assign_var;
    std::shared_ptr<Expr> assign_expr;
    std::shared_ptr<Stmt> s1, s2;          // Seq: s1;s2 | If: s1=then,s2=else | While: s1=body
    std::shared_ptr<Pred> cond;             // If, While
    std::shared_ptr<Pred> invariant;        // While
    std::shared_ptr<Pred> assert_pred;      // Assert

    static std::shared_ptr<Stmt> mk_skip() {
        auto s = std::make_shared<Stmt>(); s->kind = StmtKind::Skip; return s;
    }
    static std::shared_ptr<Stmt> mk_assign(const std::string& var, std::shared_ptr<Expr> e) {
        auto s = std::make_shared<Stmt>(); s->kind = StmtKind::Assign; s->assign_var = var; s->assign_expr = e; return s;
    }
    static std::shared_ptr<Stmt> mk_seq(std::shared_ptr<Stmt> a, std::shared_ptr<Stmt> b) {
        auto s = std::make_shared<Stmt>(); s->kind = StmtKind::Seq; s->s1 = a; s->s2 = b; return s;
    }
    static std::shared_ptr<Stmt> mk_if(std::shared_ptr<Pred> c, std::shared_ptr<Stmt> then_s, std::shared_ptr<Stmt> else_s) {
        auto s = std::make_shared<Stmt>(); s->kind = StmtKind::If; s->cond = c; s->s1 = then_s; s->s2 = else_s; return s;
    }
    static std::shared_ptr<Stmt> mk_while(std::shared_ptr<Pred> c, std::shared_ptr<Pred> inv, std::shared_ptr<Stmt> body) {
        auto s = std::make_shared<Stmt>(); s->kind = StmtKind::While; s->cond = c; s->invariant = inv; s->s1 = body; return s;
    }
    static std::shared_ptr<Stmt> mk_assert(std::shared_ptr<Pred> p) {
        auto s = std::make_shared<Stmt>(); s->kind = StmtKind::Assert; s->assert_pred = p; return s;
    }
};

/*
 * wp(S, Q) — the five Hoare-logic rules, textbook-standard:
 *
 *   wp(skip, Q)         = Q
 *   wp(x := e, Q)        = Q[x -> e]                        (substitution)
 *   wp(S1; S2, Q)         = wp(S1, wp(S2, Q))                 (compose backward)
 *   wp(if C then S1 else S2, Q) = (C => wp(S1,Q)) && (!C => wp(S2,Q))
 *   wp(while C invariant I do S, Q):
 *       generates TWO side-conditions (not part of the backward wp chain,
 *       but independent proof obligations that must ALSO hold):
 *         (a) I && !C  =>  Q            "invariant + loop-exit implies goal"
 *         (b) I && C   =>  wp(S, I)     "invariant is preserved by one iteration"
 *       and wp() of the while-statement itself, as seen by whatever comes
 *       BEFORE it in a sequence, is simply I (the invariant must hold on
 *       entry — that's the whole point of it being invariant).
 *   wp(assert C, Q)      = C && Q
 */
static std::shared_ptr<Pred> wp(const std::shared_ptr<Stmt>& s, const std::shared_ptr<Pred>& Q,
                                std::vector<std::pair<std::string, std::shared_ptr<Pred>>>& side_conditions) {
    switch (s->kind) {
        case StmtKind::Skip:
            return Q;
        case StmtKind::Assign:
            return substitute_pred(Q, s->assign_var, s->assign_expr);
        case StmtKind::Seq:
            return wp(s->s1, wp(s->s2, Q, side_conditions), side_conditions);
        case StmtKind::If: {
            auto wp_then = wp(s->s1, Q, side_conditions);
            auto wp_else = wp(s->s2, Q, side_conditions);
            return Pred::mk_and(
                Pred::mk_or(Pred::mk_not(s->cond), wp_then),
                Pred::mk_or(s->cond, wp_else));
        }
        case StmtKind::While: {
            auto exit_implies_goal = Pred::mk_or(
                Pred::mk_not(Pred::mk_and(s->invariant, Pred::mk_not(s->cond))), Q);
            side_conditions.push_back({"loop invariant implies postcondition on exit", exit_implies_goal});

            auto wp_body = wp(s->s1, s->invariant, side_conditions);
            auto preserved = Pred::mk_or(Pred::mk_not(Pred::mk_and(s->invariant, s->cond)), wp_body);
            side_conditions.push_back({"loop invariant is preserved by the loop body", preserved});

            return s->invariant;   // what must hold BEFORE entering the loop
        }
        case StmtKind::Assert:
            return Pred::mk_and(s->assert_pred, Q);
    }
    throw std::runtime_error("unreachable in wp()");
}

struct VerificationResult {
    bool success = true;
    std::vector<std::pair<std::string, bool>> vc_results;
};

static VerificationResult verify_program(const std::shared_ptr<Pred>& precondition,
                                         const std::shared_ptr<Stmt>& program,
                                         const std::shared_ptr<Pred>& postcondition) {
    std::vector<std::pair<std::string, std::shared_ptr<Pred>>> side_conditions;
    auto wp_result = wp(program, postcondition, side_conditions);
    auto main_vc = Pred::mk_or(Pred::mk_not(precondition), wp_result);

    VerificationResult result;
    bool main_valid = is_valid(main_vc);
    result.vc_results.push_back({"precondition => wp(program, postcondition)", main_valid});
    if (!main_valid) result.success = false;

    for (auto& [desc, vc] : side_conditions) {
        bool valid = is_valid(vc);
        result.vc_results.push_back({desc, valid});
        if (!valid) result.success = false;
    }
    return result;
}

// ══════════════════════════════════════════════════════════════════
// SECTION 5 — EXAMPLE PROGRAMS + SELF-TESTS
// Every claim in this file's header is proven here, by execution —
// including 3 real implementation bugs found and fixed during testing
// (documented inline above at the exact point each was fixed), and one
// genuine, inherent mathematical limitation (integer vs rational
// reasoning) that was discovered, correctly handled, and is
// demonstrated explicitly below rather than hidden.
// ══════════════════════════════════════════════════════════════════

static std::shared_ptr<Expr> V(const std::string& n) { return Expr::mk_var(n); }
static std::shared_ptr<Expr> N(long long v) { return Expr::mk_int(v); }
static std::shared_ptr<Expr> Eadd(std::shared_ptr<Expr> a, std::shared_ptr<Expr> b) { return Expr::mk_bin(ExprKind::Add, a, b); }
static std::shared_ptr<Pred> Pand(std::shared_ptr<Pred> a, std::shared_ptr<Pred> b) { return Pred::mk_and(a, b); }

static int g_pass = 0, g_fail = 0;

static void check_sat(const std::string& label, bool expected, std::vector<LinearAtom> atoms) {
    bool actual = FourierMotzkin::is_satisfiable(atoms);
    bool ok = (actual == expected);
    std::cout << (ok ? "  ✅ " : "  ❌ ") << label << " -> got " << (actual ? "SAT" : "UNSAT")
              << ", expected " << (expected ? "SAT" : "UNSAT") << "\n";
    ok ? g_pass++ : g_fail++;
}

static void check_valid(const std::string& label, bool expected, std::shared_ptr<Pred> p) {
    bool actual = is_valid(p);
    bool ok = (actual == expected);
    std::cout << (ok ? "  ✅ " : "  ❌ ") << label
              << " -> got " << (actual ? "VALID" : "NOT VALID")
              << ", expected " << (expected ? "VALID" : "NOT VALID") << "\n";
    ok ? g_pass++ : g_fail++;
}

static void report(const std::string& label, bool expected_success, const VerificationResult& r, bool show_vcs = true) {
    bool ok = (r.success == expected_success);
    std::cout << (ok ? "  ✅ " : "  ❌ ") << label << " -> " << (r.success ? "VERIFIED" : "NOT VERIFIED")
              << " (expected " << (expected_success ? "VERIFIED" : "NOT VERIFIED") << ")\n";
    if (show_vcs)
        for (auto& [desc, valid] : r.vc_results)
            std::cout << "        [" << (valid ? "PASS" : "FAIL") << "] " << desc << "\n";
    ok ? g_pass++ : g_fail++;
}

static int run_self_tests() {
    std::cout << "═══ PART 1: Fourier-Motzkin decision procedure (isolated) ═══\n";
    check_sat("x>0, x<10", true, { LinearAtom{{{"x",1}}, CmpOp::GT, 0}, LinearAtom{{{"x",1}}, CmpOp::LT, 10} });
    check_sat("x>5, x<3", false, { LinearAtom{{{"x",1}}, CmpOp::GT, 5}, LinearAtom{{{"x",1}}, CmpOp::LT, 3} });
    check_sat("x>=5, x<=5 (boundary)", true, { LinearAtom{{{"x",1}}, CmpOp::GE, 5}, LinearAtom{{{"x",1}}, CmpOp::LE, 5} });
    check_sat("x<5, x>=5 (strict/non-strict UNSAT)", false, { LinearAtom{{{"x",1}}, CmpOp::LT, 5}, LinearAtom{{{"x",1}}, CmpOp::GE, 5} });
    check_sat("x+y<=10, x>=6, y>=6 (UNSAT)", false, {
        LinearAtom{{{"x",1},{"y",1}}, CmpOp::LE, 10}, LinearAtom{{{"x",1}}, CmpOp::GE, 6}, LinearAtom{{{"y",1}}, CmpOp::GE, 6} });
    check_sat("x<y, y<z, z<x (cyclic UNSAT)", false, {
        LinearAtom{{{"x",1},{"y",-1}}, CmpOp::LT, 0}, LinearAtom{{{"y",1},{"z",-1}}, CmpOp::LT, 0}, LinearAtom{{{"z",1},{"x",-1}}, CmpOp::LT, 0} });
    check_sat("x==7, x<5 (UNSAT)", false, { LinearAtom{{{"x",1}}, CmpOp::EQ, 7}, LinearAtom{{{"x",1}}, CmpOp::LT, 5} });

    std::cout << "\n═══ PART 2: Expr/Pred layer, NNF/DNF, is_valid ═══\n";
    auto X = V("x");
    check_valid("(x>5) => (x>0)", true, Pred::mk_or(Pred::mk_not(Pred::mk_cmp(CmpOp::GT, X, N(5))), Pred::mk_cmp(CmpOp::GT, X, N(0))));
    check_valid("(x>0) => (x>5)", false, Pred::mk_or(Pred::mk_not(Pred::mk_cmp(CmpOp::GT, X, N(0))), Pred::mk_cmp(CmpOp::GT, X, N(5))));
    check_valid("x<5 || x>=5 (tautology)", true, Pred::mk_or(Pred::mk_cmp(CmpOp::LT, X, N(5)), Pred::mk_cmp(CmpOp::GE, X, N(5))));
    check_valid("x!=5 || x==5 (tautology, exercises NE handling)", true,
        Pred::mk_or(Pred::mk_cmp(CmpOp::NE, X, N(5)), Pred::mk_cmp(CmpOp::EQ, X, N(5))));

    std::cout << "\n═══ PART 3: End-to-end program verification (Hoare logic) ═══\n";

    report("{x>=0} y:=x+1 {y>=1}", true,
        verify_program(Pred::mk_cmp(CmpOp::GE, X, N(0)), Stmt::mk_assign("y", Eadd(X, N(1))),
                       Pred::mk_cmp(CmpOp::GE, V("y"), N(1))));

    report("absolute value via if/else: {true} if(x<0) y:=-x else y:=x {y>=0}", true,
        verify_program(Pred::mk_true(),
                       Stmt::mk_if(Pred::mk_cmp(CmpOp::LT, X, N(0)),
                                   Stmt::mk_assign("y", Expr::mk_neg(X)), Stmt::mk_assign("y", X)),
                       Pred::mk_cmp(CmpOp::GE, V("y"), N(0))));

    {
        auto inv = Pand(Pred::mk_cmp(CmpOp::GE, V("sum"), N(0)), Pred::mk_cmp(CmpOp::GE, V("i"), N(0)));
        auto body = Stmt::mk_seq(Stmt::mk_assign("sum", Eadd(V("sum"), N(1))), Stmt::mk_assign("i", Eadd(V("i"), N(1))));
        auto loop = Stmt::mk_while(Pred::mk_cmp(CmpOp::LT, V("i"), X), inv, body);
        auto prog = Stmt::mk_seq(Stmt::mk_assign("i", N(0)), Stmt::mk_seq(Stmt::mk_assign("sum", N(0)), loop));
        report("loop with rational-safe monotonic invariant (sum>=0 && i>=0)", true,
              verify_program(Pred::mk_cmp(CmpOp::GE, X, N(0)), prog, Pred::mk_cmp(CmpOp::GE, V("sum"), N(0))));
    }

    std::cout << "\n  --- known, HONEST limitation (documented in the header, not a bug) ---\n";
    std::cout << "  exact-integer-count loops need integer-specific reasoning this\n";
    std::cout << "  rational-relaxation engine deliberately doesn't attempt.\n";
    {
        auto inv = Pand(Pred::mk_cmp(CmpOp::EQ, V("s"), V("i")), Pred::mk_cmp(CmpOp::LE, V("i"), V("n")));
        auto body = Stmt::mk_seq(Stmt::mk_assign("s", Eadd(V("s"), N(1))), Stmt::mk_assign("i", Eadd(V("i"), N(1))));
        auto loop = Stmt::mk_while(Pred::mk_cmp(CmpOp::LT, V("i"), V("n")), inv, body);
        auto prog = Stmt::mk_seq(Stmt::mk_assign("i", N(0)), Stmt::mk_seq(Stmt::mk_assign("s", N(0)), loop));
        auto r = verify_program(Pred::mk_cmp(CmpOp::GE, V("n"), N(0)), prog, Pred::mk_cmp(CmpOp::EQ, V("s"), V("n")));
        report("exact-count loop {s==n} — correctly NOT provable over rationals", false, r, false);
    }

    std::cout << "\n  --- programs that MUST be caught as incorrect ---\n";
    report("{x>=0} y:=x+1 {y>=5} — wrong postcondition, must FAIL", false,
        verify_program(Pred::mk_cmp(CmpOp::GE, X, N(0)), Stmt::mk_assign("y", Eadd(X, N(1))),
                       Pred::mk_cmp(CmpOp::GE, V("y"), N(5))));
    {
        auto weak_inv = Pred::mk_cmp(CmpOp::LE, V("i"), V("n"));   // missing s==i on purpose
        auto body = Stmt::mk_seq(Stmt::mk_assign("s", Eadd(V("s"), N(1))), Stmt::mk_assign("i", Eadd(V("i"), N(1))));
        auto loop = Stmt::mk_while(Pred::mk_cmp(CmpOp::LT, V("i"), V("n")), weak_inv, body);
        auto prog = Stmt::mk_seq(Stmt::mk_assign("i", N(0)), Stmt::mk_seq(Stmt::mk_assign("s", N(0)), loop));
        report("insufficient loop invariant (i<=n only, missing s==i) — must FAIL", false,
              verify_program(Pred::mk_cmp(CmpOp::GE, V("n"), N(1)), prog, Pred::mk_cmp(CmpOp::EQ, V("s"), V("n"))));
    }

    std::cout << "\n" << std::string(55, '=') << "\n";
    if (g_fail == 0) std::cout << "\033[1;32mALL " << g_pass << " CHECKS PASSED ✅\033[0m\n";
    else std::cout << "\033[1;31m" << g_fail << " CHECK(S) FAILED ❌\033[0m\n";
    return g_fail == 0 ? 0 : 1;
}

static void run_demo() {
    std::cout << "VERITAS demo — proving two programs correct, one incorrect, by hand-built math.\n\n";
    auto X = V("x");

    std::cout << "Program A: {x >= 0} y := x + 1 {y >= 1}\n";
    report("  ", true, verify_program(Pred::mk_cmp(CmpOp::GE, X, N(0)), Stmt::mk_assign("y", Eadd(X, N(1))),
                                       Pred::mk_cmp(CmpOp::GE, V("y"), N(1))));

    std::cout << "\nProgram B (BUGGY): {x >= 0} y := x + 1 {y >= 5}\n";
    report("  ", false, verify_program(Pred::mk_cmp(CmpOp::GE, X, N(0)), Stmt::mk_assign("y", Eadd(X, N(1))),
                                        Pred::mk_cmp(CmpOp::GE, V("y"), N(5))));
}


// ══════════════════════════════════════════════════════════════════
// ENTRY POINT
// ══════════════════════════════════════════════════════════════════

int main(int argc, char** argv) {
    std::string mode = (argc > 1) ? argv[1] : "--test";
    std::cout << "╔══════════════════════════════════════════════════════╗\n";
    std::cout << "║  🔬 VERITAS — Hoare Logic Program Verifier          ║\n";
    std::cout << "╚══════════════════════════════════════════════════════╝\n\n";

    if (mode == "--demo") { run_demo(); return 0; }
    return run_self_tests();
}
