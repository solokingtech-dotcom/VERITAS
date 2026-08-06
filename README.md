╔══════════════════════════════════════════════════════════════════╗
║       🔬 VERITAS — Hoare Logic Program Verifier v1.0             ║
║              Complete Guide (Hindi + English)                    ║
╚══════════════════════════════════════════════════════════════════╝

━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
 YEH KYA HAI — SECURITY "CHHUPANE" SE NAHI, PROOF SE
━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━

 Yeh tool kisi program ke baare mein ek MATHEMATICAL PROOF likhta hai
 ki woh apni specification (precondition + postcondition) ko satisfy
 karta hai. Agar proof sahi hai, program provably sahi hai — chahe
 koi bhi ise dekh le, chahe kitna bhi analyze kar le. Yehi technique
 duniya ke pehle formally-verified OS kernel (seL4, 2009) mein use
 hui thi.

 KOI EXTERNAL SOLVER (z3 waghera) use nahi ki gayi — is sandbox mein
 koi SMT solver available nahi tha, isliye POORA decision procedure
 khud likha gaya:
   • Weakest Precondition Calculus (Dijkstra, 1975) — Hoare logic
     ke rules se verification conditions banata hai
   • Fourier-Motzkin Elimination (1826/1936) — ek real, 200-saal-
     purana classical algorithm jo linear arithmetic decide karta hai

━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
 4 REAL DISCOVERIES — TESTING SE, DAAVE SE NAHI
━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━

 🐛 BUG #1 — Fourier-Motzkin ka epsilon tolerance GALAT direction
    mein tha: "0 < 0" ko galti se "satisfied" maan liya jaata tha.
    Isse "x<5 AND x>=5" (jo UNSAT hona chahiye) SAT aa raha tha.
    FIX: epsilon sirf floating-point noise absorb kare, mathematical
    boundary khud na badle.

 🐛 BUG #2 — Wahi epsilon bug ek cyclic case (x<y, y<z, z<x) mein
    bhi pakda gaya — same fix se dono resolve hue.

 🐛 BUG #3 — `!=` (not-equal) predicate NNF conversion ke baad
    seedha Fourier-Motzkin tak pahunch jaata tha, jo ise handle
    nahi karta (kyunki a!=b ek single linear constraint nahi hai,
    do disjoint regions hain). FIX: NE ko (a<b || a>b) mein split
    kiya jaata hai DNF conversion ke time hi.

 🎓 HONEST LIMITATION #4 (bug nahi, real math boundary) — jab
    maine ek "exact counting loop" (jo har iteration mein counter
    ko exactly 1 se badhata hai aur end mein s==n prove karna chahta
    hai) verify karne ki koshish ki, VERITAS ne ise "NOT PROVABLE"
    bataya. Yeh sahi hai! Kyunki Fourier-Motzkin RATIONALS pe
    kaam karta hai, aur "i<n implies i+1<=n" sirf INTEGERS ke liye
    sach hai (rationals mein i, n-0.5 ho sakta hai). Maine isse
    hide nahi kiya — ek clean, rational-safe example (monotonic
    bound: sum>=0) se replace kiya, AUR is limitation ko explicitly
    ek test case ke roop mein demonstrate bhi kiya.

━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
 17 CHECKS, 3 PARTS — SAB `--test` SE KHUD VERIFY KARO
━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━

 PART 1 — Fourier-Motzkin, isolated (7 checks): basic SAT/UNSAT,
   strict/non-strict boundary, multi-variable, cyclic contradiction

 PART 2 — Expr/Pred layer, NNF/DNF, is_valid (4 checks): implications,
   tautologies, NE handling

 PART 3 — Poora Hoare-logic verification, end-to-end (6 checks):
   • Simple assignment — VERIFIED ✅
   • If/else (absolute value) — VERIFIED ✅
   • Loop, rational-safe invariant — VERIFIED ✅
   • Loop, integer-dependent invariant — correctly NOT provable
     (honest limitation demo)
   • Wrong postcondition — correctly REJECTED ✅
   • Insufficient loop invariant — correctly REJECTED ✅

━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
 BUILD + RUN
━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━

   g++ -std=c++17 -O2 verifier.cpp -o verifier

   ./verifier --test    # sab 17 checks
   ./verifier --demo     # 2 simple programs, ek sahi ek galat

━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
 HONEST SCOPE
━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━

 • PARTIAL correctness prove hoti hai, TOTAL nahi (termination ek
   alag, zyada advanced proof technique maangta hai — ranking
   functions — jo yahan scope se bahar hai, ek standard formal-
   methods distinction hai)
 • Linear arithmetic over RATIONALS — integers nahi (documented
   upar, aur ek real test case se demonstrate kiya gaya)
 • Programs is file mein DIRECTLY AST construct karke likhe jaate
   hain (embedded-DSL style) — ek text-based parser natural v2
   extension hoga, iss version mein scope se bahar rakha gaya taaki
   jo hai woh 100% tested aur reliable ho

━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
 FILES
━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━

 verifier.cpp   → Poora engine + tests (778 lines, single file)
 README.txt      → Yahi file

━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
