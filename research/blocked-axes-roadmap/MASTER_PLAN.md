# Sudriter — Master Plan Badawczo-Architektoniczny (24h Sprint po `6b9deee`)

> **Cel dokumentu:** Jedno trwałe źródło prawdy (*single source of truth*) dla kolejnych sesji, kont i narzędzi (Gemini Deep Research, GPT Astra 6.3 przez `herdr`, Swarm Antigravity), tak aby nie zgubić kontekstu całości ani nie ugrzęznąć w jednym lokalnym problemie.

---

## 1. Punkt wyjścia (zweryfikowany stan repo na `origin/main` = `6b9deee`)

- **Testy Rust:** `cargo test --workspace` — **43 pakiety, 347 zaliczonych, 0 błędów**.
- **Dowody Lean 4:** `cd lean && lake build` — **3994 zadań, 0 błędów, 0 ostrzeżeń, 0 `sorry`**, wyłącznie standardowe aksjomaty `[propext, Classical.choice, Quot.sound]`.
- **Binarka:** `target/release/sudriter` przebudowana z `--features cuda` (`sudriter_search::cuda` obecne).
- **Kompatybilność:** SDT v2 opkody `1..=34`, istniejące dowody Lean i checkpointy v1–v5 nienaruszone.

### Co zostało już wdrożone w Fazie 2A + 2B (`ecb31a1..6b9deee`)
1. **`1a558fd` (Faza 2A)** — naprawa głodzenia `MixedGrid`, 3-poziomowe `ROOTS` z budżetem na regułę, generyczny binary-search `probe_root_lower` + `Checkpoint::lower_cert` dla `rank`, adaptacyjny backoff `DescendantGate` w potomkach, wielopoziomowy `OrbitCover` (opkod 34) w frontier DAG.
2. **`772c302` + `737ac78` (Faza 2B.1 — `PencilDual`, SDT Opkod 35, Lean + Rust)** — uniwersalna nierówność dla 2-warstwowych pęków nad $\mathbb{F}_2$ ($L M(u_0) R = I_n, X = L M(u_1) R$) + spłaszczenia blokowe/Koszula w ważonym dualu Tier-0.
3. **`b12c695` + `6b9deee` (Faza 2B.2 — `SubspaceConflict`, SDT Opkod 36, Lean + Rust)** — uniwersalne ilorazy podprzestrzenne z transportem orbit + Mode A (`BoundedDual`) + Mode B (`HighCostTree` B&B z pokryciem klikami).
4. **`947e17e` (Poprawka `OrbitCover` na `dim=15..16`)** — ściśle ograniczony budżet `choose_cover_or_orbit` na potomkach (`7–12×` szybsze `MM 4×4×4`, `3,3×` więcej refutacji na `SS4 cap=27`).

### Aktualna tabela wyników (`--no-flips --threads 8`, CUDA release `6b9deee`)

| Tensor | Wymiary | Exact | Najwyższy zamknięty UNSAT (`6b9deee`) | Czas / Cert | Kolejna otwarta ściana |
|---|---|---:|---|---|---|
| `MM 2×2×2..4` | `4×4×4..4×8×8` | 7, 11, 14 | `6, 10, 13` (`PencilDual`) | `0,6–0,7 ms` / `222–248 B` | — (zamknięte!) |
| **`MM 2×2×5`** | `4×10×10` | **18** | **`17` (`PencilDual`) — EXACT!** | **`0,7 ms`** / `256 B` | — (zamknięte!) |
| **`MM 2×2×6, 7`** | `4×12×12`, `4×14×14` | **21, 25** | **`20, 24` (`PencilDual`) — EXACT!** | **`0,6 ms`** / `262–265 B` | — (zamknięte dla wszystkich `2×2×n`!) |
| `MM 2×3×3` | `6×9×6` | 15 | `14` (`TightCover` / `SubspaceConflict`) | `33 ms` | — (zamknięte!) |
| **`MM 2×3×4`** | `6×12×8` | **20** | **`18` (`SubspaceConflict`)** *(było `17`)* | **`1,29 s`** / `7,5 KB` | **`cap = 19`** (1 krok do exact `20`!) |
| **`MM 2×3×5`** | `6×15×10` | **25** | **`22` (`SubspaceConflict`)** *(było `21`)* | **`1,40 s`** / `28,2 KB` | **`cap = 23, 24`** (2 kroki do exact `25`) |
| **`MM 2×4×4`** | `8×16×8` | — | **`22` (`SubspaceConflict`)** *(było `21`)* | **`2,42 s`** / `5,1 KB` | **`cap = 23+`** |
| `MM 3×3×3` | `9×9×9` | 23 | `19` (`SharedProducts`) | `2,51 s` / `190 KB` | **`cap = 20, 21, 22`** |
| `MM 4×4×4` | `16×16×16` | — | `33` (`FactorRankCoverage`) | `12,6 ms` / `783 B` | **`cap = 34+`** |
| `SS4` | `10×10×16` | — | `26` (`HigherRankPricing`) | `1,23 s` / `92 B` | **`cap = 27`** |

---

## 2. Twarde bariery matematyczne (dlaczego samo „dokręcanie śrubek” już nie wystarczy)

1. **Sufit ciągłych 1-modowych LP (bariera rangi brzegowej):**
   - Nawet z pękami 2-warstwowymi i Koszulem 1-modowe LP ma nieprzekraczalny sufit **`21.43` na `MM 2×3×5`** i **`18.36` na `MM 3×3×3`**.
   - **Wniosek (NO-GO):** nie inwestować w kolejne czysto ciągłe 1-modowe warianty LP bez całkowitoliczbowości/konfliktów albo argumentów wielomodowych.
2. **Całkowita blokada 1D `Step::Cover`:**
   - Na `MM 3×3×3 (cap=22)` wszystkie 3 osie mają ilorazy bazowe rangi $\le 21$; na `MM 2×3×4 (19)` i `MM 2×3×5 (24)` osie A i C są zablokowane.
3. **Konkretne, bardzo bliskie „wąskie gardła” na 4 otwartych ścianach:**
   - **`MM 2×3×4 (cap=19)`:** zawężone przez `SubspaceConflict` do **2 orbit `H2` bez luzu** (`|H2|=5` orbita `126`, `|H2|=6` orbita `21`); zamyka się natychmiast, jeśli 1 podproblem **`orb=63` (`[4,12,8], cap=17`)** zostanie udowodniony UNSAT, albo przez eliminację profili nośników (*support profiles*) / cięcia całkowitoliczbowe.
   - **`MM 2×3×5 (cap=23, 24)`:** `cap=23` sprowadza się do **1 podproblemu** (`{5:2, 10:5}` `[3,15,10]` na `cap=19`); `cap=24` ($> 24m/5$) wymaga wielomodowego podstawienia (w stylu Tsyganov–Parkina–Samsonov–Rakhuba 2026) lub głębokiej rekurencji podprzestrzennej.
   - **`MM 3×3×3 (cap=20, 21, 22)`:** wymaga rozszerzenia `HighCostTree` z klik par ($\sum_{x \in S} m(x) \le 1$) na **hiperkrawędzie z pojemnością** ($\sum_{x \in S} m(x) \le r - L_S$, np. $r - 18$) oraz tablicy głębszych podprzestrzeni 4D–6D (albo zupełnie nowych niezmienników nieprzemiennych dla 3-plastrów).
   - **`SS4 (cap=27)`:** problem kodowo-widmowy — potrzebuje dwuprzebiegowego ważenia wag (*two-pass radial pricing* / widma wyższych wag / cięć całkowitoliczbowych nad Delsarte'em).

---

## 3. Drobne poprawki „higieniczne” do włączenia przy najbliższym commicie Rust

1. **Podbić slice `SubspaceConflict` w `probe_root_lower`** (`crates/sudriter-core/src/rules.rs`) tak, by tryb `rank` od razu raportował **`MM 2×3×4 ≥ 19`** i **`MM 2×3×5 ≥ 23`** (teraz `solve` zamyka je w 1,29 s / 1,40 s, a `probe_root_lower` ucina je minimalnie za wcześnie).
2. **Dodać `PencilDual` do ostrzejszego bramkowania w potomkach na `gap >= 5`** (`MM 2×3×4 cap=19` 25s: `36,6 s` CPU przy `0/976` przycięć).
3. **Wpiąć `BranchKey::Subspace` + `Phase::GenerateSplit` w wielopoziomowy frontier DAG** (gotowa specyfikacja: `Phase 2B.2 Part B` — otwiera wielopoziomowe rozwiązywanie `orb=63`, `MM 2×3×5 cap=23` i `MM 3×3×3 cap=20+`).

---

## 4. Architektura 3 silników na okno 24h od godz. 05:00 (2 konta × 100% + Deep Research + GPT Astra 6.3)

### Zasada nadrzędna (twardy filtr Go/No-Go dla KAŻDEGO pomysłu)
Każdy kandydat z literatury / Astry 6.3 / badacza matematycznego musi być **100% uniwersalny** (zero hardkodowania MM) i przejść test prototypowy w Pythonie:
1. **Przebić co najmniej jedną otwartą ścianę** (`MM 2×3×4 cap=19`, `MM 2×3×5 cap=23/24`, `MM 3×3×3 cap=20/21/22`, `MM 2×4×4 cap=23+`, lub `SS4 cap=27`),
2. Mieć **0 / 100 fałszywych UNSAT** na losowych tensorach o znanej (zasianej) randze,
3. Mieć **krótki, skończony certyfikat SDT v2** (weryfikowalny bez zaufania do solvera) oraz **czysty szkic dowodu w Lean 4** (bez ciężkiej geometrii algebraicznej nad $\mathbb{C}$).

---

### Silnik 1: Gemini Chat — Deep Research (`Neon High`, osobna pula)
> **Cel:** Chirurgicznie wyciągnąć konkretne, skończone lematy redukcyjne nad $\mathbb{F}_2$ / dowolnym ciałem (bez zalewu prac asymptotycznych o $\omega$). Wklej kolejno te 3 gotowe prompty:

#### Prompt DR-1 (Wielomodowe podstawienia i bariera rangi brzegowej)
```text
Focus strictly on explicit, finite-dimensional tensor rank lower bounds over F_2 or arbitrary fields (NOT asymptotic omega or complex border-rank geometry).
Analyze the exact reduction lemmas in:
1. Tsyganov, Parkina, Samsonov, Rakhuba (2026): R_K(<3,2,m>) > 24m/5 (and its Lean 4 formalization if available),
2. Bläser (2003): R(<3,3,3>) >= 19 and generalized substitution / residue / slice-rank arguments,
3. Alexeev–Forbes–Tsimerman (2011) and Landsberg–Ottaviani / Young flattenings in characteristic 2,
4. Support-profile / SAT / exact proofs of R_{F_2}(<2,3,4>) = 20 and R_{F_2}(<2,3,5>) = 25.

For each paper, extract:
- The minimal self-contained algebraic/combinatorial lemma (exact hypotheses and conclusion),
- Whether it generalizes to an ARBITRARY binary tensor T in F_2^{a x b x c} (not hardcoded to matrix multiplication),
- How a finite, zero-trust witness can be checked in polynomial time over F_2 and formalized in Lean 4 without eigenvalues or algebraic closure.
```

#### Prompt DR-2 (3- i k-warstwowe pęki macierzy i niezmienniki nieprzemienne nad $\mathbb{F}_2$)
```text
We already formalized and implemented a universal 2-slice idempotent pencil lower bound over F_2:
given L M(u0) R = I_n and X = L M(u1) R, active terms >= n + max(rk(X)-rk(X^2), rk(X+I)-rk((X+I)^2), ceil(rk(X^2+X)/2)).
In a weighted LP dual with block/Koszul flattenings, this closes ALL <2,2,n> over F_2 in <1 ms, but 1-mode LP hits a hard ceiling of 21.43 on <2,3,5> and 18.36 on <3,3,3>.

Search the mathematical literature strictly for FINITE-FIELD (especially char=2 / F_2) tensor rank lower bounds using:
1. 3-slice or k-slice matrix spaces (beyond Kronecker/Ja'Ja' 2-slice pencils): Strassen commutator bounds [X1, X2] adapted to char=2 without eigenvalues, Atkinson–Lloyd / Beasley / de Groote bounds on matrix spaces of bounded rank over F_2,
2. Higher Koszul syzygies / Young flattenings / exterior-power flattenings that remain valid and nontrivial over F_2 for small concrete shapes (6x12x8, 6x15x10, 9x9x9),
3. Non-border-rank invariants over F_2 (substitution-surplus, analytic/slice/partition rank refinements, bilinear quadratic/cubic identities).

Return ONLY concrete, self-contained theorems that hold over F_2 with explicit formulas testable on 6x12x8 and 9x9x9 tensors.
```

#### Prompt DR-3 (Teoria kodów dla `SS4 cap=27` i hierarchie całkowitoliczbowe)
```text
We need exact, integer-verifiable lower bounds for binary tensor rank on coding-like tensors such as 10x10x16 (SS4, where cap=26 is already proved UNSAT by HigherRankPricing and cap=27 is open).
Equivalently, we study binary linear codes of length r <= 30 and codimension 16 with prescribed weight-2 and weight-3 syndrome/coset constraints (and forbidden/multiplicity-bounded subsets of columns).

Search strictly for concrete, exact-arithmetic strengthenings beyond standard Delsarte LP and generalized Hamming weights:
1. Two-pass / radial weight distribution and split weight enumerator bounds (MacWilliams for partitioned codes),
2. Terwilliger / Schrijver triple-correlation bounds that admit small rational/integer dual certificates,
3. Chvátal–Gomory / Gomory cutting-plane certificates over column multiplicity variables m(x) in Z_{>=0} for binary linear codes.

Return explicit inequalities and dual verification formulas suitable for Lean 4 formalization over Nat/Int.
```

---

### Silnik 2: GPT Astra 6.3 przez `herdr` (osobna rodzina modeli, duży limit tokenów)
> **Cel:** Niezależne myślenie bez nawyków poznawczych Gemini. Uruchamiać w **3 czystych sesjach z resetem kontekstu**!

#### Sesja Astra-1 — „Czysta kartka”: Nowa uniwersalna nierówność nad $\mathbb{F}_2$
```text
You are a pure mathematician working on exact tensor rank R(T) over F_2 for arbitrary 3-tensors T in F_2^{a x b x c}.
Context: We already have flattening ranks, 2-slice matrix pencil bounds, p x q block/Koszul flattenings, 1D/subspace quotients with orbit transport, and 1-mode weighted LP duals. On <2,3,5> (6x15x10, exact rank 25) 1-mode LP hits a hard ceiling at 21.43; on <3,3,3> (9x9x9, exact rank 23) it hits 18.36; on <2,3,4> (6x12x8, exact rank 20) cap=18 is closed, cap=19 is open.

DO NOT suggest standard 1-mode flattenings, 1D hyperplane covers, or asymptotic methods.
Invent 3 genuinely NEW, elementary, 100% UNIVERSAL (works on ANY T in F_2^{a x b x c}) lower-bound theorems or finite proof rules over F_2 that break the 1-mode border-rank barrier:
- Focus on: (a) simultaneous multi-mode substitution / coupled (A,B)-quotients, (b) 3-slice non-commutative commutator/algebra bounds over F_2 without eigenvalues, (c) quadratic/bilinear invariants on the decomposition matrices (U, V, W).
For each idea, give: (1) exact theorem statement, (2) 10-line elementary proof over F_2, (3) a self-contained Python test script to check it on MM(2,3,4), MM(2,3,5), MM(3,3,3), and random planted-rank tensors.
```

#### Sesja Astra-2 — „Adwersarialny architekt”: Jedna uniwersalna architektura certyfikatu
```text
Critique our solver architecture ruthlessly. We currently have 36 specialized rules (opcodes 1..36) in an exact F_2 tensor rank solver with zero-trust certificates and Lean 4 soundness proofs.
Our latest rule (Opcode 36, SubspaceConflict) transports subspace quotient bounds R(T/S) >= L_S via symmetries to deduce sum_{x in S} m(x) <= r - L_S, then finishes via either a linear box-bound dual or a pair-clique B&B tree (using only u <= 1 cliques).
This closes MM(2,3,4) cap=18, MM(2,3,5) cap=22, MM(2,4,4) cap=22, but still leaves MM(2,3,4) cap=19, MM(2,3,5) cap=23-24, MM(3,3,3) cap=20-22, and SS4 cap=27 open.

Propose ONE radically cleaner, more general certificate opcode (Opcode 37) that subsumes whole families of ad-hoc rules and is still <150 lines to prove sound in Lean 4. Specifically evaluate and compare:
1. Certified Chvátal–Gomory cutting-plane chain over integer multiplicity variables m(x) in Z_{>=0} combined with hyperedge multiplicity caps sum_{x in S} m(x) <= u_S (for general u_S >= 1, not just u_S = 1 cliques),
2. Certified multi-mode bilinear / support-profile branching (eliminating coupled pairs of modes),
3. Certified F_2 polynomial / Nullstellensatz / resolution proof over rank-1 factor variables.
Pick the single highest-leverage design and give its exact soundness theorem and minimal witness format.
```

#### Sesja Astra-3 *(opcjonalna — tylko jeśli uruchamiamy też wątek górnych ograniczeń GPU)*
```text
We run a CUDA flip-graph search for binary tensor decompositions over F_2 (targeting open upper bounds like SS4/C_1 <= 30, MM(3,3,5), MM(3,4,4), MM(4,4,4)).
Standard 2-term flips (u1 x v1 x w1 + u2 x v2 x w2 -> recombine) get trapped in closed connected components of the flip graph.
Design 2 concrete, GPU-friendly move families (low register footprint, O(1) warp-level verification over F_2 bitmasks) that escape closed 2-flip components — e.g., 3-term meta-flips / plus-minus reductions, symmetry-quotient lifting moves, or local 4-term subtensor re-synthesis — with exact bitmask update rules.
```

---

### Silnik 3: Swarm Antigravity (2 konta × 100% od 05:00 — harmonogram 24h)

| Okno czasowe | Konto | Cel | Skład agentów |
|---|---|---|---|
| **05:00 – 09:00** *(Runda 1 — Discovery)* | **Konto A** (100%) | Przetestować hipotezy własne + wyniki z **DR-1/2/3** i **Astra-1/2** w Pythonie przeciw 4 otwartym ścianom + 100 losowych tensorów | 3× `Neon XHigh`: (1) Wielomodowe podstawienia & 3-plastry $\mathbb{F}_2$, (2) Silnik cięć **Chvátal–Gomory + Hyperedge Caps** (cel: `MM 2×3×4 = 20` i `MM 3×3×3 ≥ 20–21`), (3) Kodowo-widmowy atak na `SS4 cap=27` (+ ew. 4. agent górnych ruchów GPU) |
| **09:00 – 13:00** *(Runda 2 — Produkcja)* | **Konto B** (100%) | Wdrożyć **1–2 zwycięzców** z Rundy 1 + wpiąć `BranchKey::Subspace` w wielopoziomowy frontier DAG + drobne poprawki z sekcji 3 | `Helium XHigh` (Rust SDT Op 37+ & DAG) + `Neon High` (Lean 4 0 `sorry`) + `Helium High` (`verifier` + CUDA build + `git push`) + `Helium XHigh` (`bench-auditor`, sondy 30 s na `2×3×4`, `2×3×5`, `2×4×4`, `3×3×3`, `3×3×4`, `4×4×4`, `SS4`) |
| **14:00 – 19:00** *(Runda 3 — Drugi reset)* | **Konto A** (100%) | Druga iteracja na najmocniejszym przełomie z rana (dociśnięcie `MM 2×3×5 = 25` lub `MM 3×3×3 ≥ 21–22` lub `SS4 ≥ 28`) ALBO wdrożenie nowych ruchów flip-graphu GPU | Analogicznie: 1–2 `Neon XHigh` + `Helium XHigh` + `verifier` |
| **19:00 – 24:00** *(Runda 4 — Domknięcie)* | **Konto B** (100%) | Finalna konsolidacja, pełna drabina benchmarkowa średnich i dużych wymiarów, raport końcowy, czysta binarka CUDA na `main` | `Helium XHigh` + `verifier` + `bench-auditor` |

---

## 5. Ściągawka powiązanych plików (w repo i w `scratch/`)

- **Repo (`/home/user/DEV/sudriter`):**
  - `crates/sudriter-cert/src/{orbit_transport.rs,pencil_dual.rs,subspace_conflict.rs}` — opkody 34, 35, 36
  - `crates/sudriter-core/src/rules/{orbit_transport.rs,pencil_dual.rs,subspace_conflict.rs}` — uniwersalne reduktory
  - `lean/Sudriter/{OrbitTransport,PencilDual,SubspaceConflict}{,Bridge}.lean` — pełne dowody Lean 4 (0 `sorry`)
- **Artefakty z dzisiejszej sesji (`/home/user/.gemini/antigravity-cli/brain/2eae3872-fa0f-4e23-8067-a0501946ba8c/scratch/`):**
  - `math/PROPOSAL.md` + `math/final_benchmark_suite.py` — pełna analiza matematyczna i prototypy Python
  - `arch/design.md`, `arch/phase2a3_orbit_dag.md`, `arch/phase2b2_subspace_conflict.md`, `arch/round3_blueprint.md` — specyfikacje architektury, `BranchKey::Subspace` i blueprint Rundy 3
  - `bench/FINAL_2B.md`, `bench/ROUND2_FINAL.md`, `bench/bench_harness.py`, `bench/baseline_8t.json` — powtarzalny harness i kompletne benchmarki porównawcze

---

## 6. Aktualizacja po zakończeniu Rundy 2 (`origin/main` = `6b99e5f`, 2027-01-02 05:35Z)

### Co zostało w pełni wdrożone i zweryfikowane w Rundzie 1–2 (`6b9deee..6b99e5f`)
- **Wszystkie 6 nowych uniwersalnych opkodów SDT v2 (35–40)** — **100% Rust + 100% Lean 4 (0 `sorry`, 4 018 zadań `lake build`, wyłącznie standardowe aksjomaty) + 385/385 testów Rust + binarka CUDA**:
  - Opkod 35: `PencilDual` (pęki 2-warstwowe + blokowy Koszul)
  - Opkod 36: `SubspaceConflict` + `BranchKey::Subspace` w wielopoziomowym frontier DAG
  - Opkod 37: `SimultaneousLifts` (Finite Support Lemma nad $K = \mathbb{F}_{2^d}$ + dwa rangi jednoczesnych podniesień)
  - Opkod 38: `HyperedgeConflict` (ogólne hiperkrawędzie $u_S \ge 1$ + `OrbitSymmetry` + certyfikowane cięcia Chvátala–Gomory'ego)
  - Opkod 39: `OutputTransfer` (Rule B + C1–C4: transfery testów wyjściowych, sprzężone podstawienia, 16-prostokątne ograniczenie Hamminga)
  - Opkod 40: `SkewAugmentation` (uniwersalne skośne rozszerzenia dla $k \in \{2, 3\}$ nad $K = \mathbb{F}_{2^d}$)
  - `6b99e5f`: naprawiony bug zakończenia `rank` / `solve --resume` (natychmiastowe `EXACT` / `UNSAT` z emisją `--cert`, gdy `probe_lower` lub `lower_cert` zamknie próg).
- **Zweryfikowane wyniki końcowe Rundy 2 (`target/release/sudriter` `6b99e5f`, 9/9 `sudriter verify` PASS):**
  - `MM 2×2×5 = 18`, `MM 2×2×6 = 21`, `MM 2×2×7 = 25` — **EXACT** w `0,67–0,74 ms` (`256–265 B` zstd)
  - `MM 2×3×4 = 20` — **EXACT** w `8,80 ms` (`150 B` zstd; `rank` z GPU: `1,012 s`)
  - `MM 2×3×5 = 25` — **EXACT** w `9,26 ms` (`154 B` zstd; `rank` z GPU: `1,012 s`)
  - `MM 2×3×6 = 30` — **EXACT** w `8,31 ms` (`196 B` zstd; `rank` z GPU: `1,014 s`)
  - `MM 2×4×4 ≥ 25` — `3,05 ms` (`172 B` zstd)
  - `MM 3×3×3 ≥ 21` — `4,46 s` (`314 B` zstd; po przestawieniu kolejności przed `OrbitTransport` cel `~0,15 s`)
  - `SS4 ≥ 27` — `1,24 s` (`92 B` zstd); czysto kodowy Terwilliger SDP na `cap=27` wykazany jako NO-GO przez jawny kod `[27,16,5]` (`split27.json`).

### Plan na Rundę 3 (podział 50% / 50% — nocny bieg autonomiczny + cron co 10 min)
1. **50% Górne ograniczenia GPU + `nodus` (ucieczka z zamkniętych składowych flip-graphu):**
   - **Krytyczny fix `crates/sudriter-search/device/walk.rs:212` (`Walk::reshuffle`):** dodanie mieszania lane'ów **między slotami** (dotąd 50% krawędzi w `walk64` i 75% w `walk128` było permanentnie niewidoczne dla `SS4`, `MM 3×3×5`, `MM 3×4×4`, `MM 4×4×4`!).
   - Sprzężone sąsiedztwa BFS w `local_population`, dywersyfikacja `Anchors` ($\ge 4$), perturbacje sprzężone z `Aut(T)`, włączenie `lns/lahc` w CPU walkerze.
   - Następnie: asynchroniczny **SAT-LNS polisher w `../nodus`** na podschematach 7–12 składników do przeskakiwania między zamkniętymi składowymi flip-graphu.
2. **50% Dolny silnik DAG dla średnich/dużych tensorów + unifikacja reguł nad $\mathbb{F}_{2^d}$:**
   - Usunięcie 3 największych wąskich gardeł zmierzonych w `ROUND2_FINAL.md`: (a) `Lift` spalający 93% CPU na `MM 3×3×4`, (b) `PencilDual` spalający 39 s na `MM 3×3×3 cap=21` (`2 ms` cap + pomijanie 2-plastrów przy `a == 6`), (c) kolejność `OutputTransfer` przed `OrbitTransport` + wpięcie w `probe_root_lower` (`rank MM 3×3×3` od razu `≥ 21`).
   - Wpięcie szybkich, ostro bramkowanych (`<5 µs` pre-check, `1–2 ms` cap, `DescendantGate`) wywołań `SkewAugmentation` (Op 40) i `SimultaneousLifts` (Op 37) w **potomkach DAG-u** (`b.frontier`).
   - Unifikacja algebry nad $\mathbb{F}_{2^d}$ (wyższe rzędy $k$, wielomodalne podniesienia, szukanie praw parametrycznych dla rodzin tensorów).
   - Ewentualny SDT Opkod 41: `../nodus` strukturalny CNF/LRAT dla hiperkrawędzi i profili z `G7`.

### Plan na Rundę 4 (≥50% zupełnie nowa matematyka — „Finite $\mathbb{F}_2$ Tensor Geometry”)
- Badanie **Euclidean / Arithmetic Tensor Geometry** (`openai/math`, koniec 2026) i **Metric Diversity Theory** (Bryant–Tupper, Eto) pod kątem stworzenia **nie-asymptotycznego ($N = 1$), dyskretnego / skwantowanego nad $\mathbb{F}_2$ odpowiednika geometrii tensorowej** (wykraczającego ponad sufit asymptotyczny $n^\omega$ dzięki równaniom Frobeniusa $x^2 = x$, dyskretnej metryce Hamminga i geometrii incydencji sprzężonej z czynnikami rangi 1).
- Twardy filtr Go/No-Go dla każdego pomysłu: 100% uniwersalność, 0 fałszywych UNSAT na losowych tensorach, realna przewaga nad obecnym zestawem opkodów 1–40, i formalizacja w Lean 4 dla zwycięzców.
- **Tryb nocny:** ustawiony 10-minutowy watchdog cron wybudzający koordynatora; swarm pracuje autonomicznie do wyczerpania puli tokenów (wznowienie przez użytkownika ok. 10:00 komendą „kontynuuj”).

---

## 7. Final Closure Summary — Rounds 3 & 4 (`main` = `14e7d19`, 2027-01-02)

All **45 SDT v2 opcodes (`1..=45`)** are now implemented in Rust with zero-trust verification AND formally proved sound in Lean 4 (**4,816 `lake build` jobs**, 0 errors, 0 warnings, 0 `sorry`/`admit`/`axiom`/`unsafe`/`implemented_by`/`extern`/`native_decide`, strictly standard axioms `[propext, Classical.choice, Quot.sound]`).

### 7.1 Complete Table of Landed SDT v2 Opcodes `35..=45`

| Op | Rule Name | Rust Commit | Lean 4 Commit (`0 sorry`) | Key Bounds Proved / Impact | Typical Solve / Cert / Verify |
|---:|---|---|---|---|---|
| **35** | `PencilDual` | `737ac78` | `772c302` | `MM 2×2×5 = 18`, `2×2×6 = 21`, `2×2×7 = 25` (all `2×2×n` exact!) | `0.67–0.76 ms` / `256–265 B` / `2.0 ms` |
| **36** | `SubspaceConflict` | `6b9deee` | `b12c695` | `MM 2×3×4 ≥ 19`, `2×3×5 ≥ 23`, `2×4×4 ≥ 23` (superseded by Op 37/40/41) | `1.3–2.4 s` / `5–28 KB` |
| **37** | `SimultaneousLifts` | `c244275` | `1ea2d19` | `MM 2×3×4 = 20`, `2×3×5 = 25` (EXACT; Finite Support Lemma over $\mathbb{F}_{2^d}$) | `8.1–9.4 ms` / `150–154 B` / `2.0–2.5 ms` |
| **38** | `HyperedgeConflict` | `e6bceb5` | `defb1a9` | General hyperedges $u_S \ge 1$ + `OrbitSymmetry` + Chvátal–Gomory cuts | Generic DAG / root combiner |
| **39** | `OutputTransfer` | `815ec38` | `e10e187` | `MM 3×3×3 ≥ 21` (`72×` faster than `6b9deee` 4.46 s!) | `61.6 ms` / `314 B` / `11.2 ms` |
| **40** | `SkewAugmentation` | `bd0574b` | `d82d567` | `MM 2×3×6 = 30` (EXACT), `MM 2×4×4 ≥ 25` | `2.9–8.4 ms` / `196 B` / `2.2 ms` |
| **41** | `MovingSkew` | `6f9ee12` | `8b51d7f` | `MM 2×4×4 = 26` (EXACT), `MM 2×5×5 ≥ 38` (over $\mathbb{F}_2(t)$) | `1.25–2.97 ms` / `131–139 B` / `1.8–2.4 ms` |
| **42** | `MovingProducts` | `76e992b` | `48616dd` | `MM 2×3×7 = 35`, `2×3×8 = 40`, `2×3×9 = 45`, `2×4×5 ≥ 32`, `3×3×3 ≥ 20` (`503×`), `3×3×4 ≥ 26`, `3×4×4 ≥ 31`, `4×4×4 ≥ 36`, `5×5×5 ≥ 55` | `1.2–29.1 ms` / `133–346 B` / `1.8–2.7 ms` |
| **43** | `AnisotropicKrawtchouk` | `51bf77c` | `dce4c75` | `CutParity` (Mode 0) + `AnisotropicDual` (Mode 1); separates signed AK from all radial+parity LPs on dense `6³` (`17078–17079`), `8×8×12 → ≥23` (with incidence) | `I512` exact; covered in unit tests |
| **44** | `CoupledConductors` | `32c19b4` | `411d15f` | `MM 3×4×4 ≥ 32`, `3×4×5 ≥ 39`, `3×4×6 ≥ 46`, `3×5×5 ≥ 45`, `4×4×4 ≥ 37`, `5×5×5 ≥ 56` (+ unlocks `3×3×4 ≥ 27` given `3×3×3 ≥ 22`) | Chart + child delegation (`reports/math/OPCODE44_AUDIT.md`) |
| **45** | `ProjectionMoments` | `a45595d` | `14e7d19` | Pure-leaf universal rule (0 child proofs on wire!): `MM 3×5×5 ≥ 46`, `4×4×4 ≥ 39` (matches Wu–Peng 2026), `4×4×5 ≥ 45`, `4×5×5 ≥ 53`, `5×5×5 ≥ 59` (+ `4×4×6 ≥ 53`, `5×5×6 ≥ 69`) | `< 1 ms` / `~60–150 B` (`reports/math/OPCODE45_AUDIT.md`) |

*(Note: Opcode 34 `OrbitTransport` was already landed at `2b0d528`/`ecb31a1` and wired into the multi-depth frontier DAG at `0582dd9`. Round 3/4 benchmarks through `51bf77c` are recorded in [`reports/bench/ROUND34_FINAL.md`](reports/bench/ROUND34_FINAL.md); post-Op-44/45 and post-`cb350f8` CUDA/CPU benchmarks follow in Step 2.)*

### 7.2 Round 3A / 3B / 4C Engine, CUDA & Search Upgrades

| Commit | Summary | Measured Impact |
|---|---|---|
| `6b99e5f` | Resumed `rank` / `solve --resume` immediate close when `probe_lower` or `lower_cert` proves optimality/UNSAT | Eliminates wasted wall-time after root closure; emits `--cert` cleanly |
| `a834ec5` | Descendant boost: bound `LiftJob` re-enqueue (`1<<16`/`1<<20`), cap `PencilDual` on frontier (`2 ms`, 250 iters, skip `a==6`), prioritize `OutputTransfer` before `OrbitTransport`, frontier-gate `SkewAugmentation` & `SimultaneousLifts` | `Lift` on `MM 3×3×4`: `223.2 s → 14.6 ms` (**15,288×**); `PencilDual` on `MM 3×3×3 cap=21`: `10.4 ms/call → 0.54 ms/call` (**19×** faster, **21.5×** more prunes); `OutputTransfer` root: `4.46 s → 61.6 ms` (**72×**) |
| `0da2a78` | GPU cross-slot `Walk::reshuffle` fix, coupled `select_local_window`, diverse `Anchors::insert`, fast verified `cuda/sym.rs` symmetries | Restores previously invisible 50% (`walk64`) / 75% (`walk128`) cross-slot flip edges |
| `cdb41af` | Async `../nodus` SAT-LNS sub-scheme polisher (`crates/sudriter-search/src/sat_lns.rs`) | Verified non-rejected jumps on `SS4` (4 jumps / 85 attempts) & `MM 4×4×4` (4 jumps / 94 attempts) at `1.60–1.64 Gflips/s` |
| `7f4f93b`–`88ce7a8` | Reusable tensor analysis (`--analysis-secs`), guided search, CUDA walk diversity/mask-change tracking, schema-compatible Visualis profiles | Persistent telemetry and resume-safe profiling |
| `cb350f8` | Round 4C: verified global CUDA anchor exchanges (`cuda/escape.rs`) + universal block composition seeds (`seeds/blocks.rs`, `seeds/blocks/split.rs`) | `MM 2×3×7 = 35` exact block reliability: `12/12` (`0.583 s` median) vs `5/12` direct; `MM 4×4×4` 47-term global exchange generates 48 distinct verified schemes (5 rank histograms) in `4.64 µs` |

---

## 8. Catalog of Dead Ends, Provable Barriers & NO-GO Results (Do Not Repeat)

1. **Continuous 1-mode LP ceiling & 1D `Step::Cover` blocked axes** ([`reports/math/PROPOSAL.md`](reports/math/PROPOSAL.md)):
   - Even with 2-slice pencils and Koszul flattenings, 1-mode LP caps at **`21.43` on `MM 2×3×5`** and **`18.36` on `MM 3×3×3`**.
   - 1D `Step::Cover` is completely blocked at depth 0 on `MM 2×2×5 (17)`, `MM 3×3×3 (22)`, `MM 2×3×4 (19)`, `MM 2×3×5 (24)`, and `SS4 (27)`.
   - **Action:** Do NOT pursue further purely continuous 1-mode LP tweaks without integrality, multi-mode substitutions, or moving charts.

2. **SAT-LNS window enlargement `k = 13..18` & guarded 4-product bridges** ([`reports/astra/ASTRA_UPPER_RECORDS_REPORT.md`](reports/astra/ASTRA_UPPER_RECORDS_REPORT.md), [`reports/astra/UPPER_SPAN_AUDIT.md`](reports/astra/UPPER_SPAN_AUDIT.md)):
   - Across 36 windows (`k = 13..18`, 180 ms Nodus limit), unfixed reductions hit `0/36` SAT (`36` unknown, median `83,840` clauses); in the guided/random `+1`/`+2` and excluded-triple arms, **`24/24` SAT outputs remained in their original flip component**.
   - Guarded 4-product bridges slowed walks `10×` (`0.0417 s → 0.423 s`) and all 10 equal-length `SS4` departures stayed GL/transpose images of the original component; Q1 never returned to 31 with $\ge 3$ new directions.
   - **Action:** Keep production SAT-LNS windows at **`k = 7..12`**; do NOT raise the window cap alone or deploy the bridge guard.

3. **OpenAI ETG / CAT(0) tripod, Bryant–Tupper, $N=1$ Crofton, nuclear-norm, AR & unsigned radial relaxations** ([`reports/deep-research/ds04.md`](reports/deep-research/ds04.md), [`reports/astra/ASTRA_ETG_F2_REPORT.md`](reports/astra/ASTRA_ETG_F2_REPORT.md), [`reports/astra/ASTRA_ETG_TWO_REPORT.md`](reports/astra/ASTRA_ETG_TWO_REPORT.md)):
   - CAT(0) contact-tripod bound $\lceil m^{9/4} \rceil$ overtakes $3m^2 - O(m^{5/3})$ coding bounds only for **`m > 81`** (`MM 4×4×4` gets `23` vs our `39`), and general spectral functionals are capped by $\sigma_3(F) = 2/\sqrt{3} \approx 1.1547$ (with Euclidean flat prices capped at $\omega \ge 2$).
   - $N=1$ Crofton cut-rank preflats violate direct-sum additivity and collapse to $\le n$; ambient nuclear-norm $\|T\|_*/\|T\|_\sigma$ fails under cancellation (rank-2 $T_\varepsilon \to W$-state reaches `2.25 > 2`) and is NP-hard; AR/PR/slice ranks cap at $n$.
   - Unsigned radial (+ cut parity) LPs hit provable rational primal barriers (`SS4 cap=27`, `MM 4×4×4 cap=30`, dense `10×10×16 cap=31`). Only **signed `AnisotropicKrawtchouk` (Op 43)** strictly separates from all per-axis radial+parity LPs (proven on dense `6³` seeds `17078–17079` at `cap=12`).
   - **Action:** Do NOT pursue $N=1$ Crofton, nuclear-norm, or unsigned radial-only relaxations.

4. **Bilinear forms scheme $H_2(a,b)$ Delsarte/MacWilliams LP, 3-axis coupled LP & Koszul/Young/hook flattenings** ([`reports/segre-dual/report.md`](reports/segre-dual/report.md)):
   - Strongest combined LP achieves only **`SS3 ≤ 14`, `MM3 ≤ 18`, `SS4 ≤ 23`** (0 false cuts, **NO-GO** at headline targets).
   - Explicit binary subspace counterexamples survive every tested histogram test and numerical quadratic Hilbert-function test: **`MM3` at dim 21** (34 Segre points spanning just dim 12) and **`SS4` at dim 27** (81 Segre points spanning just dim 12).
   - Koszul measured/ceiling: `SS3 10/12`, `MM3 15/17`, `SS4 18/23`; divided-power hook: `10/10`, `10/11`, `17/18`; 3-slice commutator: `9`, `14`, `15`.
   - **Action:** Do NOT retry $H_2(a,b)$ Delsarte, 3-pair histogram coupling, or Koszul/hook flattenings alone on `SS3`/`MM3`/`SS4`.

5. **Exact remaining barriers on the open frontier**:
   - **`SS4 cap=27`** ([`reports/astra/ASTRA_SS4_REPORT.md`](reports/astra/ASTRA_SS4_REPORT.md), [`reports/astra/ASTRA_ETG_TWO_REPORT.md`](reports/astra/ASTRA_ETG_TWO_REPORT.md), [`reports/astra/ASTRA_FRONTIER_REPORT.md`](reports/astra/ASTRA_FRONTIER_REPORT.md)): A binary **`[27,16,5]`** code survives rank histogram, two-pass aggregate pricing, coordinate caps, split/Terwilliger PSD tests, and 4-family PSD; signed AK holds with $w_h \ge \max(d_h, 6)$; two-erasure stops at length 19; `split27` & `color27` are eliminated, leaving $\le 1$ weight-4 word in any shortest cap-27 model, but unrestricted `cap=27` stays OPEN (`27 ≤ R ≤ 32`).
   - **`MM 3×3×3 cap=21..22`** ([`reports/astra/ASTRA_MM333_REPORT.md`](reports/astra/ASTRA_MM333_REPORT.md), [`reports/astra/ASTRA_MM333_22_REPORT.md`](reports/astra/ASTRA_MM333_22_REPORT.md)): Op 39 proves `≥ 21` in `61.6 ms`, while `cap=22` remains open without a global root cover (split weight $\ge 28$ required; only radius-3 local neighborhoods and 5 distributions excluded; Tomar 2026 needed ~530k vCPU-hours).
   - **`MM 2×4×5 cap=32`, `MM 3×4×4 cap=32`, `MM 3×4×5 cap=39`** ([`reports/astra/ASTRA_ROUND4B_REPORT.md`](reports/astra/ASTRA_ROUND4B_REPORT.md)): Remain open under Op 45 (`ProjectionMoments`) alone; `MM 3×3×4 cap=26` needs `MM 3×3×3 ≥ 22` as child in Op 44.
   - **Frontier memory pressure:** `MM 3×4×4`, `MM 4×4×4`, `SS4`, `MM 3×3×5` hit `ReclaimStalled` around `595–660 MiB` RSS under default `--frontier-mib 1024` during 30 s `rank` runs when `ref=0`.

---

## 9. Open Promising Directions (Post-Round 4)

1. **Quadratic Diagonal test ($d_{\mathrm{diag}} = r - \dim(M_U / L_U)$)** ([`reports/segre-dual/report.md`](reports/segre-dual/report.md)): The single tested criterion that **rejects both explicit binary counterexamples** (`MM3` dim 21 and `SS4` dim 27) with 0 false cuts. Global necessity/branching over candidate spaces remains open and high-leverage.
2. **Higher-order / rank-2 `ProjectionMoments` & wider charts**: Extending Opcode 45 beyond single rank-1 pivots / rank-1 mean & rank-$(n-1)$ reverse-pair quadratic moment (e.g., rank-2 projection moments, $n \ge 8$ with `I512` arithmetic, or combining Op 45's pure-leaf bounds with Op 44's `CoupledConductors` recursion / `BranchKey::Subspace` DAG).
3. **Global escape & block composition tuning for upper bounds**: Pairing `cuda/escape.rs` and `seeds/blocks.rs` (`cb350f8`) with larger `--frontier-mib` / targeted `k = 7..12` SAT-LNS scheduling and span-change anchor filtering (`UPPER_SPAN_AUDIT.md`) to avoid wasting cycles inside closed components on `SS4`, `MM 3×4×4`, `MM 3×3×5`, and `MM 4×4×4`.
4. **Full Op 44/45 integration benchmarks & CLI tuning**: Run Step 2 post-`14e7d19` CUDA/CPU benchmark suite (including `ProjectionMoments` and `CoupledConductors` firing order / latency, and `MM 4×4×4 ≥ 39`, `MM 5×5×5 ≥ 59`, `MM 3×5×5 ≥ 46`, `MM 4×4×5 ≥ 45`, `MM 4×5×5 ≥ 53`).

---

## 10. Complete Index of Archived Reports (`reports/`, 51 files)

### Architecture (`reports/arch/`)
- [`design.md`](reports/arch/design.md)
- [`phase2a3_orbit_dag.md`](reports/arch/phase2a3_orbit_dag.md)
- [`phase2b2_subspace_conflict.md`](reports/arch/phase2b2_subspace_conflict.md)
- [`round3_blueprint.md`](reports/arch/round3_blueprint.md)

### Math Proposals & Audits (`reports/math/`)
- [`PROPOSAL.md`](reports/math/PROPOSAL.md)
- [`CG_HYPEREDGE_REPORT.md`](reports/math/CG_HYPEREDGE_REPORT.md)
- [`UNIFIED_AND_ETG.md`](reports/math/UNIFIED_AND_ETG.md)
- [`OPCODE44_AUDIT.md`](reports/math/OPCODE44_AUDIT.md)
- [`OPCODE45_AUDIT.md`](reports/math/OPCODE45_AUDIT.md)

### Astra Research Reports (`reports/astra/`)
- [`ASTRA1_REPORT.md`](reports/astra/ASTRA1_REPORT.md)
- [`ASTRA_MM333_REPORT.md`](reports/astra/ASTRA_MM333_REPORT.md)
- [`ASTRA_MM333_22_REPORT.md`](reports/astra/ASTRA_MM333_22_REPORT.md)
- [`ASTRA_SS4_REPORT.md`](reports/astra/ASTRA_SS4_REPORT.md)
- [`ASTRA_FRONTIER_REPORT.md`](reports/astra/ASTRA_FRONTIER_REPORT.md)
- [`ASTRA_MOVING_GEN_REPORT.md`](reports/astra/ASTRA_MOVING_GEN_REPORT.md)
- [`ASTRA_CHAR2_GROWTH_REPORT.md`](reports/astra/ASTRA_CHAR2_GROWTH_REPORT.md)
- [`CHAR2_BASE_LEMMAS.md`](reports/astra/CHAR2_BASE_LEMMAS.md)
- [`CHAR2_GRAPH_KERNEL.md`](reports/astra/CHAR2_GRAPH_KERNEL.md)
- [`ASTRA_ETG_F2_REPORT.md`](reports/astra/ASTRA_ETG_F2_REPORT.md)
- [`ASTRA_ETG_TWO_REPORT.md`](reports/astra/ASTRA_ETG_TWO_REPORT.md)
- [`ASTRA_ROUND4B_REPORT.md`](reports/astra/ASTRA_ROUND4B_REPORT.md)
- [`ROUND4B_BASE_LEMMAS.md`](reports/astra/ROUND4B_BASE_LEMMAS.md)
- [`LEAN45_DONE.md`](reports/astra/LEAN45_DONE.md)
- [`ASTRA_UPPER_RECORDS_REPORT.md`](reports/astra/ASTRA_UPPER_RECORDS_REPORT.md)
- [`UPPER_INTEGRATION_DONE.md`](reports/astra/UPPER_INTEGRATION_DONE.md)
- [`UPPER_SPAN_AUDIT.md`](reports/astra/UPPER_SPAN_AUDIT.md)

### Segre-Dual Investigation & Compact CSV Data (`reports/segre-dual/`)
- [`report.md`](reports/segre-dual/report.md)
- [`PROMPT.md`](reports/segre-dual/PROMPT.md)
- CSVs: [`bfs_soundness.csv`](reports/segre-dual/bfs_soundness.csv), [`bias.csv`](reports/segre-dual/bias.csv), [`cosets.csv`](reports/segre-dual/cosets.csv), [`flattening_bounds.csv`](reports/segre-dual/flattening_bounds.csv), [`flattenings.csv`](reports/segre-dual/flattenings.csv), [`ker_spectra.csv`](reports/segre-dual/ker_spectra.csv), [`lp_bounds.csv`](reports/segre-dual/lp_bounds.csv), [`orbits.csv`](reports/segre-dual/orbits.csv), [`quadratic.csv`](reports/segre-dual/quadratic.csv), [`random_expectation.csv`](reports/segre-dual/random_expectation.csv), [`syzygies.csv`](reports/segre-dual/syzygies.csv), [`witness_spectra.csv`](reports/segre-dual/witness_spectra.csv)

### Benchmarks (`reports/bench/`)
- [`BASELINE.md`](reports/bench/BASELINE.md)
- [`AFTER_2A.md`](reports/bench/AFTER_2A.md)
- [`AFTER_2B2_PARTB.md`](reports/bench/AFTER_2B2_PARTB.md)
- [`FINAL_2B.md`](reports/bench/FINAL_2B.md)
- [`DESCENDANT_PROFILE.md`](reports/bench/DESCENDANT_PROFILE.md)
- [`ROUND2_FINAL.md`](reports/bench/ROUND2_FINAL.md)
- [`ROUND34_FINAL.md`](reports/bench/ROUND34_FINAL.md)
- [`FINAL_CUDA_BENCH_OP45.md`](reports/bench/FINAL_CUDA_BENCH_OP45.md)

### Deep Research Notes (`reports/deep-research/`)
- [`ds01.md`](reports/deep-research/ds01.md)
- [`ds02.md`](reports/deep-research/ds02.md)
- [`ds03.md`](reports/deep-research/ds03.md)
- [`ds04.md`](reports/deep-research/ds04.md)
