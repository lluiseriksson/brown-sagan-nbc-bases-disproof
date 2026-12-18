/-
  BrownSaganNBC.lean
  Pure-Init Lean 4.36.0 formalization accompanying:
  "Disproof of the Brown-Sagan and Egilsson-Kubitzke NBC-Basis Conjectures
   via Planar Subdivisions of K_4, Exact Thresholds, and Characteristic Obstructions"
  Author: Lluis Eriksson (2026)

  Axioms used: subset of {propext, Quot.sound} (verified by AuditAxioms.lean and leanchecker --fresh).
  Zero `sorry`, zero `admit`, zero `native_decide`, compiled with `warningAsError = true`.
-/

namespace BrownSaganNBC

/-! ### Section 1: General Algebraic Infrastructure -/

/-- Cardinality factorization lemma supporting the Block Factorization Theorem:
    if |S_i| <= d_i with d_i > 0 and |S_1| * |S_2| = d_1 * d_2, then |S_1| = d_1 and |S_2| = d_2. -/
theorem product_card_factorization {a1 a2 d1 d2 : Nat}
    (ha1 : a1 ≤ d1) (ha2 : a2 ≤ d2) (hd1 : 0 < d1) (hd2 : 0 < d2)
    (hprod : a1 * a2 = d1 * d2) : a1 = d1 ∧ a2 = d2 := by
  constructor
  · by_cases h : a1 < d1
    · have h1 : a1 * a2 ≤ a1 * d2 := Nat.mul_le_mul_left a1 ha2
      have h2 : a1 * d2 < d1 * d2 := Nat.mul_lt_mul_of_pos_right h hd2
      omega
    · omega
  · by_cases h : a2 < d2
    · have h1 : a1 * a2 ≤ d1 * a2 := Nat.mul_le_mul_right a2 ha1
      have h2 : d1 * a2 < d1 * d2 := Nat.mul_lt_mul_of_pos_left h hd1
      omega
    · omega

/-- Strict excess in one block preserves strict excess in the Cartesian product. -/
theorem product_card_strict_excess {a1 a2 d1 d2 : Nat}
    (ha1 : d1 < a1) (ha2 : d2 ≤ a2) (hd2 : 0 < d2) : d1 * d2 < a1 * a2 := by
  have h1 : d1 * d2 < a1 * d2 := Nat.mul_lt_mul_of_pos_right ha1 hd2
  have h2 : a1 * d2 ≤ a1 * a2 := Nat.mul_le_mul_left a1 ha2
  omega

/-- Monomial sign factor under diagonal sign flip x_i |-> eps_i * x_i (eps_i in {-1, 1}). -/
def signPow (eps : Int) (e : Nat) : Int :=
  if e % 2 == 0 then 1 else eps

theorem signPow_sq_eq_one (eps : Int) (heps : eps = 1 ∨ eps = -1) (e : Nat) :
    signPow eps e * signPow eps e = 1 := by
  unfold signPow
  cases h : (e % 2 == 0)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rcases heps with rfl | rfl <;> decide
  · simp

/-- Product of sign factors over a list of (sign, exponent) pairs squares to 1. -/
def monomialSign : List (Int × Nat) → Int
  | [] => 1
  | (eps, e) :: rest => signPow eps e * monomialSign rest

theorem monomialSign_sq_eq_one :
    ∀ l : List (Int × Nat), (∀ p ∈ l, p.1 = 1 ∨ p.1 = -1) →
      monomialSign l * monomialSign l = 1
  | [], _ => by decide
  | (eps, e) :: rest, h => by
      have hhead : eps = 1 ∨ eps = -1 := h (eps, e) (List.Mem.head rest)
      have htail : ∀ p ∈ rest, p.1 = 1 ∨ p.1 = -1 := fun p hp => h p (List.Mem.tail _ hp)
      have h1 := signPow_sq_eq_one eps hhead e
      have h2 := monomialSign_sq_eq_one rest htail
      unfold monomialSign
      have hassoc : (signPow eps e * monomialSign rest) * (signPow eps e * monomialSign rest) =
                    (signPow eps e * signPow eps e) * (monomialSign rest * monomialSign rest) := by
        simp only [Int.mul_assoc, Int.mul_left_comm]
      rw [hassoc, h1, h2]; decide

/-- Exact integer dot product. -/
def dotInt : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => a * b + dotInt as bs

/-- If M * w = 0 over Z, then M * w = 0 (mod p) for EVERY p. -/
theorem dotInt_zero_implies_mod_zero (row w : List Int) (p : Int)
    (h : dotInt row w = 0) : dotInt row w % p = 0 := by
  rw [h]; exact Int.zero_emod p

theorem dotInt_dvd_of_all_dvd (c w : List Int) (p : Int)
    (hdvd : ∀ x ∈ w, p ∣ x) : p ∣ dotInt c w := by
  induction c generalizing w with
  | nil =>
      simp only [dotInt]
      exact Int.dvd_zero p
  | cons a as ih =>
      cases w with
      | nil =>
          simp only [dotInt]
          exact Int.dvd_zero p
      | cons b bs =>
          simp only [dotInt]
          have hb : p ∣ b := hdvd b (List.Mem.head bs)
          have h1 : p ∣ a * b := Int.dvd_mul_of_dvd_right hb
          have h2 : p ∣ dotInt as bs := ih bs (fun x hx => hdvd x (List.Mem.tail b hx))
          exact Int.dvd_add h1 h2

/-- A primitive integer vector (witnessed by Bezout c . w = 1) is nonzero mod p for EVERY p > 1. -/
theorem primitive_vector_nonzero_mod_p (c w : List Int) (p : Int) (hp : 1 < p)
    (hbez : dotInt c w = 1) : ¬ (∀ x ∈ w, p ∣ x) := by
  intro hall
  have h1 : p ∣ dotInt c w := dotInt_dvd_of_all_dvd c w p hall
  rw [hbez] at h1
  have hle : p ≤ 1 := Int.le_of_dvd (by decide) h1
  omega

/-- Left-inverse surjectivity mod p: if (B * M)_{i,j} = delta * delta_{i,j} and u * delta = 1 (mod p),
    then u * (B * M)_{i,j} = delta_{i,j} (mod p). -/
theorem left_inverse_entry_mod_p (val delta u p : Int) (isDiag : Bool)
    (hBM : val = if isDiag then delta else 0)
    (hu : (u * delta) % p = 1 % p) :
    (u * val) % p = (if isDiag then 1 else 0) % p := by
  cases isDiag
  · simp only [Bool.false_eq_true, ↓reduceIte] at hBM ⊢
    rw [hBM, Int.mul_zero]
  · simp only [↓reduceIte] at hBM ⊢
    rw [hBM, hu]


/-! ### Section 2: Exact 3D Box-Minus-Ideal Semantic Counting & Inclusion-Exclusion -/

/-- Recursive finite sum sum_{i=0}^{n-1} f i. -/
def sumRange : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumRange n f + f n

theorem sumRange_const (n c : Nat) : sumRange n (fun _ => c) = n * c := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih =>
      simp only [sumRange, ih]
      rw [Nat.succ_mul]

theorem sumRange_add (n : Nat) (f g : Nat → Nat) :
    sumRange n (fun i => f i + g i) = sumRange n f + sumRange n g := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih =>
      simp only [sumRange, ih]
      omega

theorem sumRange_congr (n : Nat) (f g : Nat → Nat) (h : ∀ i, i < n → f i = g i) :
    sumRange n f = sumRange n g := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih =>
      simp only [sumRange]
      rw [ih (fun i hi => h i (by omega)), h k (by omega)]

theorem sumRange_shift (n a : Nat) (f : Nat → Nat) :
    sumRange n (fun i => if a ≤ i then f (i - a) else 0) = sumRange (n - a) f := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih =>
      simp only [sumRange, ih]
      by_cases h : a ≤ k
      · have hsub : k + 1 - a = (k - a) + 1 := by omega
        simp [h, hsub, sumRange]
      · have hsub : k + 1 - a = 0 := by omega
        have hsub0 : k - a = 0 := by omega
        simp [h, hsub, hsub0, sumRange]

/-- Triple sum over the 3D integer box [0, L0) x [0, L1) x [0, L2). -/
def countBox (L0 L1 L2 : Nat) (p : Nat → Nat → Nat → Bool) : Nat :=
  sumRange L0 (fun x => sumRange L1 (fun y => sumRange L2 (fun z => if p x y z then 1 else 0)))

/-- Does monomial (x, y, z) avoid the upper order ideal generated by `gens`? -/
def avoids (gens : List (Nat × Nat × Nat)) (x y z : Nat) : Bool :=
  !gens.any (fun g => decide (g.1 ≤ x ∧ g.2.1 ≤ y ∧ g.2.2 ≤ z))

/-- Literal cardinality of [0, L0) x [0, L1) x [0, L2) minus the upper ideal U(gens). -/
def countBoxMinus (L0 L1 L2 : Nat) (gens : List (Nat × Nat × Nat)) : Nat :=
  countBox L0 L1 L2 (avoids gens)

/-- Structurally recursive 3D inclusion-exclusion formula (fuel >= gens.length). -/
def ieCountFuel : Nat → Nat → Nat → Nat → List (Nat × Nat × Nat) → Int
  | 0, L0, L1, L2, _ => ((L0 * L1 * L2 : Nat) : Int)
  | _ + 1, L0, L1, L2, [] => ((L0 * L1 * L2 : Nat) : Int)
  | n + 1, L0, L1, L2, (a, b, c) :: rest =>
      ieCountFuel n L0 L1 L2 rest -
      ieCountFuel n (L0 - a) (L1 - b) (L2 - c)
        (rest.map fun g => (g.1 - a, g.2.1 - b, g.2.2 - c))

def ieCount (L0 L1 L2 : Nat) (gens : List (Nat × Nat × Nat)) : Int :=
  ieCountFuel gens.length L0 L1 L2 gens

theorem avoids_shift (a b c x' y' z' : Nat) (rest : List (Nat × Nat × Nat)) :
    avoids rest (x' + a) (y' + b) (z' + c) =
    avoids (rest.map fun g => (g.1 - a, g.2.1 - b, g.2.2 - c)) x' y' z' := by
  unfold avoids
  congr 1
  induction rest with
  | nil => rfl
  | cons g gs ih =>
      simp only [List.map_cons, List.any_cons]
      have hhead : decide (g.1 ≤ x' + a ∧ g.2.1 ≤ y' + b ∧ g.2.2 ≤ z' + c) =
                   decide (g.1 - a ≤ x' ∧ g.2.1 - b ≤ y' ∧ g.2.2 - c ≤ z') := by
        by_cases h1 : g.1 ≤ x' + a ∧ g.2.1 ≤ y' + b ∧ g.2.2 ≤ z' + c
        · have _ : g.1 - a ≤ x' ∧ g.2.1 - b ≤ y' ∧ g.2.2 - c ≤ z' := by omega
          simp [h1]
        · have _ : ¬ (g.1 - a ≤ x' ∧ g.2.1 - b ≤ y' ∧ g.2.2 - c ≤ z') := by omega
          simp [h1]
      rw [hhead, ih]

theorem countBox_avoids_nil (L0 L1 L2 : Nat) :
    countBoxMinus L0 L1 L2 [] = L0 * L1 * L2 := by
  unfold countBoxMinus countBox avoids
  simp only [List.any_nil, Bool.not_false, ↓reduceIte]
  have h2 : sumRange L2 (fun _ => 1) = L2 := by rw [sumRange_const, Nat.mul_one]
  simp only [h2]
  have h1 : sumRange L1 (fun _ => L2) = L1 * L2 := sumRange_const L1 L2
  simp only [h1]
  rw [sumRange_const, Nat.mul_assoc]

theorem countBox_avoids_cons (L0 L1 L2 a b c : Nat) (rest : List (Nat × Nat × Nat)) :
    countBoxMinus L0 L1 L2 rest =
    countBoxMinus L0 L1 L2 ((a, b, c) :: rest) +
    countBoxMinus (L0 - a) (L1 - b) (L2 - c)
      (rest.map fun g => (g.1 - a, g.2.1 - b, g.2.2 - c)) := by
  unfold countBoxMinus countBox
  have hpt : ∀ x y z,
      (if avoids rest x y z then 1 else 0) =
      (if avoids ((a, b, c) :: rest) x y z then 1 else 0) +
      (if a ≤ x then if b ≤ y then if c ≤ z then
        (if avoids rest x y z then 1 else 0) else 0 else 0 else 0) := by
    intro x y z
    unfold avoids
    simp only [List.any_cons]
    by_cases hdom : a ≤ x ∧ b ≤ y ∧ c ≤ z
    · rcases hdom with ⟨ha, hb, hc⟩
      simp [ha, hb, hc]
    · have hfd : decide (a ≤ x ∧ b ≤ y ∧ c ≤ z) = false := decide_eq_false hdom
      simp only [hfd, Bool.false_or]
      by_cases ha : a ≤ x
      · by_cases hb : b ≤ y
        · have hc : ¬ (c ≤ z) := fun hc => hdom ⟨ha, hb, hc⟩
          simp [ha, hb, hc]
        · simp [ha, hb]
      · simp [ha]
  have hsum : sumRange L0 (fun x => sumRange L1 (fun y => sumRange L2 (fun z => if avoids rest x y z then 1 else 0))) =
      sumRange L0 (fun x => sumRange L1 (fun y => sumRange L2 (fun z => if avoids ((a, b, c) :: rest) x y z then 1 else 0))) +
      sumRange L0 (fun x => sumRange L1 (fun y => sumRange L2 (fun z =>
        if a ≤ x then if b ≤ y then if c ≤ z then (if avoids rest x y z then 1 else 0) else 0 else 0 else 0))) := by
    have hstep1 : ∀ x y,
        sumRange L2 (fun z => if avoids rest x y z then 1 else 0) =
        sumRange L2 (fun z => if avoids ((a, b, c) :: rest) x y z then 1 else 0) +
        sumRange L2 (fun z => if a ≤ x then if b ≤ y then if c ≤ z then (if avoids rest x y z then 1 else 0) else 0 else 0 else 0) := by
      intro x y
      rw [← sumRange_add]
      exact sumRange_congr L2 _ _ (fun z _ => hpt x y z)
    have hstep2 : ∀ x,
        sumRange L1 (fun y => sumRange L2 (fun z => if avoids rest x y z then 1 else 0)) =
        sumRange L1 (fun y => sumRange L2 (fun z => if avoids ((a, b, c) :: rest) x y z then 1 else 0)) +
        sumRange L1 (fun y => sumRange L2 (fun z => if a ≤ x then if b ≤ y then if c ≤ z then (if avoids rest x y z then 1 else 0) else 0 else 0 else 0)) := by
      intro x
      rw [← sumRange_add]
      exact sumRange_congr L1 _ _ (fun y _ => hstep1 x y)
    rw [← sumRange_add]
    exact sumRange_congr L0 _ _ (fun x _ => hstep2 x)
  rw [hsum]
  congr 1
  have hshiftZ : ∀ x y, a ≤ x → b ≤ y →
      sumRange L2 (fun z => if c ≤ z then (if avoids rest x y z then 1 else 0) else 0) =
      sumRange (L2 - c) (fun z' => if avoids rest x y (z' + c) then 1 else 0) := by
    intro x y _ _
    rw [← sumRange_shift L2 c (fun z' => if avoids rest x y (z' + c) then 1 else 0)]
    apply sumRange_congr L2
    intro z _
    by_cases hc : c ≤ z
    · have hsub : z - c + c = z := by omega
      simp [hc, hsub]
    · simp [hc]
  have hzeroZ : sumRange L2 (fun _ => 0) = 0 := by rw [sumRange_const, Nat.mul_zero]
  have hzeroY : sumRange L1 (fun _ => 0) = 0 := by rw [sumRange_const, Nat.mul_zero]
  have hshiftY : ∀ x, a ≤ x →
      sumRange L1 (fun y => sumRange L2 (fun z =>
        if b ≤ y then if c ≤ z then (if avoids rest x y z then 1 else 0) else 0 else 0)) =
      sumRange (L1 - b) (fun y' => sumRange (L2 - c) (fun z' => if avoids rest x (y' + b) (z' + c) then 1 else 0)) := by
    intro x hx
    rw [← sumRange_shift L1 b (fun y' => sumRange (L2 - c) (fun z' => if avoids rest x (y' + b) (z' + c) then 1 else 0))]
    apply sumRange_congr L1
    intro y _
    by_cases hb : b ≤ y
    · have hsub : y - b + b = y := by omega
      simp only [hb, ↓reduceIte, hsub]
      exact hshiftZ x y hx hb
    · simp only [hb, ↓reduceIte, hzeroZ]
  rw [← sumRange_shift L0 a (fun x' => sumRange (L1 - b) (fun y' => sumRange (L2 - c) (fun z' =>
    if avoids (rest.map fun g => (g.1 - a, g.2.1 - b, g.2.2 - c)) x' y' z' then 1 else 0)))]
  apply sumRange_congr L0
  intro x _
  by_cases ha : a ≤ x
  · simp only [ha, ↓reduceIte]
    rw [hshiftY x ha]
    apply sumRange_congr (L1 - b)
    intro y' _
    apply sumRange_congr (L2 - c)
    intro z' _
    have hEq : avoids rest x (y' + b) (z' + c) =
               avoids (rest.map fun g => (g.1 - a, g.2.1 - b, g.2.2 - c)) (x - a) y' z' := by
      have hs : avoids rest x (y' + b) (z' + c) = avoids rest ((x - a) + a) (y' + b) (z' + c) := by
        congr 1; omega
      rw [hs, avoids_shift]
    rw [hEq]
  · simp [ha, hzeroZ, hzeroY]

theorem ieCountFuel_eq_countBoxMinus (n L0 L1 L2 : Nat) (gens : List (Nat × Nat × Nat))
    (hlen : gens.length ≤ n) :
    ieCountFuel n L0 L1 L2 gens = (countBoxMinus L0 L1 L2 gens : Int) := by
  induction n generalizing L0 L1 L2 gens with
  | zero =>
      cases gens with
      | nil => simp [ieCountFuel, countBox_avoids_nil]
      | cons _ _ => simp at hlen
  | succ k ih =>
      cases gens with
      | nil => simp [ieCountFuel, countBox_avoids_nil]
      | cons g rest =>
          rcases g with ⟨a, b, c⟩
          simp only [List.length_cons] at hlen
          have h1 : rest.length ≤ k := by omega
          have h2 : (rest.map fun g => (g.1 - a, g.2.1 - b, g.2.2 - c)).length ≤ k := by
            simp only [List.length_map]; omega
          simp only [ieCountFuel]
          rw [ih L0 L1 L2 rest h1, ih (L0 - a) (L1 - b) (L2 - c) _ h2]
          have hc := countBox_avoids_cons L0 L1 L2 a b c rest
          omega

/-- Main semantic soundness theorem: recursive 3D inclusion-exclusion equals the exact
    cardinality of the box minus the upper ideal for ALL bounds and ALL generator lists. -/
theorem ieCount_eq_countBoxMinus (L0 L1 L2 : Nat) (gens : List (Nat × Nat × Nat)) :
    ieCount L0 L1 L2 gens = (countBoxMinus L0 L1 L2 gens : Int) :=
  ieCountFuel_eq_countBoxMinus gens.length L0 L1 L2 gens (Nat.le_refl _)


/-! ### Section 3: Pure-Nat Kernel-Fast Symbolic Polynomial Engine (Shifted at t = s - sMin) -/

/-- Univariate integer polynomial as list of coefficients [a0, a1, ...] (for 15-partition identity). -/
def polyEval (p : List Int) (x : Int) : Int :=
  p.foldr (fun c acc => c + x * acc) 0

def polyAdd : List Int → List Int → List Int
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: polyAdd p q

def polyScale (k : Int) (p : List Int) : List Int :=
  p.map (fun c => k * c)

def polyMul : List Int → List Int → List Int
  | [], _ => []
  | a :: p, q => polyAdd (polyScale a q) (0 :: polyMul p q)

theorem polyEval_add (p q : List Int) (x : Int) :
    polyEval (polyAdd p q) x = polyEval p x + polyEval q x := by
  induction p generalizing q with
  | nil => simp only [polyAdd, polyEval, List.foldr_nil, Int.zero_add]
  | cons a p ih =>
      cases q with
      | nil => simp only [polyAdd, polyEval, List.foldr_nil, Int.add_zero]
      | cons b q =>
          simp only [polyAdd, polyEval, List.foldr_cons]
          have h := ih q; unfold polyEval at h; rw [h, Int.mul_add]; omega

theorem polyEval_scale (k : Int) (p : List Int) (x : Int) :
    polyEval (polyScale k p) x = k * polyEval p x := by
  induction p with
  | nil => simp only [polyScale, List.map_nil, polyEval, List.foldr_nil, Int.mul_zero]
  | cons a p ih =>
      simp only [polyScale, List.map_cons, polyEval, List.foldr_cons]
      unfold polyScale polyEval at ih
      rw [ih, Int.mul_add]
      have hassoc : x * (k * List.foldr (fun c acc => c + x * acc) 0 p) =
                    k * (x * List.foldr (fun c acc => c + x * acc) 0 p) := by
        simp only [Int.mul_left_comm]
      rw [hassoc]

theorem polyEval_mul (p q : List Int) (x : Int) :
    polyEval (polyMul p q) x = polyEval p x * polyEval q x := by
  induction p with
  | nil => simp only [polyMul, polyEval, List.foldr_nil, Int.zero_mul]
  | cons a p ih =>
      simp only [polyMul]
      rw [polyEval_add, polyEval_scale]
      simp only [polyEval, List.foldr_cons, Int.zero_add]
      unfold polyEval at ih
      rw [ih, Int.add_mul, Int.mul_assoc]

/-- Nonnegative affine linear form c1 * t + c0 in pure Nat (for t = s - sMin >= 0). -/
structure NLin where
  c1 : Nat
  c0 : Nat
deriving DecidableEq, Repr

def NLin.eval (f : NLin) (t : Nat) : Nat := f.c1 * t + f.c0
def NLin.add (f g : NLin) : NLin := ⟨f.c1 + g.c1, f.c0 + g.c0⟩
def NLin.zero : NLin := ⟨0, 0⟩

/-- Fast pure-Nat zero check (direct Nat.beq, no DecidableEq overhead). -/
def NLin.isZero (f : NLin) : Bool :=
  Nat.beq f.c1 0 && Nat.beq f.c0 0

private theorem NLin.eq_zero_of_isZero (f : NLin) (h : f.isZero = true) : f = NLin.zero := by
  rcases f with ⟨c1, c0⟩
  unfold NLin.isZero at h
  have h1 : Nat.beq c1 0 = true := by cases a : Nat.beq c1 0 <;> simp [a] at h; rfl
  have h0 : Nat.beq c0 0 = true := by cases a : Nat.beq c1 0 <;> cases b : Nat.beq c0 0 <;> simp [a, b] at h; rfl
  have hc1 : c1 = 0 := Nat.eq_of_beq_eq_true h1
  have hc0 : c0 = 0 := Nat.eq_of_beq_eq_true h0
  subst hc1; subst hc0; rfl

/-- Pure-Nat symbolic truncated subtraction on NLin using direct Nat.ble primitives. -/
def NLin.truncSub (x y : NLin) : Option NLin :=
  match Nat.ble y.c1 x.c1 && Nat.ble y.c0 x.c0 with
  | true => some ⟨x.c1 - y.c1, x.c0 - y.c0⟩
  | false =>
      match Nat.ble x.c1 y.c1 && Nat.ble x.c0 y.c0 with
      | true => some NLin.zero
      | false => none

theorem NLin.truncSub_sound (x y r : NLin) (h : NLin.truncSub x y = some r) :
    ∀ t : Nat, x.eval t - y.eval t = r.eval t := by
  unfold NLin.truncSub at h
  cases h1 : (Nat.ble y.c1 x.c1 && Nat.ble y.c0 x.c0)
  · simp only [h1] at h
    cases h2 : (Nat.ble x.c1 y.c1 && Nat.ble x.c0 y.c0)
    · simp [h2] at h
    · simp only [h2, Option.some.injEq] at h
      subst h
      have hc1 : x.c1 ≤ y.c1 := Nat.le_of_ble_eq_true (by cases a : Nat.ble x.c1 y.c1 <;> simp [a] at h2; rfl)
      have hc0 : x.c0 ≤ y.c0 := Nat.le_of_ble_eq_true (by cases a : Nat.ble x.c1 y.c1 <;> cases b : Nat.ble x.c0 y.c0 <;> simp [a, b] at h2; rfl)
      intro t
      unfold NLin.eval NLin.zero; dsimp only
      have hle : x.c1 * t ≤ y.c1 * t := Nat.mul_le_mul_right t hc1
      omega
  · simp only [h1, Option.some.injEq] at h
    subst h
    have hc1 : y.c1 ≤ x.c1 := Nat.le_of_ble_eq_true (by cases a : Nat.ble y.c1 x.c1 <;> simp [a] at h1; rfl)
    have hc0 : y.c0 ≤ x.c0 := Nat.le_of_ble_eq_true (by cases a : Nat.ble y.c1 x.c1 <;> cases b : Nat.ble y.c0 x.c0 <;> simp [a, b] at h1; rfl)
    intro t
    unfold NLin.eval; dsimp only
    have hm : (x.c1 - y.c1) * t = x.c1 * t - y.c1 * t := Nat.sub_mul x.c1 y.c1 t
    have hle : y.c1 * t ≤ x.c1 * t := Nat.mul_le_mul_right t hc1
    omega

/-- Pure-Nat signed cubic polynomial represented as P(t) - N(t) = sum_i (p_i - n_i) t^i.
    Every arithmetic step uses ONLY C++-accelerated Nat operations! -/
structure NPoly3 where
  p3 : Nat
  n3 : Nat
  p2 : Nat
  n2 : Nat
  p1 : Nat
  n1 : Nat
  p0 : Nat
  n0 : Nat
deriving DecidableEq, Repr

def NPoly3.eval (Q : NPoly3) (t : Nat) : Int :=
  let ti : Int := (t : Int)
  ((Q.p3 : Int) - (Q.n3 : Int)) * (ti * ti * ti) +
  ((Q.p2 : Int) - (Q.n2 : Int)) * (ti * ti) +
  ((Q.p1 : Int) - (Q.n1 : Int)) * ti +
  ((Q.p0 : Int) - (Q.n0 : Int))

def normPair (p n : Nat) : Nat × Nat :=
  match Nat.ble n p with
  | true => (p - n, 0)
  | false => (0, n - p)

def NPoly3.sub (A B : NPoly3) : NPoly3 :=
  let (p3, n3) := normPair (A.p3 + B.n3) (A.n3 + B.p3)
  let (p2, n2) := normPair (A.p2 + B.n2) (A.n2 + B.p2)
  let (p1, n1) := normPair (A.p1 + B.n1) (A.n1 + B.p1)
  let (p0, n0) := normPair (A.p0 + B.n0) (A.n0 + B.p0)
  ⟨p3, n3, p2, n2, p1, n1, p0, n0⟩

private theorem normPair_val (p n : Nat) :
    ((normPair p n).1 : Int) - ((normPair p n).2 : Int) = (p : Int) - (n : Int) := by
  unfold normPair
  cases h : Nat.ble n p
  · have hlt : p < n := Nat.lt_of_not_le (fun hle => by rw [Nat.ble_eq_true_of_le hle] at h; cases h)
    dsimp only; omega
  · have hle : n ≤ p := Nat.le_of_ble_eq_true h
    dsimp only; omega

theorem NPoly3.eval_sub (A B : NPoly3) (t : Nat) :
    (A.sub B).eval t = A.eval t - B.eval t := by
  unfold NPoly3.sub NPoly3.eval
  dsimp only
  rw [normPair_val, normPair_val, normPair_val, normPair_val]
  have h3 : (((A.p3 + B.n3 : Nat) : Int) - ((A.n3 + B.p3 : Nat) : Int)) =
            ((A.p3 : Int) - (A.n3 : Int)) - ((B.p3 : Int) - (B.n3 : Int)) := by omega
  have h2 : (((A.p2 + B.n2 : Nat) : Int) - ((A.n2 + B.p2 : Nat) : Int)) =
            ((A.p2 : Int) - (A.n2 : Int)) - ((B.p2 : Int) - (B.n2 : Int)) := by omega
  have h1 : (((A.p1 + B.n1 : Nat) : Int) - ((A.n1 + B.p1 : Nat) : Int)) =
            ((A.p1 : Int) - (A.n1 : Int)) - ((B.p1 : Int) - (B.n1 : Int)) := by omega
  have h0 : (((A.p0 + B.n0 : Nat) : Int) - ((A.n0 + B.p0 : Nat) : Int)) =
            ((A.p0 : Int) - (A.n0 : Int)) - ((B.p0 : Int) - (B.n0 : Int)) := by omega
  rw [h3, h2, h1, h0]
  simp only [Int.sub_mul]
  omega

/-- Pure-Nat product of three NLin forms (all coefficients nonnegative). -/
def NPoly3.mul3 (f g h : NLin) : NPoly3 :=
  ⟨ f.c1 * g.c1 * h.c1, 0,
    f.c1 * g.c1 * h.c0 + f.c1 * g.c0 * h.c1 + f.c0 * g.c1 * h.c1, 0,
    f.c1 * g.c0 * h.c0 + f.c0 * g.c1 * h.c0 + f.c0 * g.c0 * h.c1, 0,
    f.c0 * g.c0 * h.c0, 0 ⟩

theorem NPoly3.eval_mul3 (f g h : NLin) (t : Nat) :
    (NPoly3.mul3 f g h).eval t = ((f.eval t * g.eval t * h.eval t : Nat) : Int) := by
  unfold NPoly3.mul3 NPoly3.eval NLin.eval
  dsimp only
  simp only [Int.natCast_zero, Int.sub_zero, Int.natCast_add, Int.natCast_mul]
  generalize (t : Int) = x
  simp only [Int.add_mul, Int.mul_add]
  simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  omega

def NPoly3.isNonneg (Q : NPoly3) : Bool :=
  Nat.ble Q.n3 Q.p3 && Nat.ble Q.n2 Q.p2 && Nat.ble Q.n1 Q.p1 && Nat.ble Q.n0 Q.p0

def NPoly3.isPos (Q : NPoly3) : Bool :=
  Nat.ble Q.n3 Q.p3 && Nat.ble Q.n2 Q.p2 && Nat.ble Q.n1 Q.p1 && Nat.ble (Q.n0 + 1) Q.p0

theorem NPoly3.eval_nonneg_of_isNonneg (Q : NPoly3) (h : Q.isNonneg = true) :
    ∀ t : Nat, 0 ≤ Q.eval t := by
  intro t
  unfold NPoly3.isNonneg at h
  have b3 : Q.n3 ≤ Q.p3 := Nat.le_of_ble_eq_true (by cases a : Nat.ble Q.n3 Q.p3 <;> simp [a] at h; rfl)
  have b2 : Q.n2 ≤ Q.p2 := Nat.le_of_ble_eq_true (by cases a : Nat.ble Q.n3 Q.p3 <;> cases b : Nat.ble Q.n2 Q.p2 <;> simp [a, b] at h; rfl)
  have b1 : Q.n1 ≤ Q.p1 := Nat.le_of_ble_eq_true (by cases a : Nat.ble Q.n3 Q.p3 <;> cases b : Nat.ble Q.n2 Q.p2 <;> cases c : Nat.ble Q.n1 Q.p1 <;> simp [a, b, c] at h; rfl)
  have b0 : Q.n0 ≤ Q.p0 := Nat.le_of_ble_eq_true (by cases a : Nat.ble Q.n3 Q.p3 <;> cases b : Nat.ble Q.n2 Q.p2 <;> cases c : Nat.ble Q.n1 Q.p1 <;> cases d : Nat.ble Q.n0 Q.p0 <;> simp [a, b, c, d] at h; rfl)
  unfold NPoly3.eval; dsimp only
  have ht : 0 ≤ (t : Int) := Int.natCast_nonneg t
  have ht2 : 0 ≤ (t : Int) * (t : Int) := Int.mul_nonneg ht ht
  have ht3 : 0 ≤ (t : Int) * (t : Int) * (t : Int) := Int.mul_nonneg ht2 ht
  have p3 := Int.mul_nonneg (show 0 ≤ (Q.p3 : Int) - (Q.n3 : Int) by omega) ht3
  have p2 := Int.mul_nonneg (show 0 ≤ (Q.p2 : Int) - (Q.n2 : Int) by omega) ht2
  have p1 := Int.mul_nonneg (show 0 ≤ (Q.p1 : Int) - (Q.n1 : Int) by omega) ht
  omega

theorem NPoly3.eval_pos_of_isPos (Q : NPoly3) (h : Q.isPos = true) :
    ∀ t : Nat, 0 < Q.eval t := by
  intro t
  unfold NPoly3.isPos at h
  have b3 : Q.n3 ≤ Q.p3 := Nat.le_of_ble_eq_true (by cases a : Nat.ble Q.n3 Q.p3 <;> simp [a] at h; rfl)
  have b2 : Q.n2 ≤ Q.p2 := Nat.le_of_ble_eq_true (by cases a : Nat.ble Q.n3 Q.p3 <;> cases b : Nat.ble Q.n2 Q.p2 <;> simp [a, b] at h; rfl)
  have b1 : Q.n1 ≤ Q.p1 := Nat.le_of_ble_eq_true (by cases a : Nat.ble Q.n3 Q.p3 <;> cases b : Nat.ble Q.n2 Q.p2 <;> cases c : Nat.ble Q.n1 Q.p1 <;> simp [a, b, c] at h; rfl)
  have b0 : Q.n0 + 1 ≤ Q.p0 := Nat.le_of_ble_eq_true (by cases a : Nat.ble Q.n3 Q.p3 <;> cases b : Nat.ble Q.n2 Q.p2 <;> cases c : Nat.ble Q.n1 Q.p1 <;> cases d : Nat.ble (Q.n0 + 1) Q.p0 <;> simp [a, b, c, d] at h; rfl)
  unfold NPoly3.eval; dsimp only
  have ht : 0 ≤ (t : Int) := Int.natCast_nonneg t
  have ht2 : 0 ≤ (t : Int) * (t : Int) := Int.mul_nonneg ht ht
  have ht3 : 0 ≤ (t : Int) * (t : Int) * (t : Int) := Int.mul_nonneg ht2 ht
  have p3 := Int.mul_nonneg (show 0 ≤ (Q.p3 : Int) - (Q.n3 : Int) by omega) ht3
  have p2 := Int.mul_nonneg (show 0 ≤ (Q.p2 : Int) - (Q.n2 : Int) by omega) ht2
  have p1 := Int.mul_nonneg (show 0 ≤ (Q.p1 : Int) - (Q.n1 : Int) by omega) ht
  omega

/-- Pure-Nat symbolic recursive inclusion-exclusion compiler. -/
def mapNTruncSub (a b c : NLin) :
    List (NLin × NLin × NLin) → Option (List (NLin × NLin × NLin))
  | [] => some []
  | (x, y, z) :: rest =>
      match NLin.truncSub x a, NLin.truncSub y b, NLin.truncSub z c,
            mapNTruncSub a b c rest with
      | some x', some y', some z', some rest' => some ((x', y', z') :: rest')
      | _, _, _, _ => none

theorem mapNTruncSub_length (a b c : NLin)
    (rest rest' : List (NLin × NLin × NLin))
    (h : mapNTruncSub a b c rest = some rest') :
    rest'.length = rest.length := by
  induction rest generalizing rest' with
  | nil => simp only [mapNTruncSub, Option.some.injEq] at h; subst h; rfl
  | cons g gs ih =>
      rcases g with ⟨x, y, z⟩
      unfold mapNTruncSub at h
      cases hx : NLin.truncSub x a with
      | none => simp [hx] at h
      | some x' =>
        cases hy : NLin.truncSub y b with
        | none => simp [hx, hy] at h
        | some y' =>
          cases hz : NLin.truncSub z c with
          | none => simp [hx, hy, hz] at h
          | some z' =>
            cases hr : mapNTruncSub a b c gs with
            | none => simp [hx, hy, hz, hr] at h
            | some gs' =>
              simp only [hx, hy, hz, hr, Option.some.injEq] at h
              subst h
              simp only [List.length_cons, ih gs' hr]

def evalNGen (t : Nat) (g : NLin × NLin × NLin) : Nat × Nat × Nat :=
  (g.1.eval t, g.2.1.eval t, g.2.2.eval t)

theorem mapNTruncSub_sound (a b c : NLin)
    (rest rest' : List (NLin × NLin × NLin))
    (hmap : mapNTruncSub a b c rest = some rest') :
    ∀ t : Nat,
      rest'.map (evalNGen t) =
      (rest.map (evalNGen t)).map (fun g => (g.1 - a.eval t, g.2.1 - b.eval t, g.2.2 - c.eval t)) := by
  induction rest generalizing rest' with
  | nil => simp only [mapNTruncSub, Option.some.injEq] at hmap; subst hmap; intro _; rfl
  | cons g gs ih =>
      rcases g with ⟨x, y, z⟩
      unfold mapNTruncSub at hmap
      cases hx : NLin.truncSub x a with
      | none => simp [hx] at hmap
      | some x' =>
        cases hy : NLin.truncSub y b with
        | none => simp [hx, hy] at hmap
        | some y' =>
          cases hz : NLin.truncSub z c with
          | none => simp [hx, hy, hz] at hmap
          | some z' =>
            cases hr : mapNTruncSub a b c gs with
            | none => simp [hx, hy, hz, hr] at hmap
            | some gs' =>
              simp only [hx, hy, hz, hr, Option.some.injEq] at hmap
              subst hmap
              intro t
              simp only [List.map_cons, evalNGen]
              rw [← NLin.truncSub_sound x a x' hx t,
                  ← NLin.truncSub_sound y b y' hy t,
                  ← NLin.truncSub_sound z c z' hz t,
                  ih gs' hr t]

theorem countBoxMinus_zero_left (L1 L2 : Nat) (gens : List (Nat × Nat × Nat)) :
    countBoxMinus 0 L1 L2 gens = 0 := by
  simp [countBoxMinus, countBox, sumRange]

theorem countBoxMinus_zero_mid (L0 L2 : Nat) (gens : List (Nat × Nat × Nat)) :
    countBoxMinus L0 0 L2 gens = 0 := by
  unfold countBoxMinus countBox
  have h : ∀ x, sumRange 0 (fun y => sumRange L2 (fun z => if avoids gens x y z then 1 else 0)) = 0 :=
    fun _ => rfl
  simp only [h]
  rw [sumRange_const, Nat.mul_zero]

theorem countBoxMinus_zero_right (L0 L1 : Nat) (gens : List (Nat × Nat × Nat)) :
    countBoxMinus L0 L1 0 gens = 0 := by
  unfold countBoxMinus countBox
  have h1 : ∀ x y, sumRange 0 (fun z => if avoids gens x y z then 1 else 0) = 0 := fun _ _ => rfl
  simp only [h1]
  have h2 : sumRange L1 (fun _ => 0) = 0 := by rw [sumRange_const, Nat.mul_zero]
  simp only [h2]
  rw [sumRange_const, Nat.mul_zero]

def ieNPolyFuel : Nat → NLin → NLin → NLin → List (NLin × NLin × NLin) → Option NPoly3
  | 0, L0, L1, L2, _ => some (NPoly3.mul3 L0 L1 L2)
  | _ + 1, L0, L1, L2, [] => some (NPoly3.mul3 L0 L1 L2)
  | n + 1, L0, L1, L2, (a, b, c) :: rest =>
      match L0.isZero || L1.isZero || L2.isZero with
      | true => some ⟨0, 0, 0, 0, 0, 0, 0, 0⟩
      | false =>
          match ieNPolyFuel n L0 L1 L2 rest,
                NLin.truncSub L0 a, NLin.truncSub L1 b, NLin.truncSub L2 c with
          | some P1, some L0', some L1', some L2' =>
              match L0'.isZero || L1'.isZero || L2'.isZero with
              | true => some P1
              | false =>
                  match mapNTruncSub a b c rest with
                  | some rest' =>
                      match ieNPolyFuel n L0' L1' L2' rest' with
                      | some P2 => some (P1.sub P2)
                      | none => none
                  | none => none
          | _, _, _, _ => none

def ieNPoly (L0 L1 L2 : NLin) (gens : List (NLin × NLin × NLin)) : Option NPoly3 :=
  ieNPolyFuel gens.length L0 L1 L2 gens

theorem ieNPolyFuel_sound (n : Nat) (gens : List (NLin × NLin × NLin))
    (L0 L1 L2 : NLin) (P : NPoly3)
    (hlen : gens.length ≤ n)
    (hpoly : ieNPolyFuel n L0 L1 L2 gens = some P) :
    ∀ t : Nat,
      P.eval t = (countBoxMinus (L0.eval t) (L1.eval t) (L2.eval t) (gens.map (evalNGen t)) : Int) := by
  induction n generalizing gens L0 L1 L2 P with
  | zero =>
      cases gens with
      | nil =>
          simp only [ieNPolyFuel, Option.some.injEq] at hpoly
          subst hpoly
          intro t
          rw [NPoly3.eval_mul3, List.map_nil, countBox_avoids_nil]
      | cons _ _ => simp at hlen
  | succ k ih =>
      cases gens with
      | nil =>
          simp only [ieNPolyFuel, Option.some.injEq] at hpoly
          subst hpoly
          intro t
          rw [NPoly3.eval_mul3, List.map_nil, countBox_avoids_nil]
      | cons g rest =>
          rcases g with ⟨a, b, c⟩
          simp only [List.length_cons] at hlen
          have hlen1 : rest.length ≤ k := by omega
          unfold ieNPolyFuel at hpoly
          cases hzero : (L0.isZero || L1.isZero || L2.isZero)
          · simp only [hzero] at hpoly
            cases hP1 : ieNPolyFuel k L0 L1 L2 rest with
            | none => simp [hP1] at hpoly
            | some P1 =>
              cases hL0' : NLin.truncSub L0 a with
              | none => simp [hP1, hL0'] at hpoly
              | some L0' =>
                cases hL1' : NLin.truncSub L1 b with
                | none => simp [hP1, hL0', hL1'] at hpoly
                | some L1' =>
                  cases hL2' : NLin.truncSub L2 c with
                  | none => simp [hP1, hL0', hL1', hL2'] at hpoly
                  | some L2' =>
                    simp only [hP1, hL0', hL1', hL2'] at hpoly
                    have ih1 := ih rest L0 L1 L2 P1 hlen1 hP1
                    cases hz' : (L0'.isZero || L1'.isZero || L2'.isZero)
                    · simp only [hz'] at hpoly
                      cases hrest' : mapNTruncSub a b c rest with
                      | none => simp [hrest'] at hpoly
                      | some rest' =>
                        simp only [hrest'] at hpoly
                        cases hP2 : ieNPolyFuel k L0' L1' L2' rest' with
                        | none => simp [hP2] at hpoly
                        | some P2 =>
                          simp only [hP2, Option.some.injEq] at hpoly
                          subst hpoly
                          have hlen2 : rest'.length ≤ k := by
                            rw [mapNTruncSub_length a b c rest rest' hrest']; exact hlen1
                          have ih2 := ih rest' L0' L1' L2' P2 hlen2 hP2
                          intro t
                          rw [NPoly3.eval_sub, ih1 t, ih2 t]
                          have hcons := countBox_avoids_cons (L0.eval t) (L1.eval t) (L2.eval t)
                                          (a.eval t) (b.eval t) (c.eval t) (rest.map (evalNGen t))
                          simp only [List.map_cons, evalNGen]
                          rw [← NLin.truncSub_sound L0 a L0' hL0' t,
                              ← NLin.truncSub_sound L1 b L1' hL1' t,
                              ← NLin.truncSub_sound L2 c L2' hL2' t,
                              mapNTruncSub_sound a b c rest rest' hrest' t]
                          omega
                    · simp only [hz', Option.some.injEq] at hpoly
                      subst hpoly
                      intro t
                      rw [ih1 t]
                      have hcons := countBox_avoids_cons (L0.eval t) (L1.eval t) (L2.eval t)
                                      (a.eval t) (b.eval t) (c.eval t) (rest.map (evalNGen t))
                      have hor : L0' = NLin.zero ∨ L1' = NLin.zero ∨ L2' = NLin.zero := by
                        cases h0 : L0'.isZero
                        · cases h1 : L1'.isZero
                          · cases h2 : L2'.isZero
                            · simp [h0, h1, h2] at hz'
                            · exact Or.inr (Or.inr (NLin.eq_zero_of_isZero L2' h2))
                          · exact Or.inr (Or.inl (NLin.eq_zero_of_isZero L1' h1))
                        · exact Or.inl (NLin.eq_zero_of_isZero L0' h0)
                      have hzeroSub : countBoxMinus (L0.eval t - a.eval t) (L1.eval t - b.eval t) (L2.eval t - c.eval t)
                                        ((rest.map (evalNGen t)).map fun g =>
                                          (g.1 - a.eval t, g.2.1 - b.eval t, g.2.2 - c.eval t)) = 0 := by
                        rw [NLin.truncSub_sound L0 a L0' hL0' t,
                            NLin.truncSub_sound L1 b L1' hL1' t,
                            NLin.truncSub_sound L2 c L2' hL2' t]
                        rcases hor with rfl | rfl | rfl
                        · simp [NLin.zero, NLin.eval, countBoxMinus_zero_left]
                        · simp [NLin.zero, NLin.eval, countBoxMinus_zero_mid]
                        · simp [NLin.zero, NLin.eval, countBoxMinus_zero_right]
                      simp only [List.map_cons, evalNGen]
                      omega
          · simp only [hzero, Option.some.injEq] at hpoly
            subst hpoly
            intro t
            have h0eval : (NPoly3.mk 0 0 0 0 0 0 0 0).eval t = 0 := by unfold NPoly3.eval; simp
            rw [h0eval]
            have hor : L0 = NLin.zero ∨ L1 = NLin.zero ∨ L2 = NLin.zero := by
              cases h0 : L0.isZero
              · cases h1 : L1.isZero
                · cases h2 : L2.isZero
                  · simp [h0, h1, h2] at hzero
                  · exact Or.inr (Or.inr (NLin.eq_zero_of_isZero L2 h2))
                · exact Or.inr (Or.inl (NLin.eq_zero_of_isZero L1 h1))
              · exact Or.inl (NLin.eq_zero_of_isZero L0 h0)
            rcases hor with rfl | rfl | rfl
            · simp [NLin.zero, NLin.eval, countBoxMinus_zero_left]
            · simp [NLin.zero, NLin.eval, countBoxMinus_zero_mid]
            · simp [NLin.zero, NLin.eval, countBoxMinus_zero_right]

/-- Full semantic soundness of pure-Nat symbolic inclusion-exclusion compiler `ieNPoly`. -/
theorem ieNPoly_sound (gens : List (NLin × NLin × NLin))
    (L0 L1 L2 : NLin) (P : NPoly3)
    (hpoly : ieNPoly L0 L1 L2 gens = some P) :
    ∀ t : Nat,
      P.eval t = (countBoxMinus (L0.eval t) (L1.eval t) (L2.eval t) (gens.map (evalNGen t)) : Int) :=
  ieNPolyFuel_sound gens.length gens L0 L1 L2 P (Nat.le_refl _) hpoly


/-! ### Section 4: K_4 Combinatorics, 15-Partition Tutte Dimension, and All-s / All-p Disproofs -/

/-- Exact cubic polynomial c3*s^3 + c2*s^2 + c1*s + c0 over Z (for clean closed-form statements). -/
structure Poly3 where
  c3 : Int
  c2 : Int
  c1 : Int
  c0 : Int
deriving DecidableEq, Repr

def Poly3.eval (P : Poly3) (s : Nat) : Int :=
  let si : Int := (s : Int)
  P.c3 * (si * si * si) + P.c2 * (si * si) + P.c1 * si + P.c0

def Poly3.toList (P : Poly3) : List Int := [P.c0, P.c1, P.c2, P.c3]

theorem Poly3.eval_eq_polyEval (P : Poly3) (s : Nat) :
    P.eval s = polyEval P.toList (s : Int) := by
  unfold Poly3.eval Poly3.toList polyEval
  simp only [List.foldr_cons, List.foldr_nil, Int.mul_zero, Int.add_zero]
  simp only [Int.mul_add, Int.mul_left_comm, Int.mul_comm]
  omega

/-- Convert shifted Poly3(t + m) into NPoly3 (when all shifted coefficients are nonnegative). -/
def Poly3.shiftToNPoly (P : Poly3) (m : Nat) : NPoly3 :=
  let mi : Int := (m : Int)
  let q3 := P.c3
  let q2 := 3 * P.c3 * mi + P.c2
  let q1 := 3 * P.c3 * (mi * mi) + 2 * P.c2 * mi + P.c1
  let q0 := P.c3 * (mi * mi * mi) + P.c2 * (mi * mi) + P.c1 * mi + P.c0
  let split (z : Int) : Nat × Nat :=
    match z with
    | Int.ofNat n => (n, 0)
    | Int.negSucc n => (0, n + 1)
  let (p3, n3) := split q3
  let (p2, n2) := split q2
  let (p1, n1) := split q1
  let (p0, n0) := split q0
  ⟨p3, n3, p2, n2, p1, n1, p0, n0⟩

private theorem splitInt_val (z : Int) :
    let sp := match z with | Int.ofNat n => (n, 0) | Int.negSucc n => (0, n + 1)
    (sp.1 : Int) - (sp.2 : Int) = z := by
  cases z with
  | ofNat n => simp
  | negSucc n => simp; omega

theorem Poly3.eval_shiftToNPoly (P : Poly3) (m t : Nat) :
    (P.shiftToNPoly m).eval t = P.eval (t + m) := by
  unfold Poly3.shiftToNPoly NPoly3.eval Poly3.eval
  dsimp only
  rw [splitInt_val, splitInt_val, splitInt_val, splitInt_val]
  have hcast : ((t + m : Nat) : Int) = (t : Int) + (m : Int) := Int.natCast_add t m
  rw [hcast]
  generalize (t : Int) = x
  generalize (m : Int) = y
  have h2 : ∀ z : Int, 2 * z = z + z := fun z => by omega
  have h3 : ∀ z : Int, 3 * z = z + z + z := fun z => by omega
  simp only [h2, h3, Int.add_mul, Int.mul_add]
  simp only [Int.mul_left_comm, Int.mul_comm]
  omega

/-- The 6 edges of K_4 indexed 0..5. -/
def k4Edges : List (Nat × Nat) :=
  [(0,1), (0,2), (0,3), (1,2), (1,3), (2,3)]

/-- All 7 circuits of K_4 (four 3-cycles and three 4-cycles) as edge-index lists. -/
def k4Circuits : List (List Nat) :=
  [ [0, 1, 3], [0, 2, 4], [1, 2, 5], [3, 4, 5],
    [0, 3, 5, 2], [0, 4, 5, 1], [1, 3, 4, 2] ]

/-- All 16 spanning trees of K_4 (4 stars and 12 paths) as sorted 3-edge lists. -/
def k4Trees : List (List Nat) :=
  [ [0, 1, 2], [0, 3, 4], [1, 3, 5], [2, 4, 5],
    [0, 1, 4], [0, 1, 5], [0, 2, 3], [0, 2, 5],
    [0, 3, 5], [0, 4, 5], [1, 2, 3], [1, 2, 4],
    [1, 3, 4], [1, 4, 5], [2, 3, 4], [2, 3, 5] ]

/-- All 6 permutations of {0, 1, 2}. -/
def perms3 : List (List Nat) :=
  [ [0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0] ]

/-- The 15 set partitions of {0, 1, 2, 3}, each represented as (numBlocks, blockIdOfVertex0..3). -/
def partitions4 : List (Nat × List Nat) :=
  [ (1, [0,0,0,0]),
    (2, [0,0,0,1]), (2, [0,0,1,0]), (2, [0,1,0,0]), (2, [0,1,1,1]),
    (2, [0,0,1,1]), (2, [0,1,0,1]), (2, [0,1,1,0]),
    (3, [0,0,1,2]), (3, [0,1,0,2]), (3, [0,1,2,0]),
    (3, [0,1,1,2]), (3, [0,1,2,1]), (3, [0,1,2,2]),
    (4, [0,1,2,3]) ]

def factInt : Nat → Int
  | 0 => 1
  | n + 1 => ((n + 1 : Nat) : Int) * factInt n

/-- Exact 15-partition chromatic/Tutte formula for dim_F R_F(K_4(a_0,...,a_5)). -/
def dimR_K4_partitions (a : List Int) : Int :=
  partitions4.foldl (fun acc (m, blk) =>
    let sign : Int := if m % 2 == 0 then 1 else -1
    let prod : Int := (List.zip k4Edges a).foldl (fun p ((u, v), ae) =>
      let same := blk.getD u 0 == blk.getD v 0
      p * (if same then ae - 1 else ae)) 1
    acc + sign * factInt (m - 1) * prod) 0

/-- Balanced path-length increment delta_e in {0, 1} so edge length is s + delta_e. -/
def balDeltas (r : Nat) : List Nat :=
  match r with
  | 0 => [0, 0, 0, 0, 0, 0]
  | 1 => [1, 0, 0, 0, 0, 0]
  | 2 => [1, 0, 0, 0, 0, 1]
  | 3 => [1, 1, 1, 0, 0, 0]
  | 4 => [1, 1, 1, 1, 0, 0]
  | _ => [1, 1, 1, 1, 1, 0]

/-- Symbolic polynomial version of the 15-partition Tutte formula on lengths (s + delta_e). -/
def dimR_K4_poly (deltas : List Nat) : List Int :=
  partitions4.foldl (fun acc (m, blk) =>
    let sign : Int := if m % 2 == 0 then 1 else -1
    let prod : List Int := (List.zip k4Edges deltas).foldl (fun p ((u, v), d) =>
      let same := blk.getD u 0 == blk.getD v 0
      let fac : List Int := if same then [(d : Int) - 1, 1] else [(d : Int), 1]
      polyMul p fac) [1]
    polyAdd acc (polyScale (sign * factInt (m - 1)) prod)) []

private theorem foldl_prod_eval (blk : List Nat) (es : List (Nat × Nat)) (ds : List Nat)
    (initP : List Int) (s : Nat) :
    polyEval ((List.zip es ds).foldl (fun p ((u, v), d) =>
      let same := blk.getD u 0 == blk.getD v 0
      polyMul p (if same then [(d : Int) - 1, 1] else [(d : Int), 1])) initP) (s : Int) =
    (List.zip es (ds.map (fun d => ((s + d : Nat) : Int)))).foldl (fun p ((u, v), ae) =>
      let same := blk.getD u 0 == blk.getD v 0
      p * (if same then ae - 1 else ae)) (polyEval initP (s : Int)) := by
  induction es generalizing ds initP with
  | nil => simp
  | cons e es ih =>
      cases ds with
      | nil => simp
      | cons d rest =>
          simp only [List.map_cons, List.zip_cons_cons, List.foldl_cons]
          rw [ih rest]
          congr 1
          rw [polyEval_mul]
          congr 1
          cases (blk.getD e.1 0 == blk.getD e.2 0)
          · simp only [Bool.false_eq_true, ↓reduceIte, polyEval, List.foldr_cons, List.foldr_nil,
              Int.mul_zero, Int.add_zero, Int.mul_one]
            omega
          · simp only [↓reduceIte, polyEval, List.foldr_cons, List.foldr_nil,
              Int.mul_zero, Int.add_zero, Int.mul_one]
            omega

private theorem foldl_part_eval (parts : List (Nat × List Nat)) (ds : List Nat)
    (initP : List Int) (s : Nat) :
    polyEval (parts.foldl (fun acc (m, blk) =>
      let sign : Int := if m % 2 == 0 then 1 else -1
      let prod : List Int := (List.zip k4Edges ds).foldl (fun p ((u, v), d) =>
        let same := blk.getD u 0 == blk.getD v 0
        polyMul p (if same then [(d : Int) - 1, 1] else [(d : Int), 1])) [1]
      polyAdd acc (polyScale (sign * factInt (m - 1)) prod)) initP) (s : Int) =
    parts.foldl (fun acc (m, blk) =>
      let sign : Int := if m % 2 == 0 then 1 else -1
      let prod : Int := (List.zip k4Edges (ds.map (fun d => ((s + d : Nat) : Int)))).foldl (fun p ((u, v), ae) =>
        let same := blk.getD u 0 == blk.getD v 0
        p * (if same then ae - 1 else ae)) 1
      acc + sign * factInt (m - 1) * prod) (polyEval initP (s : Int)) := by
  induction parts generalizing initP with
  | nil => simp
  | cons mb rest ih =>
      rcases mb with ⟨m, blk⟩
      simp only [List.foldl_cons]
      rw [ih]
      congr 1
      rw [polyEval_add, polyEval_scale, foldl_prod_eval]
      have h1 : polyEval [1] (s : Int) = 1 := by simp [polyEval]
      rw [h1]

theorem dimR_K4_poly_eval (ds : List Nat) (s : Nat) :
    polyEval (dimR_K4_poly ds) (s : Int) = dimR_K4_partitions (ds.map (fun d => ((s + d : Nat) : Int))) := by
  unfold dimR_K4_poly dimR_K4_partitions
  rw [foldl_part_eval]
  rfl

def dimR_bal_poly (r : Nat) : Poly3 :=
  match r with
  | 0 => ⟨16, -15, 6, -1⟩
  | 1 => ⟨16, -7, 1, 0⟩
  | 2 => ⟨16, 1, 0, 0⟩
  | 3 => ⟨16, 9, 0, -1⟩
  | 4 => ⟨16, 17, 5, 0⟩
  | _ => ⟨16, 25, 13, 2⟩

def polyTrim : List Int → List Int
  | [] => []
  | c :: cs =>
      match polyTrim cs with
      | [] => if c == 0 then [] else [c]
      | rest => c :: rest

theorem polyEval_trim (p : List Int) (x : Int) :
    polyEval (polyTrim p) x = polyEval p x := by
  induction p with
  | nil => rfl
  | cons c cs ih =>
      unfold polyTrim
      cases ht : polyTrim cs with
      | nil =>
          rw [ht] at ih
          by_cases hc : c == 0
          · have hc0 : c = 0 := of_decide_eq_true hc
            simp only [hc, ↓reduceIte, polyEval, List.foldr_nil, List.foldr_cons]
            unfold polyEval at ih; simp only [List.foldr_nil] at ih
            rw [← ih, hc0]; omega
          · simp only [hc, Bool.false_eq_true, ↓reduceIte, polyEval, List.foldr_cons, List.foldr_nil]
            unfold polyEval at ih; simp only [List.foldr_nil] at ih
            rw [← ih]
      | cons d ds =>
          rw [ht] at ih
          simp only [polyEval, List.foldr_cons]
          unfold polyEval at ih; simp only [List.foldr_cons] at ih
          rw [ih]

private theorem dimR_poly_trim_eq (r : Nat) (hr : r < 6) :
    polyTrim (dimR_K4_poly (balDeltas r)) = polyTrim (dimR_bal_poly r).toList := by
  match r with
  | 0 | 1 | 2 | 3 | 4 | 5 => decide
  | r + 6 => omega

/-- Unified theorem: exact 15-partition Tutte dimension equals the closed-form cubic
    for ALL 6 residue classes r in {0,1,2,3,4,5} and ALL s : Nat. -/
theorem dimR_K4_partitions_eq_bal_poly (r s : Nat) (hr : r < 6) :
    dimR_K4_partitions ((balDeltas r).map (fun d => ((s + d : Nat) : Int))) = (dimR_bal_poly r).eval s := by
  rw [← dimR_K4_poly_eval, Poly3.eval_eq_polyEval, ← polyEval_trim, ← polyEval_trim (dimR_bal_poly r).toList]
  rw [dimR_poly_trim_eq r hr]

/-- Given a K_4 spanning tree T, return its 3 chord edges (sorted). -/
def k4Chords (T : List Nat) : List Nat :=
  [0, 1, 2, 3, 4, 5].filter (fun e => !T.contains e)

def applyPerm3 (ch : List Nat) (p : List Nat) : List Nat :=
  p.map (fun i => ch.getD i 0)

def fundCircuit (T : List Nat) (c : Nat) : List Nat :=
  (k4Circuits.find? (fun cyc => cyc.contains c && cyc.all (fun e => e == c || T.contains e))).getD []

def leadIdxFast (v0 v1 v2 : Nat) (c0 c1 : List Nat) (e : Nat) : Nat :=
  if e == v0 then 0
  else if e == v1 then 1
  else if e == v2 then 2
  else if c0.contains e then 0
  else if c1.contains e then 1
  else 2

def delRank (delOrder : List Nat) (e : Nat) : Nat :=
  if e == delOrder.getD 0 0 then 0
  else if e == delOrder.getD 1 0 then 1
  else 2

/-- Pure-Nat shifted edge length (s + delta_e) = t + (sMin + delta_e) for s = t + sMin. -/
def shiftedBalNLin (r sMin : Nat) : List NLin :=
  (balDeltas r).map (fun d => ⟨1, sMin + d⟩)

/-- Symbolic shifted 3D box bounds (L0, L1, L2) in pure Nat (valid for s = t + sMin, sMin >= 1). -/
def k4NBoxBounds (r sMin : Nat) (T varOrder : List Nat) : NLin × NLin × NLin :=
  let a := shiftedBalNLin r sMin
  let sumCyc (ch : Nat) : NLin :=
    let fc := fundCircuit T ch
    let tot := fc.foldl (fun acc e => acc.add (a.getD e NLin.zero)) NLin.zero
    ⟨tot.c1, tot.c0 - 1⟩
  (sumCyc (varOrder.getD 0 0), sumCyc (varOrder.getD 1 0), sumCyc (varOrder.getD 2 0))

/-- Symbolic shifted 3D non-fundamental broken-circuit generators in pure Nat (sMin >= 1). -/
def k4NNonFundGens (r sMin : Nat) (T delOrder varOrder : List Nat) : List (NLin × NLin × NLin) :=
  let a := shiftedBalNLin r sMin
  let v0 := varOrder.getD 0 0
  let v1 := varOrder.getD 1 0
  let v2 := varOrder.getD 2 0
  let c0 := fundCircuit T v0
  let c1 := fundCircuit T v1
  k4Circuits.filterMap (fun cyc =>
    let chordsIn := cyc.filter (fun e => !T.contains e)
    if chordsIn.length ≤ 1 then none
    else
      let minCh := chordsIn.foldl (fun best e =>
        if delRank delOrder e < delRank delOrder best then e else best) (chordsIn.getD 0 0)
      let exps := cyc.foldl (fun (e0, e1, e2) e =>
        let ae := a.getD e NLin.zero
        let cnt : NLin := if e == minCh then ⟨ae.c1, ae.c0 - 1⟩ else ae
        match leadIdxFast v0 v1 v2 c0 c1 e with
        | 0 => (e0.add cnt, e1, e2)
        | 1 => (e0, e1.add cnt, e2)
        | _ => (e0, e1, e2.add cnt)) (NLin.zero, NLin.zero, NLin.zero)
      some exps)

/-- Direct literal cardinality of L(K_4(balDeltas r, s)) evaluated directly at s : Nat (s >= 1). -/
def k4CardLDirect (r s : Nat) (T delP varP : List Nat) : Nat :=
  let ds := balDeltas r
  let ch := k4Chords T
  let delOrder := applyPerm3 ch delP
  let varOrder := applyPerm3 ch varP
  let v0 := varOrder.getD 0 0
  let v1 := varOrder.getD 1 0
  let v2 := varOrder.getD 2 0
  let c0 := fundCircuit T v0
  let c1 := fundCircuit T v1
  let sumCyc (chE : Nat) : Nat :=
    ((fundCircuit T chE).foldl (fun acc e => acc + (s + ds.getD e 0)) 0) - 1
  let gens : List (Nat × Nat × Nat) :=
    k4Circuits.filterMap (fun cyc =>
      let chordsIn := cyc.filter (fun e => !T.contains e)
      if chordsIn.length ≤ 1 then none
      else
        let minCh := chordsIn.foldl (fun best e =>
          if delRank delOrder e < delRank delOrder best then e else best) (chordsIn.getD 0 0)
        let exps := cyc.foldl (fun (e0, e1, e2) e =>
          let ae := s + ds.getD e 0
          let cnt := if e == minCh then ae - 1 else ae
          match leadIdxFast v0 v1 v2 c0 c1 e with
          | 0 => (e0 + cnt, e1, e2)
          | 1 => (e0, e1 + cnt, e2)
          | _ => (e0, e1, e2 + cnt)) (0, 0, 0)
        some exps)
  countBoxMinus (sumCyc v0) (sumCyc v1) (sumCyc v2) gens

private theorem foldl_sumCyc_eval (r sMin t : Nat) (fc : List Nat)
    (hfc : ∀ e ∈ fc, e < 6) (acc : NLin) :
    (fc.foldl (fun a e => a.add ((shiftedBalNLin r sMin).getD e NLin.zero)) acc).eval t =
    fc.foldl (fun a e => a + ((t + sMin) + (balDeltas r).getD e 0)) (acc.eval t) := by
  induction fc generalizing acc with
  | nil => rfl
  | cons e es ih =>
      simp only [List.foldl_cons]
      have he : e < 6 := hfc e (List.Mem.head es)
      rw [ih (fun x hx => hfc x (List.Mem.tail e hx))]
      congr 1
      have hget : ((shiftedBalNLin r sMin).getD e NLin.zero).eval t = (t + sMin) + (balDeltas r).getD e 0 := by
        unfold shiftedBalNLin NLin.eval
        have hlen : (balDeltas r).length = 6 := by
          unfold balDeltas; split <;> rfl
        have hmap : (((balDeltas r).map (fun d => NLin.mk 1 (sMin + d))).getD e NLin.zero) =
                    ⟨1, sMin + (balDeltas r).getD e 0⟩ := by
          have : ∀ (l : List Nat) (i : Nat), i < l.length →
              (l.map (fun d => NLin.mk 1 (sMin + d))).getD i NLin.zero = ⟨1, sMin + l.getD i 0⟩ := by
            intro l
            induction l with
            | nil => intro i hi; simp at hi
            | cons x xs ihl =>
                intro i hi
                cases i with
                | zero => rfl
                | succ j =>
                    simp only [List.length_cons] at hi
                    simp only [List.map_cons, List.getD_cons_succ]
                    exact ihl j (by omega)
          exact this (balDeltas r) e (by omega)
        rw [hmap]; dsimp only; omega
      unfold NLin.add NLin.eval at *
      dsimp only
      rw [Nat.add_mul]
      omega

private theorem foldl_sumCyc_pos (r sMin : Nat) (hs : 1 ≤ sMin) (fc : List Nat)
    (hne : fc ≠ []) (hfc : ∀ e ∈ fc, e < 6) (acc : NLin) :
    1 ≤ (fc.foldl (fun a e => a.add ((shiftedBalNLin r sMin).getD e NLin.zero)) acc).c0 := by
  cases fc with
  | nil => contradiction
  | cons e es =>
      simp only [List.foldl_cons]
      have he : e < 6 := hfc e (List.Mem.head es)
      have hge1 : 1 ≤ (acc.add ((shiftedBalNLin r sMin).getD e NLin.zero)).c0 := by
        unfold shiftedBalNLin NLin.add
        have hlen : (balDeltas r).length = 6 := by unfold balDeltas; split <;> rfl
        have hmap : ∀ (l : List Nat) (i : Nat), i < l.length →
            ((l.map (fun d => NLin.mk 1 (sMin + d))).getD i NLin.zero).c0 = sMin + l.getD i 0 := by
          intro l
          induction l with
          | nil => intro i hi; simp at hi
          | cons x xs ihl =>
              intro i hi
              cases i with
              | zero => rfl
              | succ j =>
                  simp only [List.length_cons] at hi
                  simp only [List.map_cons, List.getD_cons_succ]
                  exact ihl j (by omega)
        have h1 := hmap (balDeltas r) e (by omega)
        dsimp only; omega
      have hmono : ∀ (l : List Nat) (a : NLin), a.c0 ≤ (l.foldl (fun u x => u.add ((shiftedBalNLin r sMin).getD x NLin.zero)) a).c0 := by
        intro l
        induction l with
        | nil => intro a; exact Nat.le_refl _
        | cons x xs ihl =>
            intro a
            simp only [List.foldl_cons]
            have hstep : a.c0 ≤ (a.add ((shiftedBalNLin r sMin).getD x NLin.zero)).c0 := by
              unfold NLin.add; dsimp only; omega
            exact Nat.le_trans hstep (ihl _)
      exact Nat.le_trans hge1 (hmono es _)

private theorem foldl_exps_eval (r sMin t : Nat) (hs : 1 ≤ sMin) (v0 v1 v2 : Nat)
    (c0 c1 cyc : List Nat) (minCh : Nat) (hcyc : ∀ e ∈ cyc, e < 6)
    (acc : NLin × NLin × NLin) :
    evalNGen t (cyc.foldl (fun (e0, e1, e2) e =>
      let ae := (shiftedBalNLin r sMin).getD e NLin.zero
      let cnt : NLin := if e == minCh then ⟨ae.c1, ae.c0 - 1⟩ else ae
      match leadIdxFast v0 v1 v2 c0 c1 e with
      | 0 => (e0.add cnt, e1, e2)
      | 1 => (e0, e1.add cnt, e2)
      | _ => (e0, e1, e2.add cnt)) acc) =
    cyc.foldl (fun (e0, e1, e2) e =>
      let ae := (t + sMin) + (balDeltas r).getD e 0
      let cnt := if e == minCh then ae - 1 else ae
      match leadIdxFast v0 v1 v2 c0 c1 e with
      | 0 => (e0 + cnt, e1, e2)
      | 1 => (e0, e1 + cnt, e2)
      | _ => (e0, e1, e2 + cnt)) (evalNGen t acc) := by
  induction cyc generalizing acc with
  | nil => rfl
  | cons e es ih =>
      simp only [List.foldl_cons]
      have he : e < 6 := hcyc e (List.Mem.head es)
      rw [ih (fun x hx => hcyc x (List.Mem.tail e hx))]
      congr 1
      have hget : (shiftedBalNLin r sMin).getD e NLin.zero = ⟨1, sMin + (balDeltas r).getD e 0⟩ := by
        unfold shiftedBalNLin
        have hlen : (balDeltas r).length = 6 := by unfold balDeltas; split <;> rfl
        have hmap : ∀ (l : List Nat) (i : Nat), i < l.length →
            (l.map (fun d => NLin.mk 1 (sMin + d))).getD i NLin.zero = ⟨1, sMin + l.getD i 0⟩ := by
          intro l
          induction l with
          | nil => intro i hi; simp at hi
          | cons x xs ihl =>
              intro i hi
              cases i with
              | zero => rfl
              | succ j =>
                  simp only [List.length_cons] at hi
                  simp only [List.map_cons, List.getD_cons_succ]
                  exact ihl j (by omega)
        exact hmap (balDeltas r) e (by omega)
      have hcnt : (if e == minCh then NLin.mk ((shiftedBalNLin r sMin).getD e NLin.zero).c1
                    (((shiftedBalNLin r sMin).getD e NLin.zero).c0 - 1)
                  else (shiftedBalNLin r sMin).getD e NLin.zero).eval t =
                  if e == minCh then ((t + sMin) + (balDeltas r).getD e 0) - 1
                  else (t + sMin) + (balDeltas r).getD e 0 := by
        rw [hget]
        cases (e == minCh)
        · simp only [Bool.false_eq_true, ↓reduceIte, NLin.eval]; omega
        · simp only [↓reduceIte, NLin.eval]; omega
      rcases acc with ⟨a0, a1, a2⟩
      cases (leadIdxFast v0 v1 v2 c0 c1 e) with
      | zero =>
          simp only [evalNGen, NLin.add, NLin.eval] at *
          rw [Nat.add_mul]
          refine Prod.ext ?_ rfl
          dsimp only; omega
      | succ k =>
          cases k with
          | zero =>
              simp only [evalNGen, NLin.add, NLin.eval] at *
              rw [Nat.add_mul]
              refine Prod.ext rfl (Prod.ext ?_ rfl)
              dsimp only; omega
          | succ _ =>
              simp only [evalNGen, NLin.add, NLin.eval] at *
              rw [Nat.add_mul]
              refine Prod.ext rfl (Prod.ext rfl ?_)
              dsimp only; omega

private theorem k4_shifted_eval_eq_direct (r sMin t : Nat) (hs : 1 ≤ sMin)
    (T : List Nat) (hT : T ∈ k4Trees)
    (delP : List Nat) (_hdel : delP ∈ perms3)
    (varP : List Nat) (hvar : varP ∈ perms3) :
    let ch := k4Chords T
    let delOrder := applyPerm3 ch delP
    let varOrder := applyPerm3 ch varP
    let (L0, L1, L2) := k4NBoxBounds r sMin T varOrder
    let gens := k4NNonFundGens r sMin T delOrder varOrder
    countBoxMinus (L0.eval t) (L1.eval t) (L2.eval t) (gens.map (evalNGen t)) =
    k4CardLDirect r (t + sMin) T delP varP := by
  have hfcOk : ∀ T' ∈ k4Trees, ∀ vp ∈ perms3,
      let ch := k4Chords T'
      let vo := applyPerm3 ch vp
      let fc0 := fundCircuit T' (vo.getD 0 0)
      let fc1 := fundCircuit T' (vo.getD 1 0)
      let fc2 := fundCircuit T' (vo.getD 2 0)
      (fc0 ≠ [] ∧ ∀ e ∈ fc0, e < 6) ∧
      (fc1 ≠ [] ∧ ∀ e ∈ fc1, e < 6) ∧
      (fc2 ≠ [] ∧ ∀ e ∈ fc2, e < 6) := by
    decide
  have hcyc6 : ∀ cyc ∈ k4Circuits, ∀ e ∈ cyc, e < 6 := by decide
  have hok := hfcOk T hT varP hvar
  dsimp only at hok
  let ch := k4Chords T
  let delOrder := applyPerm3 ch delP
  let varOrder := applyPerm3 ch varP
  have hf0 : fundCircuit T (varOrder.getD 0 0) ≠ [] ∧ ∀ e ∈ fundCircuit T (varOrder.getD 0 0), e < 6 := hok.1
  have hf1 : fundCircuit T (varOrder.getD 1 0) ≠ [] ∧ ∀ e ∈ fundCircuit T (varOrder.getD 1 0), e < 6 := hok.2.1
  have hf2 : fundCircuit T (varOrder.getD 2 0) ≠ [] ∧ ∀ e ∈ fundCircuit T (varOrder.getD 2 0), e < 6 := hok.2.2
  have hbound : ∀ (fc : List Nat), fc ≠ [] → (∀ e ∈ fc, e < 6) →
      (let tot := fc.foldl (fun acc e => acc.add ((shiftedBalNLin r sMin).getD e NLin.zero)) NLin.zero
       (NLin.mk tot.c1 (tot.c0 - 1)).eval t) =
      (fc.foldl (fun acc e => acc + ((t + sMin) + (balDeltas r).getD e 0)) 0) - 1 := by
    intro fc hne hall
    dsimp only
    have hpos := foldl_sumCyc_pos r sMin hs fc hne hall NLin.zero
    have hev := foldl_sumCyc_eval r sMin t fc hall NLin.zero
    have hz : NLin.zero.eval t = 0 := by simp [NLin.zero, NLin.eval]
    rw [hz] at hev
    rw [← hev]
    unfold NLin.eval
    dsimp only
    omega
  unfold k4NBoxBounds k4NNonFundGens k4CardLDirect
  dsimp only
  rw [hbound _ hf0.1 hf0.2, hbound _ hf1.1 hf1.2, hbound _ hf2.1 hf2.2]
  congr 1
  -- Show gens.map (evalNGen t) equals direct filterMap over k4Circuits
  have hfm : ∀ (l : List (List Nat)), (∀ cyc ∈ l, ∀ e ∈ cyc, e < 6) →
      (l.filterMap (fun cyc =>
        let chordsIn := cyc.filter (fun e => !T.contains e)
        if chordsIn.length ≤ 1 then none
        else
          let minCh := chordsIn.foldl (fun best e =>
            if delRank delOrder e < delRank delOrder best then e else best) (chordsIn.getD 0 0)
          let exps := cyc.foldl (fun (e0, e1, e2) e =>
            let ae := (shiftedBalNLin r sMin).getD e NLin.zero
            let cnt : NLin := if e == minCh then ⟨ae.c1, ae.c0 - 1⟩ else ae
            match leadIdxFast (varOrder.getD 0 0) (varOrder.getD 1 0) (varOrder.getD 2 0)
                    (fundCircuit T (varOrder.getD 0 0)) (fundCircuit T (varOrder.getD 1 0)) e with
            | 0 => (e0.add cnt, e1, e2)
            | 1 => (e0, e1.add cnt, e2)
            | _ => (e0, e1, e2.add cnt)) (NLin.zero, NLin.zero, NLin.zero)
          some exps)).map (evalNGen t) =
      l.filterMap (fun cyc =>
        let chordsIn := cyc.filter (fun e => !T.contains e)
        if chordsIn.length ≤ 1 then none
        else
          let minCh := chordsIn.foldl (fun best e =>
            if delRank delOrder e < delRank delOrder best then e else best) (chordsIn.getD 0 0)
          let exps := cyc.foldl (fun (e0, e1, e2) e =>
            let ae := (t + sMin) + (balDeltas r).getD e 0
            let cnt := if e == minCh then ae - 1 else ae
            match leadIdxFast (varOrder.getD 0 0) (varOrder.getD 1 0) (varOrder.getD 2 0)
                    (fundCircuit T (varOrder.getD 0 0)) (fundCircuit T (varOrder.getD 1 0)) e with
            | 0 => (e0 + cnt, e1, e2)
            | 1 => (e0, e1 + cnt, e2)
            | _ => (e0, e1, e2 + cnt)) (0, 0, 0)
          some exps) := by
    intro l hl
    induction l with
    | nil => rfl
    | cons cyc rest ih =>
        simp only [List.filterMap_cons]
        have hc := hl cyc (List.Mem.head rest)
        have hr := ih (fun x hx => hl x (List.Mem.tail cyc hx))
        by_cases hlen : (cyc.filter (fun e => !T.contains e)).length ≤ 1
        · simp only [hlen, ↓reduceIte, hr]
        · simp only [hlen, ↓reduceIte, List.map_cons, hr]
          congr 1
          let chordsIn := cyc.filter (fun e => !T.contains e)
          let minCh := chordsIn.foldl (fun best e =>
            if delRank delOrder e < delRank delOrder best then e else best) (chordsIn.getD 0 0)
          have hev := foldl_exps_eval r sMin t hs
            (varOrder.getD 0 0) (varOrder.getD 1 0) (varOrder.getD 2 0)
            (fundCircuit T (varOrder.getD 0 0)) (fundCircuit T (varOrder.getD 1 0))
            cyc minCh hc (NLin.zero, NLin.zero, NLin.zero)
          simpa [evalNGen, NLin.zero, NLin.eval, chordsIn, minCh] using hev
  exact hfm k4Circuits hcyc6

/-- Precomputed pure-Nat shifted dim_R polynomials (zero Int arithmetic in kernel loops). -/
def dimR_bal_shiftedN (r sMin : Nat) : NPoly3 :=
  match sMin, r with
  | 2, 0 => ⟨16, 0, 81, 0, 138, 0, 79, 0⟩
  | 2, 1 => ⟨16, 0, 89, 0, 165, 0, 102, 0⟩
  | 2, 2 => ⟨16, 0, 97, 0, 196, 0, 132, 0⟩
  | 2, 3 => ⟨16, 0, 105, 0, 228, 0, 163, 0⟩
  | 2, 4 => ⟨16, 0, 113, 0, 265, 0, 206, 0⟩
  | 2, 5 => ⟨16, 0, 121, 0, 305, 0, 256, 0⟩
  | 3, 0 => ⟨16, 0, 129, 0, 348, 0, 314, 0⟩
  | 3, 1 => ⟨16, 0, 137, 0, 391, 0, 372, 0⟩
  | 3, 2 => ⟨16, 0, 145, 0, 438, 0, 441, 0⟩
  | 3, 3 => ⟨16, 0, 153, 0, 486, 0, 512, 0⟩
  | 3, 4 => ⟨16, 0, 161, 0, 539, 0, 600, 0⟩
  | 3, 5 => ⟨16, 0, 169, 0, 595, 0, 698, 0⟩
  | _, _ => (dimR_bal_poly r).shiftToNPoly sMin

private theorem dimR_bal_shiftedN_eq (r sMin : Nat) (hr : r < 6) (hs : sMin = 2 ∨ sMin = 3) :
    dimR_bal_shiftedN r sMin = (dimR_bal_poly r).shiftToNPoly sMin := by
  rcases hs with rfl | rfl
  · match r with | 0 | 1 | 2 | 3 | 4 | 5 => decide | r + 6 => omega
  · match r with | 0 | 1 | 2 | 3 | 4 | 5 => decide | r + 6 => omega

/-- Pure-Nat gap checker: gap(t + sMin) >= floorN(t) for all t >= 0 (100% pure Nat!). -/
def checkConfigGapGeN (r sMin : Nat) (dimN floorN : NPoly3) (T delP varP : List Nat) : Bool :=
  let ch := k4Chords T
  let delOrder := applyPerm3 ch delP
  let varOrder := applyPerm3 ch varP
  let (L0, L1, L2) := k4NBoxBounds r sMin T varOrder
  let gens := k4NNonFundGens r sMin T delOrder varOrder
  match ieNPoly L0 L1 L2 gens with
  | none => false
  | some P => ((P.sub dimN).sub floorN).isNonneg

/-- Pure-Nat strict positivity checker: gap(t + sMin) > 0 for all t >= 0 (100% pure Nat!). -/
def checkConfigGapPosN (r sMin : Nat) (dimN : NPoly3) (T delP varP : List Nat) : Bool :=
  let ch := k4Chords T
  let delOrder := applyPerm3 ch delP
  let varOrder := applyPerm3 ch varP
  let (L0, L1, L2) := k4NBoxBounds r sMin T varOrder
  let gens := k4NNonFundGens r sMin T delOrder varOrder
  match ieNPoly L0 L1 L2 gens with
  | none => false
  | some P => (P.sub dimN).isPos

theorem checkConfigGapGeN_sound (r sMin : Nat) (hr : r < 6) (hsMin : sMin = 2 ∨ sMin = 3)
    (floorPoly : Poly3) (floorN : NPoly3) (hfl : floorN = floorPoly.shiftToNPoly sMin)
    (T : List Nat) (hT : T ∈ k4Trees)
    (delP : List Nat) (hdel : delP ∈ perms3)
    (varP : List Nat) (hvar : varP ∈ perms3)
    (hok : checkConfigGapGeN r sMin (dimR_bal_shiftedN r sMin) floorN T delP varP = true) :
    ∀ s : Nat, sMin ≤ s →
      dimR_K4_partitions ((balDeltas r).map (fun d => ((s + d : Nat) : Int))) + floorPoly.eval s ≤
      (k4CardLDirect r s T delP varP : Int) := by
  have hs1 : 1 ≤ sMin := by rcases hsMin with rfl | rfl <;> omega
  unfold checkConfigGapGeN at hok
  dsimp only at hok
  cases hie : ieNPoly (k4NBoxBounds r sMin T (applyPerm3 (k4Chords T) varP)).1
                      (k4NBoxBounds r sMin T (applyPerm3 (k4Chords T) varP)).2.1
                      (k4NBoxBounds r sMin T (applyPerm3 (k4Chords T) varP)).2.2
                      (k4NNonFundGens r sMin T (applyPerm3 (k4Chords T) delP) (applyPerm3 (k4Chords T) varP)) with
  | none => simp [hie] at hok
  | some P =>
      simp only [hie] at hok
      have hsound := ieNPoly_sound _ _ _ _ P hie
      have hnn := NPoly3.eval_nonneg_of_isNonneg _ hok
      intro s hs
      have hst : s = (s - sMin) + sMin := by omega
      have h1 := hsound (s - sMin)
      have h2 := hnn (s - sMin)
      rw [dimR_bal_shiftedN_eq r sMin hr hsMin, hfl, NPoly3.eval_sub, NPoly3.eval_sub,
          Poly3.eval_shiftToNPoly, Poly3.eval_shiftToNPoly, ← hst] at h2
      have hdir := k4_shifted_eval_eq_direct r sMin (s - sMin) hs1 T hT delP hdel varP hvar
      dsimp only at hdir
      rw [← hst] at hdir
      rw [dimR_K4_partitions_eq_bal_poly r s hr, ← hdir, ← h1]
      omega

theorem checkConfigGapPosN_sound (r sMin : Nat) (hr : r < 6) (hsMin : sMin = 2 ∨ sMin = 3)
    (T : List Nat) (hT : T ∈ k4Trees)
    (delP : List Nat) (hdel : delP ∈ perms3)
    (varP : List Nat) (hvar : varP ∈ perms3)
    (hok : checkConfigGapPosN r sMin (dimR_bal_shiftedN r sMin) T delP varP = true) :
    ∀ s : Nat, sMin ≤ s →
      dimR_K4_partitions ((balDeltas r).map (fun d => ((s + d : Nat) : Int))) <
      (k4CardLDirect r s T delP varP : Int) := by
  have hs1 : 1 ≤ sMin := by rcases hsMin with rfl | rfl <;> omega
  unfold checkConfigGapPosN at hok
  dsimp only at hok
  cases hie : ieNPoly (k4NBoxBounds r sMin T (applyPerm3 (k4Chords T) varP)).1
                      (k4NBoxBounds r sMin T (applyPerm3 (k4Chords T) varP)).2.1
                      (k4NBoxBounds r sMin T (applyPerm3 (k4Chords T) varP)).2.2
                      (k4NNonFundGens r sMin T (applyPerm3 (k4Chords T) delP) (applyPerm3 (k4Chords T) varP)) with
  | none => simp [hie] at hok
  | some P =>
      simp only [hie] at hok
      have hsound := ieNPoly_sound _ _ _ _ P hie
      have hpos := NPoly3.eval_pos_of_isPos _ hok
      intro s hs
      have hst : s = (s - sMin) + sMin := by omega
      have h1 := hsound (s - sMin)
      have h2 := hpos (s - sMin)
      rw [dimR_bal_shiftedN_eq r sMin hr hsMin, NPoly3.eval_sub, Poly3.eval_shiftToNPoly, ← hst] at h2
      have hdir := k4_shifted_eval_eq_direct r sMin (s - sMin) hs1 T hT delP hdel varP hvar
      dsimp only at hdir
      rw [← hst] at hdir
      rw [dimR_K4_partitions_eq_bal_poly r s hr, ← hdir, ← h1]
      omega

/-- The sharp global minimum gap polynomial (s - 1)^2 * (2s - 1) = 2s^3 - 5s^2 + 4s - 1. -/
def starMinGapPoly : Poly3 := ⟨2, -5, 4, -1⟩
def starMinGapN : NPoly3 := ⟨2, 0, 7, 0, 8, 0, 3, 0⟩

private theorem starMinGapN_eq : starMinGapN = starMinGapPoly.shiftToNPoly 2 := by decide

theorem starMinGapPoly_ge_3 (s : Nat) (hs : 2 ≤ s) :
    3 ≤ starMinGapPoly.eval s := by
  have h : (starMinGapN.sub ⟨0, 0, 0, 0, 0, 0, 3, 0⟩).isNonneg = true := by decide
  have hnn := NPoly3.eval_nonneg_of_isNonneg _ h (s - 2)
  rw [starMinGapN_eq, NPoly3.eval_sub, Poly3.eval_shiftToNPoly] at hnn
  have hst : (s - 2) + 2 = s := by omega
  rw [hst] at hnn
  have h3 : (NPoly3.mk 0 0 0 0 0 0 3 0).eval (s - 2) = 3 := by unfold NPoly3.eval; simp
  omega

/-- Pure-Nat kernel check across ALL 576 double orderings of uniform K_4^(s) (s >= 2). -/
def checkUniformAll576 : Bool :=
  let dimN := dimR_bal_shiftedN 0 2
  k4Trees.all (fun T =>
    perms3.all (fun delP =>
      perms3.all (fun varP =>
        checkConfigGapGeN 0 2 dimN starMinGapN T delP varP)))

theorem checkUniformAll576_true : checkUniformAll576 = true := by decide +kernel

/-- MAIN THEOREM A (Unconditional All-s Disproof, Uniform K_4^(s), ALL 576 Double Orderings):
    For every s >= 2, every spanning tree T of K_4, and every pair of deletion/variable chord
    orderings (delP, varP) in S_3 x S_3,
      |L(K_4^(s))| >= dim_F R_F(K_4^(s)) + (s - 1)^2 (2s - 1) >= dim_F R_F(K_4^(s)) + 3. -/
theorem k4_uniform_all_576_double_orderings_fail (s : Nat) (hs : 2 ≤ s)
    (T : List Nat) (hT : T ∈ k4Trees)
    (delP : List Nat) (hdel : delP ∈ perms3)
    (varP : List Nat) (hvar : varP ∈ perms3) :
    dimR_K4_partitions ((balDeltas 0).map (fun d => ((s + d : Nat) : Int))) + starMinGapPoly.eval s ≤
      (k4CardLDirect 0 s T delP varP : Int) ∧
    dimR_K4_partitions ((balDeltas 0).map (fun d => ((s + d : Nat) : Int))) + 3 ≤
      (k4CardLDirect 0 s T delP varP : Int) := by
  have h1 := List.all_eq_true.mp checkUniformAll576_true T hT
  have h2 := List.all_eq_true.mp h1 delP hdel
  have h3 := List.all_eq_true.mp h2 varP hvar
  have hge := checkConfigGapGeN_sound 0 2 (by decide) (Or.inl rfl) starMinGapPoly starMinGapN starMinGapN_eq
                T hT delP hdel varP hvar h3 s hs
  have h3ge := starMinGapPoly_ge_3 s hs
  exact ⟨hge, by omega⟩

/-- Pure-Nat precomputed shifted t=s-2 forms of the 4 single and 13 double gap polynomials. -/
def expectedSingleGapsN : List (NPoly3 × Nat) :=
  [ (⟨2, 0, 7, 0, 8, 0, 3, 0⟩, 24),
    (⟨4, 0, 16, 0, 21, 0, 9, 0⟩, 24),
    (⟨4, 0, 18, 0, 26, 0, 12, 0⟩, 24),
    (⟨7, 0, 29, 0, 39, 0, 17, 0⟩, 24) ]

def expectedDoubleGapsN : List (NPoly3 × Nat) :=
  [ (⟨2, 0, 7, 0, 8, 0, 3, 0⟩, 24),
    (⟨2, 0, 8, 0, 10, 0, 4, 0⟩, 24),
    (⟨2, 0, 8, 0, 11, 0, 5, 0⟩, 24),
    (⟨2, 0, 9, 0, 13, 0, 6, 0⟩, 24),
    (⟨2, 0, 10, 0, 16, 0, 8, 0⟩, 48),
    (⟨4, 0, 16, 0, 21, 0, 9, 0⟩, 24),
    (⟨4, 0, 18, 0, 26, 0, 12, 0⟩, 144),
    (⟨4, 0, 19, 0, 31, 0, 17, 0⟩, 24),
    (⟨4, 0, 20, 0, 33, 0, 18, 0⟩, 24),
    (⟨4, 0, 22, 0, 40, 0, 24, 0⟩, 72),
    (⟨7, 0, 29, 0, 39, 0, 17, 0⟩, 48),
    (⟨7, 0, 32, 0, 49, 0, 25, 0⟩, 48),
    (⟨7, 0, 38, 0, 68, 0, 40, 0⟩, 48) ]

def uniformGapNPoly (T delP varP : List Nat) : Option NPoly3 :=
  let ch := k4Chords T
  let delOrder := applyPerm3 ch delP
  let varOrder := applyPerm3 ch varP
  let (L0, L1, L2) := k4NBoxBounds 0 2 T varOrder
  let gens := k4NNonFundGens 0 2 T delOrder varOrder
  match ieNPoly L0 L1 L2 gens with
  | none => none
  | some P => some (P.sub (dimR_bal_shiftedN 0 2))

def incCount (P : Option NPoly3) : List (NPoly3 × Nat) → List (NPoly3 × Nat)
  | [] => []
  | (Q, cnt) :: rest =>
      if P == some Q then (Q, cnt + 1) :: rest
      else (Q, cnt) :: incCount P rest

def checkExact13Multiplicities : Bool :=
  let initS := expectedSingleGapsN.map (fun (Q, _) => (Q, 0))
  let initD := expectedDoubleGapsN.map (fun (Q, _) => (Q, 0))
  let resS := k4Trees.foldl (fun acc T =>
    perms3.foldl (fun acc2 p => incCount (uniformGapNPoly T p p) acc2) acc) initS
  let resD := k4Trees.foldl (fun acc T =>
    perms3.foldl (fun acc2 dp =>
      perms3.foldl (fun acc3 vp => incCount (uniformGapNPoly T dp vp) acc3) acc2) acc) initD
  (resS == expectedSingleGapsN) && (resD == expectedDoubleGapsN)

theorem k4_uniform_exact_4_single_and_13_double_classes :
    checkExact13Multiplicities = true := by decide +kernel

/-- Deduplicated pure-Nat kernel checks for balanced K_4^bal(p) across all 6 residue classes:
    - r = 0 (s >= 2, all 576 double) is already certified by `checkUniformAll576_true`!
    - r in {2, 5} (s >= 2, all 576 double) covers both single (s >= 2) and double (s >= 2)!
    - r in {1, 3, 4} (s >= 2, all 96 single) covers single (s >= 2)!
    - r in {1, 3, 4} (s >= 3, all 576 double) covers double (s >= 3)! -/
def checkBalSingleR134 : Bool :=
  [1, 3, 4].all (fun r =>
    let dimN := dimR_bal_shiftedN r 2
    k4Trees.all (fun T =>
      perms3.all (fun p =>
        checkConfigGapPosN r 2 dimN T p p)))

def checkBalDoubleR25 : Bool :=
  [2, 5].all (fun r =>
    let dimN := dimR_bal_shiftedN r 2
    k4Trees.all (fun T =>
      perms3.all (fun dp =>
        perms3.all (fun vp =>
          checkConfigGapPosN r 2 dimN T dp vp))))

def checkBalDoubleR134Ge3 : Bool :=
  [1, 3, 4].all (fun r =>
    let dimN := dimR_bal_shiftedN r 3
    k4Trees.all (fun T =>
      perms3.all (fun dp =>
        perms3.all (fun vp =>
          checkConfigGapPosN r 3 dimN T dp vp))))

theorem checkBalSingleR134_true : checkBalSingleR134 = true := by decide +kernel
theorem checkBalDoubleR25_true : checkBalDoubleR25 = true := by decide +kernel
theorem checkBalDoubleR134Ge3_true : checkBalDoubleR134Ge3 = true := by decide +kernel

/-- MAIN THEOREM B (Unconditional All-p >= 10 Disproof, Balanced K_4^bal(p), ALL 96 Single Orderings):
    For EVERY integer p >= 10, writing s = (p + 2) / 6 >= 2 and r = (p + 2) % 6 < 6,
    EVERY standard ordering (T, perm) of K_4^bal(p) has |L| > dim_F R_F(K_4^bal(p)). -/
theorem k4_balanced_all_p_ge_10_single_fail (p : Nat) (hp : 10 ≤ p)
    (T : List Nat) (hT : T ∈ k4Trees)
    (perm : List Nat) (hperm : perm ∈ perms3) :
    let s := (p + 2) / 6
    let r := (p + 2) % 6
    dimR_K4_partitions ((balDeltas r).map (fun d => ((s + d : Nat) : Int))) <
      (k4CardLDirect r s T perm perm : Int) := by
  intro s r
  have hs : 2 ≤ s := by omega
  have hr : r < 6 := by omega
  match hrm : r with
  | 0 =>
      have h0 := (k4_uniform_all_576_double_orderings_fail s hs T hT perm hperm perm hperm).2
      omega
  | 2 | 5 =>
      have hrMem : r ∈ ([2, 5] : List Nat) := by rw [hrm]; decide
      have h1 := List.all_eq_true.mp checkBalDoubleR25_true r hrMem
      have h2 := List.all_eq_true.mp h1 T hT
      have h3 := List.all_eq_true.mp h2 perm hperm
      have h4 := List.all_eq_true.mp h3 perm hperm
      have hres := checkConfigGapPosN_sound r 2 (by omega) (Or.inl rfl) T hT perm hperm perm hperm h4 s hs
      simpa [hrm] using hres
  | 1 | 3 | 4 =>
      have hrMem : r ∈ ([1, 3, 4] : List Nat) := by rw [hrm]; decide
      have h1 := List.all_eq_true.mp checkBalSingleR134_true r hrMem
      have h2 := List.all_eq_true.mp h1 T hT
      have h3 := List.all_eq_true.mp h2 perm hperm
      have hres := checkConfigGapPosN_sound r 2 (by omega) (Or.inl rfl) T hT perm hperm perm hperm h3 s hs
      simpa [hrm] using hres
  | r' + 6 => omega

/-- MAIN THEOREM C (Unconditional Double-Ordering Disproof for Balanced K_4^bal(p)):
    For every p in {10, 12} U {p >= 15}, EVERY doubly-ordered standard ordering (T, delP, varP)
    of K_4^bal(p) has |L| > dim_F R_F(K_4^bal(p)). -/
theorem k4_balanced_double_fail_ge_15 (p : Nat) (hp : p = 10 ∨ p = 12 ∨ 15 ≤ p)
    (T : List Nat) (hT : T ∈ k4Trees)
    (delP : List Nat) (hdel : delP ∈ perms3)
    (varP : List Nat) (hvar : varP ∈ perms3) :
    let s := (p + 2) / 6
    let r := (p + 2) % 6
    dimR_K4_partitions ((balDeltas r).map (fun d => ((s + d : Nat) : Int))) <
      (k4CardLDirect r s T delP varP : Int) := by
  intro s r
  have hs2 : 2 ≤ s := by omega
  have hr : r < 6 := by omega
  match hrm : r with
  | 0 =>
      have h0 := (k4_uniform_all_576_double_orderings_fail s hs2 T hT delP hdel varP hvar).2
      omega
  | 2 | 5 =>
      have hrMem : r ∈ ([2, 5] : List Nat) := by rw [hrm]; decide
      have h1 := List.all_eq_true.mp checkBalDoubleR25_true r hrMem
      have h2 := List.all_eq_true.mp h1 T hT
      have h3 := List.all_eq_true.mp h2 delP hdel
      have h4 := List.all_eq_true.mp h3 varP hvar
      have hres := checkConfigGapPosN_sound r 2 (by omega) (Or.inl rfl) T hT delP hdel varP hvar h4 s hs2
      simpa [hrm] using hres
  | 1 | 3 | 4 =>
      have hs3 : 3 ≤ s := by omega
      have hrMem : r ∈ ([1, 3, 4] : List Nat) := by rw [hrm]; decide
      have h1 := List.all_eq_true.mp checkBalDoubleR134Ge3_true r hrMem
      have h2 := List.all_eq_true.mp h1 T hT
      have h3 := List.all_eq_true.mp h2 delP hdel
      have h4 := List.all_eq_true.mp h3 varP hvar
      have hres := checkConfigGapPosN_sound r 3 (by omega) (Or.inr rfl) T hT delP hdel varP hvar h4 s hs3
      simpa [hrm] using hres
  | r' + 6 => omega


/-! ### Section 5: Concrete Finite Kernel Verification at s = 2 (K_4^(2)) -/

/-- Direct concrete evaluation at s = 2: dim_F R(K_4^(2)) = 79 and min |L| = 82 (gap = 3). -/
theorem k4_s2_concrete_dim_79 :
    dimR_K4_partitions [2, 2, 2, 2, 2, 2] = 79 := by decide

theorem k4_s2_concrete_star_card_82 :
    k4CardLDirect 0 2 [0, 1, 2] [0, 1, 2] [0, 1, 2] = 82 := by decide

end BrownSaganNBC
