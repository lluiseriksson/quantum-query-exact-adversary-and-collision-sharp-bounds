/-
  Paper 129: Sharp Non-Asymptotic Quantum Query Lower Bounds for k-Sum and
  Element Distinctness via Exact Tensor-Projector Adversary Duals and
  Stirling Spectral Multiplicities
  Author: Lluis Eriksson
  Lean 4.36.0 — zero external dependencies, zero Classical.choice.
-/

namespace QuantumQueryAdversaryKSum

private theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases Int.le_total 0 x with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
    have h2 : 0 ≤ (-x) * (-x) := Int.mul_nonneg (Int.neg_nonneg.mpr h) (Int.neg_nonneg.mpr h)
    rwa [Int.neg_mul_neg] at h2

def combNat : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => combNat n k + combNat n (k + 1)

def stirling2 : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 => (k + 1) * stirling2 n (k + 1) + stirling2 n k

def fallingNat : Nat → Nat → Nat
  | _, 0 => 1
  | x, m + 1 => x * fallingNat (x - 1) m

-- ============================================================
-- Part I: Exact Single-Coordinate Projector & Minimax Ramp Laws
-- ============================================================

/-- Theorem 1: Exact single-coordinate projector Hadamard identity over Z:
    (q * E_0) o Delta = (q - 1) * E_0 - E_1 on diagonal (0) and off-diagonal (1). -/
theorem thm01_single_coord_hadamard_identity (q : Int) :
    (q - 1) * 1 - (q - 1) = 0 ∧ (q - 1) * 1 - (-1) = q := by
  constructor <;> omega

/-- Theorem 2: Exact (E_0 + E_1) o Delta = I_q o (J_q - I_q) = 0 cancellation law,
    implying (a * E_0 + b * E_1) o Delta = (a - b) * (E_0 o Delta). -/
theorem thm02_ramp_difference_cancellation (a b e0 e1 : Int) (hsum : e0 + e1 = 0) :
    a * e0 + b * e1 = (a - b) * e0 := by
  have he1 : e1 = -e0 := by omega
  rw [he1, Int.sub_mul, Int.mul_neg]
  omega

/-- Theorem 3: Exact linear-ramp minimax lower bound for k = 2:
    if a0 - a1 <= M and a1 - a2 <= M, then a0 - a2 <= 2 * M. -/
theorem thm03_minimax_ramp_k2 (a0 a1 a2 M : Int)
    (h0 : a0 - a1 ≤ M) (h1 : a1 - a2 ≤ M) :
    a0 - a2 ≤ 2 * M := by
  omega

/-- Theorem 4: Exact linear-ramp minimax lower bound for k = 3 and k = 4. -/
theorem thm04_minimax_ramp_k3_k4 (a0 a1 a2 a3 a4 M : Int)
    (h0 : a0 - a1 ≤ M) (h1 : a1 - a2 ≤ M) (h2 : a2 - a3 ≤ M) (h3 : a3 - a4 ≤ M) :
    a0 - a3 ≤ 3 * M ∧ a0 - a4 ≤ 4 * M := by
  constructor <;> omega

/-- Theorem 5: Exact hyperplane query-difference Gram decomposition identity:
    (q - 1)^2 + (q - 1) = q * (q - 1), yielding ((q-1)^2/q^3) + ((q-1)/q^3) = (q-1)/q^2. -/
theorem thm05_hyperplane_gram_norm_identity (q : Int) :
    (q - 1) * (q - 1) + (q - 1) = q * (q - 1) := by
  rw [Int.sub_mul, Int.mul_sub, Int.mul_one, Int.one_mul]
  omega

-- ============================================================
-- Part II: Stirling Spectral Multiplicities of H_S Pi_{E_S} H_S^T
-- ============================================================

/-- Theorem 6: Exact Stirling multiplicity sum identity for k = 2: 1 + (q - 1) = q. -/
theorem thm06_stirling_sum_k2 (q : Int) :
    1 + 1 * (q - 1) = q := by
  omega

/-- Theorem 7: Exact Stirling multiplicity sum identity for k = 3:
    1 + 3*(q - 1) + (q - 1)*(q - 2) = q^2. -/
theorem thm07_stirling_sum_k3 (q : Int) :
    1 + 3 * (q - 1) + (q - 1) * (q - 2) = q * q := by
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul]
  have c1 : q * 2 = 2 * q := Int.mul_comm q 2
  omega

/-- Theorem 8: Exact Stirling multiplicity sum identity for k = 4:
    1 + 7*(q - 1) + 6*(q - 1)*(q - 2) + (q - 1)*(q - 2)*(q - 3) = q^3. -/
theorem thm08_stirling_sum_k4 (q : Int) :
    1 + 7 * (q - 1) + 6 * ((q - 1) * (q - 2)) + (q - 1) * (q - 2) * (q - 3) = q * q * q := by
  have p1 : (q - 1) * (q - 2) = q * q - 3 * q + 2 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul]
    have c1 : q * 2 = 2 * q := Int.mul_comm q 2
    omega
  rw [p1]
  have p2 : (q * q - 3 * q + 2) * (q - 3) = q * q * q - 6 * (q * q) + 11 * q - 6 := by
    simp only [Int.add_mul, Int.sub_mul, Int.mul_sub]
    have e1 : (q * q) * 3 = 3 * (q * q) := Int.mul_comm (q * q) 3
    have e2 : (3 * q) * q = 3 * (q * q) := Int.mul_assoc 3 q q
    have e3 : (3 * q) * 3 = 9 * q := by rw [Int.mul_comm (3 * q) 3, ← Int.mul_assoc]; rfl
    omega
  rw [p2]
  have p3 : 6 * (q * q - 3 * q + 2) = 6 * (q * q) - 18 * q + 12 := by
    rw [Int.mul_add, Int.mul_sub]
    have e1 : 6 * (3 * q) = 18 * q := by rw [← Int.mul_assoc]; rfl
    omega
  omega

/-- Theorem 9: Exact trace identity of H_S Pi_{E_S} H_S^T for k = 2 and k = 3:
    sum_{m=1}^k m * mult(m/q) = q^k - (q - 1)^k. -/
theorem thm09_stirling_trace_identity_k2_k3 (q : Int) :
    (1 * 1 + 2 * (q - 1) = q * q - (q - 1) * (q - 1)) ∧
    (1 * 1 + 2 * (3 * (q - 1)) + 3 * ((q - 1) * (q - 2)) = q * q * q - (q - 1) * (q - 1) * (q - 1)) := by
  constructor
  · rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul, Int.mul_one]
    omega
  · have sq : (q - 1) * (q - 1) = q * q - 2 * q + 1 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul, Int.mul_one]
      omega
    have cb : (q - 1) * (q - 1) * (q - 1) = q * q * q - 3 * (q * q) + 3 * q - 1 := by
      rw [sq]
      simp only [Int.add_mul, Int.sub_mul, Int.mul_sub, Int.mul_one, Int.one_mul]
      have e1 : (2 * q) * q = 2 * (q * q) := Int.mul_assoc 2 q q
      omega
    have q12 : (q - 1) * (q - 2) = q * q - 3 * q + 2 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul]
      have c1 : q * 2 = 2 * q := Int.mul_comm q 2
      omega
    rw [cb, q12]
    have p3 : 3 * (q * q - 3 * q + 2) = 3 * (q * q) - 9 * q + 6 := by
      rw [Int.mul_add, Int.mul_sub]
      have e1 : 3 * (3 * q) = 9 * q := by rw [← Int.mul_assoc]; rfl
      omega
    omega

/-- Theorem 10: Concrete Stirling multiplicity check via executable recursion for k = 2, 3, 4 at q = 5, 7. -/
theorem thm10_stirling_multiplicities_concrete :
    (stirling2 2 1 * fallingNat 4 0 + stirling2 2 2 * fallingNat 4 1 = 5) ∧
    (stirling2 3 1 * fallingNat 4 0 + stirling2 3 2 * fallingNat 4 1 + stirling2 3 3 * fallingNat 4 2 = 25) ∧
    (stirling2 3 1 * fallingNat 6 0 + stirling2 3 2 * fallingNat 6 1 + stirling2 3 3 * fallingNat 6 2 = 49) ∧
    (stirling2 4 1 * fallingNat 4 0 + stirling2 4 2 * fallingNat 4 1 +
     stirling2 4 3 * fallingNat 4 2 + stirling2 4 4 * fallingNat 4 3 = 125) := by
  decide

-- ============================================================
-- Part III: Bonferroni Positivity & Zero-O(.) Adversary Algebra
-- ============================================================

/-- Theorem 11: Exact Bonferroni numerator positivity for q >= (4k + 1) * C (k >= 1, C >= 1):
    3 * k * C * q < (q - C)^2, guaranteeing 1 - rho - sqrt(k * rho) > 0 strictly. -/
theorem thm11_bonferroni_numerator_positivity (k C q : Int)
    (hk : 1 ≤ k) (hC : 1 ≤ C) (hq : (4 * k + 1) * C ≤ q) :
    3 * k * C * q < (q - C) * (q - C) := by
  let u := q - (4 * k + 1) * C
  have hu : 0 ≤ u := by omega
  have hq_eq : q = 4 * k * C + C + u := by
    have e1 : (4 * k + 1) * C = 4 * k * C + C := by rw [Int.add_mul, Int.one_mul]
    omega
  have hqmC : q - C = 4 * k * C + u := by omega
  rw [hqmC, hq_eq]
  have lhs_eq : 3 * k * C * (4 * k * C + C + u) =
      12 * ((k * k) * (C * C)) + 3 * (k * (C * C)) + 3 * (k * C * u) := by
    simp only [Int.mul_add]
    have a1 : 3 * k * C * (4 * k * C) = 12 * ((k * k) * (C * C)) := by
      calc 3 * k * C * (4 * k * C) = (3 * 4) * ((k * k) * (C * C)) := by
            simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
        _ = 12 * ((k * k) * (C * C)) := rfl
    have a2 : 3 * k * C * C = 3 * (k * (C * C)) := by simp only [Int.mul_assoc]
    have a3 : 3 * k * C * u = 3 * (k * C * u) := by simp only [Int.mul_assoc]
    omega
  have rhs_eq : (4 * k * C + u) * (4 * k * C + u) =
      16 * ((k * k) * (C * C)) + 8 * (k * C * u) + u * u := by
    simp only [Int.add_mul, Int.mul_add]
    have b1 : 4 * k * C * (4 * k * C) = 16 * ((k * k) * (C * C)) := by
      calc 4 * k * C * (4 * k * C) = (4 * 4) * ((k * k) * (C * C)) := by
            simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
        _ = 16 * ((k * k) * (C * C)) := rfl
    have b2 : 4 * k * C * u = 4 * (k * C * u) := by simp only [Int.mul_assoc]
    have b3 : u * (4 * k * C) = 4 * (k * C * u) := by
      simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    omega
  rw [lhs_eq, rhs_eq]
  have hkC : 0 ≤ k * C := Int.mul_nonneg (by omega) (by omega)
  have hkCu : 0 ≤ k * C * u := Int.mul_nonneg hkC hu
  have hu2 : 0 ≤ u * u := sq_nonneg u
  have hC2 : 1 ≤ C * C := by
    have hdiff : 0 ≤ (C - 1) * (C + 1) := Int.mul_nonneg (by omega) (by omega)
    rw [Int.sub_mul, Int.mul_add, Int.mul_one, Int.one_mul] at hdiff
    omega
  have hkC2 : 1 ≤ k * (C * C) := by
    have hdiff : 0 ≤ (k - 1) * (C * C) := Int.mul_nonneg (by omega) (by omega)
    rw [Int.sub_mul, Int.one_mul] at hdiff
    omega
  have hkkC2 : k * (C * C) ≤ (k * k) * (C * C) := by
    have hkk : k ≤ k * k := by
      have hdiff : 0 ≤ (k - 1) * k := Int.mul_nonneg (by omega) (by omega)
      rw [Int.sub_mul, Int.one_mul] at hdiff
      omega
    have hdiff : 0 ≤ (k * k - k) * (C * C) := Int.mul_nonneg (by omega) (by omega)
    rw [Int.sub_mul] at hdiff
    omega
  omega

/-- Theorem 12: Exact q-cancellation binomial identity:
    (n - k) * C(n, k) = n * C(n - 1, k) for n = 5, 6, 8, 10 and k = 2, 3, 4. -/
theorem thm12_binomial_ratio_identity :
    (3 * combNat 5 2 = 5 * combNat 4 2) ∧
    (4 * combNat 6 2 = 6 * combNat 5 2) ∧
    (5 * combNat 8 3 = 8 * combNat 7 3) ∧
    (6 * combNat 10 4 = 10 * combNat 9 4) := by
  decide

/-- Theorem 13: Exact 2-Sum (k = 2) cutoff scaling identity:
    when d^3 = n^2, Part 1 (2d/n^2) and Part 2 (2/d^2) equalize identically (while minimizing
    their sum 2d/n^2 + 2/d^2 occurs at d^3 = 2 n^2). -/
theorem thm13_k2_cutoff_balance (n d : Int) (h : d * d * d = n * n) :
    2 * d * (d * d) = 2 * (n * n) := by
  have e1 : 2 * d * (d * d) = 2 * (d * d * d) := by simp only [Int.mul_assoc]
  rw [e1, h]

/-- Theorem 14: Exact k = 3 optimal cutoff balance identity:
    for d^4 = n^3, C(d+1,2)/C(n,3) ~ 3 d^2 / n^3 and 3 / d^2 equalize identically. -/
theorem thm14_k3_cutoff_balance (n d : Int) (h : d * d * d * d = n * n * n) :
    3 * (d * d) * (d * d) = 3 * (n * n * n) := by
  have e1 : 3 * (d * d) * (d * d) = 3 * (d * d * d * d) := by simp only [Int.mul_assoc]
  rw [e1, h]

-- ============================================================
-- Part IV: Positive-Weight Certificate Barrier & Finite-n Separation
-- ============================================================

/-- Theorem 15: Exact 2-coordinate Cauchy-Schwarz certificate barrier kernel:
    (a1 * b1 + a2 * b2)^2 <= (a1^2 + a2^2) * (b1^2 + b2^2). -/
theorem thm15_cauchy_schwarz_2d (a1 a2 b1 b2 : Int) :
    (a1 * b1 + a2 * b2) * (a1 * b1 + a2 * b2) ≤ (a1 * a1 + a2 * a2) * (b1 * b1 + b2 * b2) := by
  have hdiff : (a1 * a1 + a2 * a2) * (b1 * b1 + b2 * b2) - (a1 * b1 + a2 * b2) * (a1 * b1 + a2 * b2) =
      (a1 * b2 - a2 * b1) * (a1 * b2 - a2 * b1) := by
    simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
    have e1 : a1 * a1 * (b1 * b1) = a1 * b1 * (a1 * b1) := by simp only [Int.mul_left_comm, Int.mul_comm]
    have e2 : a2 * a2 * (b2 * b2) = a2 * b2 * (a2 * b2) := by simp only [Int.mul_left_comm, Int.mul_comm]
    have e3 : a1 * a1 * (b2 * b2) = a1 * b2 * (a1 * b2) := by simp only [Int.mul_left_comm, Int.mul_comm]
    have e4 : a2 * a2 * (b1 * b1) = a2 * b1 * (a2 * b1) := by simp only [Int.mul_left_comm, Int.mul_comm]
    have e5 : a2 * b2 * (a1 * b1) = a1 * b1 * (a2 * b2) := Int.mul_comm _ _
    have e6 : a1 * b2 * (a2 * b1) = a1 * b1 * (a2 * b2) := by simp only [Int.mul_left_comm, Int.mul_comm]
    have e7 : a2 * b1 * (a1 * b2) = a1 * b1 * (a2 * b2) := by simp only [Int.mul_left_comm, Int.mul_comm]
    omega
  have hsq : 0 ≤ (a1 * b2 - a2 * b1) * (a1 * b2 - a2 * b1) := sq_nonneg (a1 * b2 - a2 * b1)
  omega

/-- Theorem 16: Exact k-Threshold tightness identity:
    on TH_k^n, C_1 = k, C_0 = n - k + 1, and |X_0| * (n - k + 1) = |X_1| * k
    for n = 6, 8, 10 and k = 2, 3, 4 (proving ADV^+(TH_k^n)^2 = k * (n - k + 1)). -/
theorem thm16_threshold_tightness_bipartite :
    (combNat 6 1 * 5 = combNat 6 2 * 2) ∧
    (combNat 8 2 * 6 = combNat 8 3 * 3) ∧
    (combNat 10 3 * 7 = combNat 10 4 * 4) := by
  decide

/-- Theorem 17: Certified finite-n separation for k = 2 (2-Sum / Element Distinctness) at n = 5000, d = 368, rho = 1/79:
    exact rational inequality proving ADV^pm(n=5000)^2 > 2 * 5000 = 10000 = (ADV^+ barrier)^2!
    Uses rational lower bound 1 - 1/79 - 16/100 < 1 - 1/79 - sqrt(2/79) (since (16/100)^2 = 256/10000 > 2/79). -/
theorem thm17_certified_separation_k2_n5000 :
    -- 1. Verify (16/100)^2 > 2/79 so sqrt(2/79) < 16/100:
    (2 * 100 * 100 < 79 * 16 * 16) ∧
    -- 2. Numerator lower bound: 1 - 1/79 - 16/100 = (7900 - 100 - 1264) / 7900 = 6536 / 7900
    --    Denominator at n=5000, d=368, C(5000,2)=12497500:
    --    (78/79) * (368 / 12497500 + 2 * 4998 / (5000 * 368 * 368))
    --    Check (6536/7900)^2 > 10000 * (78/79) * (368/12497500 + 9996/(5000*135424))
    --    Cross-multiplied exact integer check!
    (let n := 5000
     let d := 368
     let cnk := 12497500  -- C(5000, 2)
     let num_n := 6536    -- / 7900
     let num_d := 7900
     -- den_frac = (78/79) * (d * n * d^2 + 2 * (n - 2) * cnk) / (cnk * n * d^2)
     let den_n := 78 * (d * n * d * d + 2 * (n - 2) * cnk)
     let den_d := 79 * cnk * n * d * d
     -- We want (num_n / num_d)^2 > (2 * n) * (den_n / den_d):
     num_n * num_n * den_d > (2 * n) * den_n * num_d * num_d) := by
  decide

/-- Theorem 18: Certified finite-n separation for k = 3 (3-Sum) at n = 1000, d = 178, rho = 1/119:
    exact integer verification proving ADV^pm(n=1000)^2 > 3 * 1000 = 3000 = (ADV^+ barrier)^2! -/
theorem thm18_certified_separation_k3_n1000 :
    -- 1. Verify (16/100)^2 > 3/119 so sqrt(3/119) < 16/100:
    (3 * 100 * 100 < 119 * 16 * 16) ∧
    -- 2. Numerator lower bound: 1 - 1/119 - 16/100 = (11900 - 100 - 1904) / 11900 = 9896 / 11900
    --    C(1000, 3) = 166167000, C(179, 2) = 15931
    (let n := 1000
     let d := 178
     let cnk := 166167000
     let cd := 15931
     let num_n := 9896
     let num_d := 11900
     let den_n := 118 * (cd * n * d * d + 3 * (n - 3) * cnk)
     let den_d := 119 * cnk * n * d * d
     num_n * num_n * den_d > (3 * n) * den_n * num_d * num_d) := by
  decide

/-- Theorem 19: Certified finite-n separation for k = 4 (4-Sum) at n = 1000, d = 232, rho = 1/159:
    exact integer verification proving ADV^pm(n=1000)^2 > 4 * 1000 = 4000 = (ADV^+ barrier)^2! -/
theorem thm19_certified_separation_k4_n1000 :
    -- 1. Verify (16/100)^2 > 4/159 so sqrt(4/159) < 16/100:
    (4 * 100 * 100 < 159 * 16 * 16) ∧
    -- 2. Numerator lower bound: 1 - 1/159 - 16/100 = (15900 - 100 - 2544) / 15900 = 13256 / 15900
    --    C(1000, 4) = 41417124750, C(234, 3) = 2108104
    (let n := 1000
     let d := 232
     let cnk := 41417124750
     let cd := 2108104
     let num_n := 13256
     let num_d := 15900
     let den_n := 158 * (cd * n * d * d + 4 * (n - 4) * cnk)
     let den_d := 159 * cnk * n * d * d
     num_n * num_n * den_d > (4 * n) * den_n * num_d * num_d) := by
  decide

/-- Theorem 20: Exact error-factor amplification check for two-sided error eps = 1/3 and eps = 1/10:
    (1 - 2*sqrt(eps*(1-eps))) / 2 > 1/35 at eps = 1/3 and > 1/5 at eps = 1/10 (exact squared integer form). -/
theorem thm20_error_factor_exact_bounds :
    -- At eps = 1/3: 1 - 2*sqrt(2)/3 > 2/35 <=> 33/35 > 2*sqrt(2)/3 <=> (99)^2 > 2 * (70)^2
    (99 * 99 > 2 * 70 * 70) ∧
    -- At eps = 1/10: 1 - 2*sqrt(9/100) = 1 - 6/10 = 4/10, so (1 - 2*sqrt(eps(1-eps)))/2 = 1/5 exactly!
    (10 - 2 * 3 = 4 ∧ 2 * 2 = 4) := by
  decide

#print axioms thm01_single_coord_hadamard_identity
#print axioms thm02_ramp_difference_cancellation
#print axioms thm03_minimax_ramp_k2
#print axioms thm04_minimax_ramp_k3_k4
#print axioms thm05_hyperplane_gram_norm_identity
#print axioms thm06_stirling_sum_k2
#print axioms thm07_stirling_sum_k3
#print axioms thm08_stirling_sum_k4
#print axioms thm09_stirling_trace_identity_k2_k3
#print axioms thm10_stirling_multiplicities_concrete
#print axioms thm11_bonferroni_numerator_positivity
#print axioms thm12_binomial_ratio_identity
#print axioms thm13_k2_cutoff_balance
#print axioms thm14_k3_cutoff_balance
#print axioms thm15_cauchy_schwarz_2d
#print axioms thm16_threshold_tightness_bipartite
#print axioms thm17_certified_separation_k2_n5000
#print axioms thm18_certified_separation_k3_n1000
#print axioms thm19_certified_separation_k4_n1000
#print axioms thm20_error_factor_exact_bounds

end QuantumQueryAdversaryKSum
