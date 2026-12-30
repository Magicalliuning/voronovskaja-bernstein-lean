module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.Polynomial.Bernstein
public import Mathlib.Topology.UnitInterval
public import Mathlib.Tactic

@[expose] public section

open Topology Filter Real unitInterval Polynomial

namespace VoronovskajaTypeFormula

/--
Cumulative sum $J_{n,k}(x) = \sum_{j=k}^n p_{n,j}(x)$.
-/
noncomputable def bernsteinTail (n k : ℕ) : Polynomial ℝ :=
  ∑ j ∈ Finset.Icc k n, bernsteinPolynomial ℝ n j

/--
Bézier–type Bernstein operator:
$$
(B_{n,\alpha} f)(x)
= \sum_{k=0}^{n}
f\!\left(\frac{k}{n}\right)
\left(
J_{n,k}(x)^{\alpha}
- J_{n,k+1}(x)^{\alpha}
\right)
$$
-/
noncomputable def bezierBernstein (n : ℕ) (α : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1),
    f (k / n) * ((bernsteinTail n k).eval x ^ α - (bernsteinTail n (k + 1)).eval x ^ α)

end VoronovskajaTypeFormula

namespace VoronovskajaBernstein

open Topology Filter Real unitInterval Polynomial VoronovskajaTypeFormula

/-- Shorthand for the evaluated Bernstein basis polynomial `p_{n,k}(x)`. -/
noncomputable def bWeight (n k : ℕ) (x : ℝ) : ℝ :=
  (bernsteinPolynomial ℝ n k).eval x

lemma bWeight_eq (n k : ℕ) (x : ℝ) :
    bWeight n k x = (n.choose k : ℝ) * x ^ k * (1 - x) ^ (n - k) := by
  simp [bWeight, bernsteinPolynomial]

lemma bWeight_nonneg {n k : ℕ} {x : ℝ} (hx : x ∈ I) : 0 ≤ bWeight n k x := by
  rw [bWeight_eq]
  rcases hx with ⟨hx0, hx1⟩
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx0 _))
    (pow_nonneg (sub_nonneg.mpr hx1) _)

lemma bezierBernstein_one_eq (n : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    bezierBernstein n 1 f x =
      ∑ k ∈ Finset.range (n + 1), f ((k : ℝ) / (n : ℝ)) * bWeight n k x := by
  unfold bezierBernstein
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [Real.rpow_one, Real.rpow_one]
  have htail : bernsteinTail n k = bernsteinPolynomial ℝ n k + bernsteinTail n (k + 1) := by
    rw [bernsteinTail, bernsteinTail, ← Finset.insert_Icc_add_one_left_eq_Icc hkn,
      Finset.sum_insert]
    simp
  rw [htail, Polynomial.eval_add]
  simp [bWeight]

lemma sum_bWeight (n : ℕ) (x : ℝ) :
    ∑ k ∈ Finset.range (n + 1), bWeight n k x = 1 := by
  unfold bWeight
  rw [← Polynomial.eval_finsetSum, bernsteinPolynomial.sum ℝ n, Polynomial.eval_one]

private lemma choose_succ_mul (n j : ℕ) :
    (j + 1) * (n + 1).choose (j + 1) = (n + 1) * n.choose j := by
  induction n generalizing j with
  | zero =>
    cases j with
    | zero => simp
    | succ k =>
      rw [Nat.choose_eq_zero_of_lt (by omega : 1 < k + 1 + 1),
        Nat.choose_eq_zero_of_lt (by omega : 0 < k + 1)]
      simp
  | succ n ih =>
    cases j with
    | zero => simp
    | succ k =>
      rw [Nat.choose_succ_succ (n + 1) (k + 1)]
      have h0 : (n + 1).choose (k + 1) = n.choose k + n.choose (k + 1) :=
        Nat.choose_succ_succ n k
      have h1 := ih k
      have h2 := ih (k + 1)
      have hmul : (k + 1 + 1) * ((n + 1).choose (k + 1) + (n + 1).choose (k + 1 + 1)) =
          (k + 1) * (n + 1).choose (k + 1) + (n + 1).choose (k + 1) +
          (k + 1 + 1) * (n + 1).choose (k + 1 + 1) := by ring
      rw [hmul, h1, h2, h0]
      ring

private lemma bWeight_shift (n j : ℕ) (x : ℝ) :
    ((j + 1 : ℕ) : ℝ) * bWeight (n + 1) (j + 1) x = (n + 1 : ℝ) * x * bWeight n j x := by
  rw [bWeight_eq, bWeight_eq, show n + 1 - (j + 1) = n - j by omega, pow_succ]
  have hch : ((j + 1 : ℕ) : ℝ) * ((n + 1).choose (j + 1) : ℝ) =
      ((n + 1 : ℕ) : ℝ) * (n.choose j : ℝ) := by
    exact_mod_cast choose_succ_mul n j
  push_cast at hch ⊢
  calc ((j : ℝ) + 1) * (((n + 1).choose (j + 1) : ℝ) * (x ^ j * x) * (1 - x) ^ (n - j))
      = (((j : ℝ) + 1) * ((n + 1).choose (j + 1) : ℝ)) * (x ^ j * x * (1 - x) ^ (n - j)) := by ring
    _ = (((n : ℝ) + 1) * (n.choose j : ℝ)) * (x ^ j * x * (1 - x) ^ (n - j)) := by rw [hch]
    _ = ((n : ℝ) + 1) * x * ((n.choose j : ℝ) * x ^ j * (1 - x) ^ (n - j)) := by ring

/-- Factorial-moment shift identity for Bernstein weights. -/
private lemma sum_mul_bWeight_succ (n : ℕ) (x : ℝ) (g : ℕ → ℝ) :
    ∑ k ∈ Finset.range (n + 2), ((k : ℝ) * g (k - 1)) * bWeight (n + 1) k x =
      ((n + 1 : ℕ) : ℝ) * x * ∑ j ∈ Finset.range (n + 1), g j * bWeight n j x := by
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, add_zero, Nat.add_sub_cancel]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h := bWeight_shift n j x
  push_cast at h ⊢
  calc ((j : ℝ) + 1) * g j * bWeight (n + 1) (j + 1) x
      = g j * (((j : ℝ) + 1) * bWeight (n + 1) (j + 1) x) := by ring
    _ = g j * (((n : ℝ) + 1) * x * bWeight n j x) := by rw [h]
    _ = ((n : ℝ) + 1) * x * (g j * bWeight n j x) := by ring

lemma moment_fac1 (n : ℕ) (x : ℝ) :
    ∑ k ∈ Finset.range (n + 1), (k : ℝ) * bWeight n k x = (n : ℝ) * x := by
  cases n with
  | zero => simp
  | succ m =>
    have h := sum_mul_bWeight_succ m x (fun _ => 1)
    simp only [mul_one, one_mul, sum_bWeight] at h
    exact h

lemma moment_fac2 (n : ℕ) (x : ℝ) :
    ∑ k ∈ Finset.range (n + 1), (k : ℝ) * ((k : ℝ) - 1) * bWeight n k x =
      (n : ℝ) * ((n : ℝ) - 1) * x ^ 2 := by
  cases n with
  | zero => simp
  | succ m =>
    have h := sum_mul_bWeight_succ m x (fun j => (j : ℝ))
    have hstep : ∑ k ∈ Finset.range (m + 2), (k : ℝ) * ((k : ℝ) - 1) * bWeight (m + 1) k x =
        ∑ k ∈ Finset.range (m + 2), ((k : ℝ) * ((k - 1 : ℕ) : ℝ)) * bWeight (m + 1) k x := by
      refine Finset.sum_congr rfl fun k _ => ?_
      cases k with
      | zero => simp
      | succ j => push_cast; ring
    rw [hstep, h, moment_fac1]
    push_cast
    ring

lemma moment_fac3 (n : ℕ) (x : ℝ) :
    ∑ k ∈ Finset.range (n + 1),
        (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) * bWeight n k x =
      (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * x ^ 3 := by
  cases n with
  | zero => simp
  | succ m =>
    have h := sum_mul_bWeight_succ m x (fun j => (j : ℝ) * ((j : ℝ) - 1))
    have hstep : ∑ k ∈ Finset.range (m + 2),
          (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) * bWeight (m + 1) k x =
        ∑ k ∈ Finset.range (m + 2),
          ((k : ℝ) * (((k - 1 : ℕ) : ℝ) * (((k - 1 : ℕ) : ℝ) - 1))) * bWeight (m + 1) k x := by
      refine Finset.sum_congr rfl fun k _ => ?_
      cases k with
      | zero => simp
      | succ j => push_cast; ring
    rw [hstep, h, moment_fac2]
    push_cast
    ring

lemma moment_fac4 (n : ℕ) (x : ℝ) :
    ∑ k ∈ Finset.range (n + 1),
        (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) * ((k : ℝ) - 3) * bWeight n k x =
      (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) * x ^ 4 := by
  cases n with
  | zero => simp
  | succ m =>
    have h := sum_mul_bWeight_succ m x (fun j => (j : ℝ) * ((j : ℝ) - 1) * ((j : ℝ) - 2))
    have hstep : ∑ k ∈ Finset.range (m + 2),
          (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) * ((k : ℝ) - 3) * bWeight (m + 1) k x =
        ∑ k ∈ Finset.range (m + 2),
          ((k : ℝ) * (((k - 1 : ℕ) : ℝ) * (((k - 1 : ℕ) : ℝ) - 1) *
            (((k - 1 : ℕ) : ℝ) - 2))) * bWeight (m + 1) k x := by
      refine Finset.sum_congr rfl fun k _ => ?_
      cases k with
      | zero => simp
      | succ j => push_cast; ring
    rw [hstep, h, moment_fac3]
    push_cast
    ring

lemma central_moment1 (n : ℕ) (x : ℝ) :
    ∑ k ∈ Finset.range (n + 1), ((k : ℝ) - (n : ℝ) * x) * bWeight n k x = 0 := by
  have h1 : ∀ k : ℕ, ((k : ℝ) - (n : ℝ) * x) * bWeight n k x =
      (k : ℝ) * bWeight n k x - (n : ℝ) * x * bWeight n k x := fun k => by ring
  simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, moment_fac1, sum_bWeight]
  ring

lemma central_moment2 (n : ℕ) (x : ℝ) :
    ∑ k ∈ Finset.range (n + 1), ((k : ℝ) - (n : ℝ) * x) ^ 2 * bWeight n k x =
      (n : ℝ) * x * (1 - x) := by
  have h1 : ∀ k : ℕ, ((k : ℝ) - (n : ℝ) * x) ^ 2 * bWeight n k x =
      (k : ℝ) * ((k : ℝ) - 1) * bWeight n k x +
      (1 - 2 * (n : ℝ) * x) * ((k : ℝ) * bWeight n k x) +
      ((n : ℝ) * x) ^ 2 * bWeight n k x := fun k => by ring
  simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, moment_fac2, moment_fac1, sum_bWeight]
  ring

lemma central_moment4 (n : ℕ) (x : ℝ) :
    ∑ k ∈ Finset.range (n + 1), ((k : ℝ) - (n : ℝ) * x) ^ 4 * bWeight n k x =
      3 * (n : ℝ) ^ 2 * x ^ 2 * (1 - x) ^ 2 +
      (n : ℝ) * x * (1 - x) * (1 - 6 * x * (1 - x)) := by
  have h1 : ∀ k : ℕ, ((k : ℝ) - (n : ℝ) * x) ^ 4 * bWeight n k x =
      (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) * ((k : ℝ) - 3) * bWeight n k x +
      (6 - 4 * (n : ℝ) * x) *
        ((k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) * bWeight n k x) +
      (7 - 12 * (n : ℝ) * x + 6 * ((n : ℝ) * x) ^ 2) *
        ((k : ℝ) * ((k : ℝ) - 1) * bWeight n k x) +
      (1 - 4 * (n : ℝ) * x + 6 * ((n : ℝ) * x) ^ 2 - 4 * ((n : ℝ) * x) ^ 3) *
        ((k : ℝ) * bWeight n k x) +
      ((n : ℝ) * x) ^ 4 * bWeight n k x := fun k => by ring
  simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum,
    moment_fac4, moment_fac3, moment_fac2, moment_fac1, sum_bWeight]
  ring

lemma scaled_moment1 {n : ℕ} (hn : n ≠ 0) (x : ℝ) :
    ∑ k ∈ Finset.range (n + 1), ((k : ℝ) / (n : ℝ) - x) * bWeight n k x = 0 := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have h : ∀ k : ℕ, ((k : ℝ) / (n : ℝ) - x) * bWeight n k x =
      (1 / (n : ℝ)) * (((k : ℝ) - (n : ℝ) * x) * bWeight n k x) := fun k => by
    field_simp [hn']
  simp_rw [h, ← Finset.mul_sum, central_moment1, mul_zero]

lemma scaled_moment2 {n : ℕ} (hn : n ≠ 0) (x : ℝ) :
    ∑ k ∈ Finset.range (n + 1), ((k : ℝ) / (n : ℝ) - x) ^ 2 * bWeight n k x =
      x * (1 - x) / (n : ℝ) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have h : ∀ k : ℕ, ((k : ℝ) / (n : ℝ) - x) ^ 2 * bWeight n k x =
      (1 / (n : ℝ) ^ 2) * (((k : ℝ) - (n : ℝ) * x) ^ 2 * bWeight n k x) := fun k => by
    field_simp [hn']
  simp_rw [h, ← Finset.mul_sum, central_moment2]
  field_simp [hn']

lemma scaled_moment4_le {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ∈ I) :
    ∑ k ∈ Finset.range (n + 1), ((k : ℝ) / (n : ℝ) - x) ^ 4 * bWeight n k x ≤
      1 / (n : ℝ) ^ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h : ∀ k : ℕ, ((k : ℝ) / (n : ℝ) - x) ^ 4 * bWeight n k x =
      (1 / (n : ℝ) ^ 4) * (((k : ℝ) - (n : ℝ) * x) ^ 4 * bWeight n k x) := fun k => by
    field_simp [hn_pos.ne']
  simp_rw [h, ← Finset.mul_sum, central_moment4]
  set u := x * (1 - x)
  have hu0 : 0 ≤ u := mul_nonneg hx.1 (sub_nonneg.mpr hx.2)
  have hu1 : u ≤ 1 / 4 := by
    have : (x - 1 / 2) ^ 2 ≥ 0 := sq_nonneg _
    dsimp only [u]; linarith
  have hnum : 3 * (n : ℝ) ^ 2 * u ^ 2 + (n : ℝ) * u * (1 - 6 * u) ≤ (n : ℝ) ^ 2 := by
    have hu2 : u ^ 2 ≤ 1 / 16 := by nlinarith
    have h1 : 3 * (n : ℝ) ^ 2 * u ^ 2 ≤ 3 / 16 * (n : ℝ) ^ 2 := by nlinarith [sq_nonneg (n : ℝ)]
    have h2 : (n : ℝ) * u * (1 - 6 * u) ≤ 1 / 4 * (n : ℝ) := by nlinarith
    nlinarith
  have hpow : (0 : ℝ) < (n : ℝ) ^ 4 := by positivity
  have hEq : (1 : ℝ) / (n : ℝ) ^ 4 *
      (3 * (n : ℝ) ^ 2 * x ^ 2 * (1 - x) ^ 2 +
        (n : ℝ) * x * (1 - x) * (1 - 6 * x * (1 - x))) =
      (3 * (n : ℝ) ^ 2 * u ^ 2 + (n : ℝ) * u * (1 - 6 * u)) / (n : ℝ) ^ 4 := by
    simp only [u]; ring
  rw [hEq, div_le_div_iff₀ hpow (by positivity)]
  nlinarith

/-- Proof of `VoronovskajaTypeFormula.voronovskaja_theorem.bernstein_operators`. -/
theorem bernstein_operators_proof
    (f : ℝ → ℝ) (x : ℝ) (hx : x ∈ I)
    (hf : ContDiffOn ℝ 2 f I) :
    let f'' : ℝ := iteratedDerivWithin 2 f I x
    Tendsto (fun (n : ℕ) => (n : ℝ) * (bezierBernstein n 1 f x - f x))
      atTop (𝓝 ((1 / 2) * x * (1 - x) * f'')) := by
  dsimp only
  set f'' : ℝ := iteratedDerivWithin 2 f I x
  -- Handle the endpoints `x = 0` and `x = 1`.
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · simp only [mul_zero, zero_mul]
    refine tendsto_const_nhds.congr fun n => ?_
    rw [bezierBernstein_one_eq]
    have hsum : ∑ k ∈ Finset.range (n + 1), f ((k : ℝ) / (n : ℝ)) * bWeight n k 0 = f 0 := by
      rw [Finset.sum_eq_single 0]
      · simp [bWeight, bernsteinPolynomial.eval_at_0]
      · intro k _ hk0
        simp [bWeight, bernsteinPolynomial.eval_at_0, hk0]
      · intro h0; simp at h0
    rw [hsum, sub_self, mul_zero]
  rcases eq_or_lt_of_le hx.2 with rfl | hx1
  · simp only [sub_self, mul_zero, zero_mul]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    rw [bezierBernstein_one_eq]
    have hsum : ∑ k ∈ Finset.range (n + 1), f ((k : ℝ) / (n : ℝ)) * bWeight n k 1 = f 1 := by
      rw [Finset.sum_eq_single n]
      · simp [bWeight, bernsteinPolynomial.eval_at_1, div_self hn_ne]
      · intro k _ hkn
        simp [bWeight, bernsteinPolynomial.eval_at_1, hkn]
      · intro hn'; simp at hn'
    rw [hsum, sub_self, mul_zero]
  -- Interior case `x ∈ (0, 1)`.
  set f' : ℝ := iteratedDerivWithin 1 f I x
  let r : ℝ → ℝ := fun t => f t - f x - f' * (t - x) - (1 / 2) * f'' * (t - x) ^ 2
  have hI_nhds : I ∈ 𝓝 x := Icc_mem_nhds hx0 hx1
  have hcont_f : ContinuousOn f I := hf.continuousOn
  have huniq_I : UniqueDiffOn ℝ I := uniqueDiffOn_Icc zero_lt_one
  have hcont_f'' : ContinuousOn (iteratedDerivWithin 2 f I) I :=
    hf.continuousOn_iteratedDerivWithin (by norm_num) huniq_I
  have hf_diffAt : DifferentiableAt ℝ f x :=
    (hf.contDiffAt hI_nhds).differentiableAt (by norm_num)
  have hf'_eq : f' = deriv f x := by
    simp only [f', iteratedDerivWithin_one]
    exact derivWithin_of_mem_nhds hI_nhds
  -- Uniform bound on `|r t|` for `t ∈ I`.
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_f
  set C : ℝ := max 0 M + |f x| + |f'| + (1 / 2) * |f''| + 1
  have hC_pos : 0 < C := by
    have : 0 ≤ max 0 M := le_max_left _ _
    positivity
  have hr_bound : ∀ t ∈ I, |r t| ≤ C := by
    intro t ht
    have hft : |f t| ≤ max 0 M := (hM t ht).trans (le_max_right _ _)
    have htx : |t - x| ≤ 1 := by
      rw [abs_le]
      rcases ht with ⟨ht0, ht1⟩
      constructor <;> linarith
    have htx2 : (t - x) ^ 2 ≤ 1 := by
      have : |t - x| ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) htx 2
      simpa [sq_abs] using this
    have htri : |r t| ≤ |f t| + |f x| + |f'| * |t - x| + (1 / 2) * |f''| * (t - x) ^ 2 := by
      dsimp only [r]
      have h1 : |f t - f x - f' * (t - x) - 1 / 2 * f'' * (t - x) ^ 2| ≤
          |f t - f x - f' * (t - x)| + |1 / 2 * f'' * (t - x) ^ 2| := abs_sub _ _
      have h2 : |f t - f x - f' * (t - x)| ≤ |f t - f x| + |f' * (t - x)| := abs_sub _ _
      have h3 : |f t - f x| ≤ |f t| + |f x| := abs_sub _ _
      have h4 : |f' * (t - x)| = |f'| * |t - x| := abs_mul _ _
      have h5 : |1 / 2 * f'' * (t - x) ^ 2| = (1 / 2) * |f''| * (t - x) ^ 2 := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
          abs_of_nonneg (sq_nonneg (t - x))]
      linarith
    have hmul1 : |f'| * |t - x| ≤ |f'| := by nlinarith [abs_nonneg f']
    have hmul2 : (1 / 2) * |f''| * (t - x) ^ 2 ≤ (1 / 2) * |f''| := by nlinarith [abs_nonneg f'']
    dsimp only [C]
    linarith
  -- ε-δ proof of convergence.
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hcw : ContinuousWithinAt (iteratedDerivWithin 2 f I) I x := hcont_f'' x hx
  rw [Metric.continuousWithinAt_iff] at hcw
  obtain ⟨δ, hδ_pos, hδ⟩ := hcw (2 * ε) (by linarith)
  -- Local quadratic bound via Lagrange Taylor remainder.
  have hr_local : ∀ t ∈ I, |t - x| < δ → |r t| ≤ ε * (t - x) ^ 2 := by
    intro t ht htx_lt
    by_cases htx : t = x
    · subst htx
      simp [r]
    · have hsub : Set.uIcc x t ⊆ I := Set.uIcc_subset_Icc hx ht
      have hf_sub : ContDiffOn ℝ (1 + 1 : ℕ) f (Set.uIcc x t) := by
        simpa using hf.mono hsub
      obtain ⟨ξ, hξ_mem, hξ_eq⟩ :=
        taylor_mean_remainder_lagrange_iteratedDeriv (Ne.symm htx) hf_sub
      have hξ_Ioo : ξ ∈ Set.Ioo (0 : ℝ) 1 := by
        rcases hξ_mem with ⟨hmin, hmax⟩
        constructor
        · exact lt_of_le_of_lt (le_min hx.1 ht.1) hmin
        · exact lt_of_lt_of_le hmax (max_le hx.2 ht.2)
      have hξ_I : ξ ∈ I := Set.Ioo_subset_Icc_self hξ_Ioo
      have hξ_nhds : I ∈ 𝓝 ξ := Icc_mem_nhds hξ_Ioo.1 hξ_Ioo.2
      have hξ_dist : |ξ - x| < δ := by
        have hlt_tx : |ξ - x| < |t - x| := by
          rcases hξ_mem with ⟨hmin, hmax⟩
          rcases lt_or_gt_of_ne htx with hlt | hgt
          · rw [min_eq_right hlt.le] at hmin
            rw [max_eq_left hlt.le] at hmax
            rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]; linarith
          · rw [min_eq_left hgt.le] at hmin
            rw [max_eq_right hgt.le] at hmax
            rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]; linarith
        exact hlt_tx.trans htx_lt
      have hξ_f'' : |iteratedDerivWithin 2 f I ξ - f''| < 2 * ε := by
        have := hδ hξ_I (by simpa [Real.dist_eq] using hξ_dist)
        simpa [Real.dist_eq, f''] using this
      have hderiv_ξ : iteratedDeriv 2 f ξ = iteratedDerivWithin 2 f I ξ := by
        rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDerivWithin_eq_iteratedFDerivWithin,
          iteratedFDerivWithin_eq_iteratedFDeriv huniq_I (hf.contDiffAt hξ_nhds) hξ_I]
      have htaylor_eval : taylorWithinEval f 1 (Set.uIcc x t) x t = f x + f' * (t - x) := by
        rw [taylorWithinEval_succ, taylor_within_zero_eval]
        have huniq_u : UniqueDiffWithinAt ℝ (Set.uIcc x t) x :=
          uniqueDiffOn_uIcc (Ne.symm htx) x Set.left_mem_uIcc
        have hdw : iteratedDerivWithin 1 f (Set.uIcc x t) x = f' := by
          rw [iteratedDerivWithin_one, hf'_eq]
          exact hf_diffAt.hasDerivAt.hasDerivWithinAt.derivWithin huniq_u
        simp only [hdw, smul_eq_mul]
        ring
      have hr_eq : r t = (iteratedDerivWithin 2 f I ξ - f'') * (t - x) ^ 2 / 2 := by
        rw [htaylor_eval, hderiv_ξ] at hξ_eq
        simp only [Nat.reduceAdd, Nat.factorial_two, Nat.cast_ofNat] at hξ_eq
        dsimp only [r]
        linarith
      rw [hr_eq, abs_div, abs_mul, abs_of_nonneg (sq_nonneg (t - x)),
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      nlinarith [sq_nonneg (t - x)]
  -- Universal pointwise bound for all `t ∈ I`.
  have hr_all : ∀ t ∈ I, |r t| ≤ ε * (t - x) ^ 2 + (C / δ ^ 4) * (t - x) ^ 4 := by
    intro t ht
    by_cases hlt : |t - x| < δ
    · have h1 := hr_local t ht hlt
      have h2 : 0 ≤ (C / δ ^ 4) * (t - x) ^ 4 := by positivity
      linarith
    · push Not at hlt
      have hpow : δ ^ 4 ≤ (t - x) ^ 4 := by
        have h4 : δ ^ 4 ≤ |t - x| ^ 4 := pow_le_pow_left₀ hδ_pos.le hlt 4
        have habs4 : |t - x| ^ 4 = (t - x) ^ 4 := by
          have : |t - x| ^ 2 = (t - x) ^ 2 := sq_abs _
          calc |t - x| ^ 4 = (|t - x| ^ 2) ^ 2 := by ring
            _ = ((t - x) ^ 2) ^ 2 := by rw [this]
            _ = (t - x) ^ 4 := by ring
        linarith
      have h1 : C ≤ (C / δ ^ 4) * (t - x) ^ 4 := by
        have hdiv : C = (C / δ ^ 4) * δ ^ 4 := by field_simp [hδ_pos.ne']
        calc C = (C / δ ^ 4) * δ ^ 4 := hdiv
          _ ≤ (C / δ ^ 4) * (t - x) ^ 4 := mul_le_mul_of_nonneg_left hpow (by positivity)
      have h2 : 0 ≤ ε * (t - x) ^ 2 := by positivity
      linarith [hr_bound t ht]
  -- Choose `N` large enough so `(C / δ^4) / N < ε / 2`.
  obtain ⟨N0, hN0⟩ := exists_nat_gt ((2 * C) / (ε * δ ^ 4))
  refine ⟨max 1 N0, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hnN0 : N0 ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hdiff_eq : (n : ℝ) * (bezierBernstein n 1 f x - f x) - (1 / 2) * x * (1 - x) * f'' =
      (n : ℝ) * ∑ k ∈ Finset.range (n + 1), r ((k : ℝ) / (n : ℝ)) * bWeight n k x := by
    rw [bezierBernstein_one_eq]
    have hdecomp : ∀ k : ℕ, r ((k : ℝ) / (n : ℝ)) * bWeight n k x =
        f ((k : ℝ) / (n : ℝ)) * bWeight n k x -
        f x * bWeight n k x -
        f' * (((k : ℝ) / (n : ℝ) - x) * bWeight n k x) -
        (1 / 2) * f'' * (((k : ℝ) / (n : ℝ) - x) ^ 2 * bWeight n k x) := fun k => by
      dsimp only [r]; ring
    simp_rw [hdecomp, Finset.sum_sub_distrib, ← Finset.mul_sum,
      sum_bWeight, scaled_moment1 (by omega : n ≠ 0), scaled_moment2 (by omega : n ≠ 0)]
    field_simp [hn_pos.ne']
    ring
  rw [Real.dist_eq, hdiff_eq, abs_mul, abs_of_pos hn_pos]
  have hsum_le : |∑ k ∈ Finset.range (n + 1), r ((k : ℝ) / (n : ℝ)) * bWeight n k x| ≤
      ∑ k ∈ Finset.range (n + 1),
        (ε * ((k : ℝ) / (n : ℝ) - x) ^ 2 + (C / δ ^ 4) * ((k : ℝ) / (n : ℝ) - x) ^ 4) *
          bWeight n k x := by
    calc |∑ k ∈ Finset.range (n + 1), r ((k : ℝ) / (n : ℝ)) * bWeight n k x|
        ≤ ∑ k ∈ Finset.range (n + 1), |r ((k : ℝ) / (n : ℝ)) * bWeight n k x| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range (n + 1),
            (ε * ((k : ℝ) / (n : ℝ) - x) ^ 2 + (C / δ ^ 4) * ((k : ℝ) / (n : ℝ) - x) ^ 4) *
              bWeight n k x := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have hkn_mem : (k : ℝ) / (n : ℝ) ∈ I := by
            constructor
            · positivity
            · rw [div_le_one hn_pos]
              exact_mod_cast hkn
          have hw : 0 ≤ bWeight n k x := bWeight_nonneg hx
          rw [abs_mul, abs_of_nonneg hw]
          exact mul_le_mul_of_nonneg_right (hr_all _ hkn_mem) hw
  have hsplit : ∑ k ∈ Finset.range (n + 1),
        (ε * ((k : ℝ) / (n : ℝ) - x) ^ 2 + (C / δ ^ 4) * ((k : ℝ) / (n : ℝ) - x) ^ 4) *
          bWeight n k x =
      ε * (x * (1 - x) / (n : ℝ)) +
      (C / δ ^ 4) * ∑ k ∈ Finset.range (n + 1),
        ((k : ℝ) / (n : ℝ) - x) ^ 4 * bWeight n k x := by
    have hterm : ∀ k : ℕ,
        (ε * ((k : ℝ) / (n : ℝ) - x) ^ 2 + (C / δ ^ 4) * ((k : ℝ) / (n : ℝ) - x) ^ 4) *
          bWeight n k x =
        ε * (((k : ℝ) / (n : ℝ) - x) ^ 2 * bWeight n k x) +
        (C / δ ^ 4) * (((k : ℝ) / (n : ℝ) - x) ^ 4 * bWeight n k x) := fun k => by ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum,
      scaled_moment2 (by omega : n ≠ 0)]
  have h4 := scaled_moment4_le hn1 hx
  have hux : x * (1 - x) ≤ 1 / 4 := by
    have : (x - 1 / 2) ^ 2 ≥ 0 := sq_nonneg _
    linarith
  have htail_lt : (C / δ ^ 4) / (n : ℝ) < ε / 2 := by
    have hn_gt : (2 * C) / (ε * δ ^ 4) < (n : ℝ) :=
      lt_of_lt_of_le hN0 (by exact_mod_cast hnN0)
    rw [div_lt_iff₀ (by positivity)] at hn_gt
    rw [div_lt_iff₀ hn_pos]
    have hmul : C / δ ^ 4 < (ε / 2) * (n : ℝ) := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    exact hmul
  have hfinal : (n : ℝ) * |∑ k ∈ Finset.range (n + 1), r ((k : ℝ) / (n : ℝ)) * bWeight n k x| ≤
      ε * (x * (1 - x)) + (C / δ ^ 4) / (n : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left (hsum_le.trans_eq hsplit) hn_pos.le
    have h2 : (n : ℝ) * (ε * (x * (1 - x) / (n : ℝ)) +
        (C / δ ^ 4) * ∑ k ∈ Finset.range (n + 1),
          ((k : ℝ) / (n : ℝ) - x) ^ 4 * bWeight n k x) ≤
        (n : ℝ) * (ε * (x * (1 - x) / (n : ℝ)) + (C / δ ^ 4) * (1 / (n : ℝ) ^ 2)) := by
      gcongr
    have h3 : (n : ℝ) * (ε * (x * (1 - x) / (n : ℝ)) + (C / δ ^ 4) * (1 / (n : ℝ) ^ 2)) =
        ε * (x * (1 - x)) + (C / δ ^ 4) / (n : ℝ) := by
      field_simp [hn_pos.ne']
    linarith
  nlinarith

end VoronovskajaBernstein
