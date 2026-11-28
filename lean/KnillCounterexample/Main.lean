import KnillCounterexample.Charpoly
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Refutation of Oliver Knill's Question 10.2 (B) (Spectral-Radius Uniqueness & `g^n`-Positivity)

Using the exact characteristic polynomial factorization
  `L24.charpoly = (X^2 - X - 1)^3 * Q_triv * Q_rot^2`
proved in `KnillCounterexample.Charpoly`, we establish in the Lean 4 kernel
(without `sorry`, `native_decide`, or non-standard axioms):

1. **Exact real-root localization:**
   - `polyPhi_R` has no roots in `[-1/4, 1/4]`.
   - `Q_triv_R` has no roots in `[-1/4, 10/41]`.
   - `Q_rot_R` has a unique simple root `lamStar ∈ (1/10, 10/41)` in `[-1/4, 1/4]`.
2. **Exact multiplicity 2 and strict spectral-radius dominance (`g24_spectral_radius_mult_two`):**
   Setting `muStar := lamStar⁻¹ > 41/10 > 4`, every eigenvalue `μ` of the real symmetric
   Green's matrix `g24_R = L24_R⁻¹` satisfies `|μ| ≤ muStar`, with equality `|μ| = muStar`
   if and only if `μ = muStar`, and `muStar` occurs with **exact multiplicity 2**
   (and in sorted order `eigenvalues₀ 0 = eigenvalues₀ 1 = muStar`, while every other
   eigenvalue has modulus `< 41/10 < muStar`).
3. **General Perron–Frobenius obstruction & refutation of `g^n`-positivity similarity:**
   For any real Hermitian matrix `G` whose spectral radius `μ > 0` occurs as a positive
   eigenvalue of multiplicity `≥ 2`, `P⁻¹ * G ^ n * P` is NOT entrywise positive for any
   `n ≥ 1` and invertible `P`. Applied to `g24_R`, this yields `g24_pow_not_similar_to_positive`.
-/

namespace KnillCounterexample

open Matrix Polynomial Unitary

/-! ### Real lifts of `L24`, `g24`, and the factor polynomials -/

noncomputable def L24_R : Matrix (Fin 24) (Fin 24) ℝ := L24.map (Int.castRingHom ℝ)
noncomputable def g24_R : Matrix (Fin 24) (Fin 24) ℝ := g24.map (Int.castRingHom ℝ)

noncomputable def polyPhi_R : ℝ[X] := polyPhi.map (Int.castRingHom ℝ)
noncomputable def Q_triv_R : ℝ[X] := Q_triv.map (Int.castRingHom ℝ)
noncomputable def Q_rot_R : ℝ[X] := Q_rot.map (Int.castRingHom ℝ)

theorem L24_R_isHermitian : L24_R.IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, L24_R, Matrix.map_apply]
  exact congrArg (Int.castRingHom ℝ) (congrFun (congrFun L24_symm i) j)

theorem g24_R_isHermitian : g24_R.IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, g24_R, Matrix.map_apply]
  exact congrArg (Int.castRingHom ℝ) (congrFun (congrFun g24_symm i) j)

theorem L24_R_mul_g24_R : L24_R * g24_R = 1 := by
  rw [L24_R, g24_R, ← Matrix.map_mul, L24_mul_g24,
    Matrix.map_one (Int.castRingHom ℝ) (map_zero _) (map_one _)]

theorem g24_R_mul_L24_R : g24_R * L24_R = 1 := by
  rw [L24_R, g24_R, ← Matrix.map_mul, g24_mul_L24,
    Matrix.map_one (Int.castRingHom ℝ) (map_zero _) (map_one _)]

theorem L24_R_charpoly : L24_R.charpoly = polyPhi_R ^ 3 * Q_triv_R * Q_rot_R ^ 2 := by
  rw [L24_R, charpoly_L24_R]
  simp only [polyPhi_R, Q_triv_R, Q_rot_R, Polynomial.map_mul, Polynomial.map_pow]

/-! ### Explicit evaluation formulas -/

lemma polyPhi_R_eval (x : ℝ) : polyPhi_R.eval x = x ^ 2 - x - 1 := by
  simp [polyPhi_R, polyPhi]

lemma Q_triv_R_eval (x : ℝ) :
    Q_triv_R.eval x = x ^ 6 - 7 * x ^ 5 - 5 * x ^ 4 + 22 * x ^ 3 + 15 * x ^ 2 - x - 1 := by
  simp [Q_triv_R, Q_triv]

lemma Q_rot_R_eval (x : ℝ) :
    Q_rot_R.eval x = x ^ 6 - 7 * x ^ 5 + x ^ 4 + 25 * x ^ 3 + 15 * x ^ 2 - x - 1 := by
  simp [Q_rot_R, Q_rot]

lemma Q_rot_R_eq :
    Q_rot_R = X ^ 6 - 7 * X ^ 5 + X ^ 4 + 25 * X ^ 3 + 15 * X ^ 2 - X - 1 := by
  simp [Q_rot_R, Q_rot]

lemma Q_rot_R_deriv_eval (x : ℝ) :
    Q_rot_R.derivative.eval x = 6 * x ^ 5 - 35 * x ^ 4 + 4 * x ^ 3 + 75 * x ^ 2 + 30 * x - 1 := by
  rw [Q_rot_R_eq]
  simp only [derivative_sub, derivative_add, derivative_mul, derivative_pow, derivative_X,
    derivative_one, derivative_ofNat, Nat.cast_ofNat, eval_sub, eval_add, eval_mul, eval_pow,
    eval_X, eval_one, eval_ofNat, eval_C, eval_zero]
  ring

/-! ### Purely algebraic root localization on `[-1/4, 1/4]` -/

lemma polyPhi_R_neg_on_quarter {x : ℝ} (hx1 : -1 / 4 ≤ x) (hx2 : x ≤ 1 / 4) :
    polyPhi_R.eval x < 0 := by
  rw [polyPhi_R_eval]
  nlinarith [sq_nonneg x]

lemma Q_rot_R_neg_on_neg_quarter {x : ℝ} (hx1 : -1 / 4 ≤ x) (hx2 : x ≤ 0) :
    Q_rot_R.eval x < 0 := by
  rw [Q_rot_R_eval]
  set y : ℝ := -x
  have hy0 : 0 ≤ y := by linarith
  have hy1 : y ≤ 1 / 4 := by linarith
  have hy2 : y ^ 2 ≤ 1 / 16 := by nlinarith
  have hy3 : y ^ 3 ≤ 1 / 64 := by nlinarith
  have hy4 : y ^ 4 ≤ 1 / 256 := by nlinarith
  have hy5 : y ^ 5 ≤ 1 / 1024 := by nlinarith
  have hy6 : y ^ 6 ≤ 1 / 4096 := by nlinarith
  have hbase : 5 / 32 ≤ 1 - y - 15 * y ^ 2 + 25 * y ^ 3 := by
    have hfac : 1 - y - 15 * y ^ 2 + 25 * y ^ 3 =
        5 / 32 + (1 / 4 - y) * (27 / 8 + 19 / 2 * y - 22 * y ^ 2) + 3 * y ^ 3 := by ring
    have hpos1 : 0 ≤ 1 / 4 - y := by linarith
    have hpos2 : 0 ≤ 27 / 8 + 19 / 2 * y - 22 * y ^ 2 := by nlinarith
    have hpos3 : 0 ≤ 3 * y ^ 3 := by positivity
    nlinarith
  have hrewrite :
      x ^ 6 - 7 * x ^ 5 + x ^ 4 + 25 * x ^ 3 + 15 * x ^ 2 - x - 1 =
      (y ^ 6 + 7 * y ^ 5 + y ^ 4) - (1 - y - 15 * y ^ 2 + 25 * y ^ 3) := by
    dsimp [y]; ring
  linarith

lemma Q_triv_R_neg_on_neg_quarter {x : ℝ} (hx1 : -1 / 4 ≤ x) (hx2 : x ≤ 0) :
    Q_triv_R.eval x < 0 := by
  rw [Q_triv_R_eval]
  set y : ℝ := -x
  have hy0 : 0 ≤ y := by linarith
  have hy1 : y ≤ 1 / 4 := by linarith
  have hy2 : y ^ 2 ≤ 1 / 16 := by nlinarith
  have hbase : 5 / 32 ≤ 1 - y - 15 * y ^ 2 + 22 * y ^ 3 := by
    have hfac : 1 - y - 15 * y ^ 2 + 22 * y ^ 3 =
        5 / 32 + (1 / 4 - y) * (27 / 8 + 19 / 2 * y - 22 * y ^ 2) := by ring
    have hpos1 : 0 ≤ 1 / 4 - y := by linarith
    have hpos2 : 0 ≤ 27 / 8 + 19 / 2 * y - 22 * y ^ 2 := by nlinarith
    nlinarith
  have htail : 0 ≤ y ^ 4 * (5 - 7 * y - y ^ 2) := by
    have h1 : 0 ≤ y ^ 4 := by positivity
    have h2 : 0 ≤ 5 - 7 * y - y ^ 2 := by nlinarith
    exact mul_nonneg h1 h2
  have hrewrite :
      x ^ 6 - 7 * x ^ 5 - 5 * x ^ 4 + 22 * x ^ 3 + 15 * x ^ 2 - x - 1 =
      -(1 - y - 15 * y ^ 2 + 22 * y ^ 3) - y ^ 4 * (5 - 7 * y - y ^ 2) := by
    dsimp [y]; ring
  linarith

lemma Q_rot_R_neg_on_small_pos {x : ℝ} (hx1 : 0 ≤ x) (hx2 : x ≤ 1 / 10) :
    Q_rot_R.eval x < 0 := by
  rw [Q_rot_R_eval]
  have hx2' : x ^ 2 ≤ 1 / 100 := by nlinarith
  have hx3' : x ^ 3 ≤ 1 / 1000 := by nlinarith
  have hx4' : x ^ 4 ≤ 1 / 10000 := by nlinarith
  have hx5' : 0 ≤ x ^ 5 := by positivity
  have hx6' : x ^ 6 ≤ 1 / 1000000 := by nlinarith
  linarith

lemma Q_triv_R_neg_on_small_pos {x : ℝ} (hx1 : 0 ≤ x) (hx2 : x ≤ 1 / 10) :
    Q_triv_R.eval x < 0 := by
  have h1 := Q_rot_R_neg_on_small_pos hx1 hx2
  rw [Q_rot_R_eval] at h1
  rw [Q_triv_R_eval]
  have hdiff : 0 ≤ 3 * x ^ 3 * (2 * x + 1) := by positivity
  linarith

lemma Q_rot_R_strictMono_on {a b : ℝ} (ha : 1 / 10 ≤ a) (hab : a < b) (hb : b ≤ 1 / 4) :
    Q_rot_R.eval a < Q_rot_R.eval b := by
  rw [Q_rot_R_eval, Q_rot_R_eval]
  have ha0 : 0 ≤ a := by linarith
  have hb0 : 0 ≤ b := by linarith
  have ha1 : a ≤ 1 / 4 := by linarith
  have hpow4 : b ^ 4 + b ^ 3 * a + b ^ 2 * a ^ 2 + b * a ^ 3 + a ^ 4 ≤ 5 / 256 := by
    have h4a : a ^ 4 ≤ 1 / 256 := by
      have : a ^ 2 ≤ 1 / 16 := by nlinarith
      nlinarith
    have h4b : b ^ 4 ≤ 1 / 256 := by
      have : b ^ 2 ≤ 1 / 16 := by nlinarith
      nlinarith
    have hb3a : b ^ 3 * a ≤ 1 / 256 := by
      have : b ^ 2 ≤ 1 / 16 := by nlinarith
      have : b * a ≤ 1 / 16 := by nlinarith
      nlinarith
    have hb2a2 : b ^ 2 * a ^ 2 ≤ 1 / 256 := by
      have : b ^ 2 ≤ 1 / 16 := by nlinarith
      have : a ^ 2 ≤ 1 / 16 := by nlinarith
      nlinarith
    have hba3 : b * a ^ 3 ≤ 1 / 256 := by
      have : a ^ 2 ≤ 1 / 16 := by nlinarith
      have : b * a ≤ 1 / 16 := by nlinarith
      nlinarith
    linarith
  have hnonneg :
      0 ≤ (b ^ 5 + b ^ 4 * a + b ^ 3 * a ^ 2 + b ^ 2 * a ^ 3 + b * a ^ 4 + a ^ 5) +
          (b ^ 3 + b ^ 2 * a + b * a ^ 2 + a ^ 3) +
          25 * (b ^ 2 + a * b + a ^ 2) := by
    positivity
  have hslope :
      0 < (b ^ 5 + b ^ 4 * a + b ^ 3 * a ^ 2 + b ^ 2 * a ^ 3 + b * a ^ 4 + a ^ 5) -
          7 * (b ^ 4 + b ^ 3 * a + b ^ 2 * a ^ 2 + b * a ^ 3 + a ^ 4) +
          (b ^ 3 + b ^ 2 * a + b * a ^ 2 + a ^ 3) +
          25 * (b ^ 2 + a * b + a ^ 2) +
          15 * (b + a) - 1 := by
    linarith
  have hfac :
      (b ^ 6 - 7 * b ^ 5 + b ^ 4 + 25 * b ^ 3 + 15 * b ^ 2 - b - 1) -
      (a ^ 6 - 7 * a ^ 5 + a ^ 4 + 25 * a ^ 3 + 15 * a ^ 2 - a - 1) =
      (b - a) *
        ((b ^ 5 + b ^ 4 * a + b ^ 3 * a ^ 2 + b ^ 2 * a ^ 3 + b * a ^ 4 + a ^ 5) -
         7 * (b ^ 4 + b ^ 3 * a + b ^ 2 * a ^ 2 + b * a ^ 3 + a ^ 4) +
         (b ^ 3 + b ^ 2 * a + b * a ^ 2 + a ^ 3) +
         25 * (b ^ 2 + a * b + a ^ 2) +
         15 * (b + a) - 1) := by ring
  have hpos : 0 < (b - a) *
      ((b ^ 5 + b ^ 4 * a + b ^ 3 * a ^ 2 + b ^ 2 * a ^ 3 + b * a ^ 4 + a ^ 5) -
       7 * (b ^ 4 + b ^ 3 * a + b ^ 2 * a ^ 2 + b * a ^ 3 + a ^ 4) +
       (b ^ 3 + b ^ 2 * a + b * a ^ 2 + a ^ 3) +
       25 * (b ^ 2 + a * b + a ^ 2) +
       15 * (b + a) - 1) := mul_pos (sub_pos.mpr hab) hslope
  linarith

lemma Q_triv_R_strictMono_on {a b : ℝ} (ha : 1 / 10 ≤ a) (hab : a < b) (hb : b ≤ 1 / 4) :
    Q_triv_R.eval a < Q_triv_R.eval b := by
  rw [Q_triv_R_eval, Q_triv_R_eval]
  have ha0 : 0 ≤ a := by linarith
  have hb0 : 0 ≤ b := by linarith
  have ha1 : a ≤ 1 / 4 := by linarith
  have hpow4 : b ^ 4 + b ^ 3 * a + b ^ 2 * a ^ 2 + b * a ^ 3 + a ^ 4 ≤ 5 / 256 := by
    have h4a : a ^ 4 ≤ 1 / 256 := by
      have : a ^ 2 ≤ 1 / 16 := by nlinarith
      nlinarith
    have h4b : b ^ 4 ≤ 1 / 256 := by
      have : b ^ 2 ≤ 1 / 16 := by nlinarith
      nlinarith
    have hb3a : b ^ 3 * a ≤ 1 / 256 := by
      have : b ^ 2 ≤ 1 / 16 := by nlinarith
      have : b * a ≤ 1 / 16 := by nlinarith
      nlinarith
    have hb2a2 : b ^ 2 * a ^ 2 ≤ 1 / 256 := by
      have : b ^ 2 ≤ 1 / 16 := by nlinarith
      have : a ^ 2 ≤ 1 / 16 := by nlinarith
      nlinarith
    have hba3 : b * a ^ 3 ≤ 1 / 256 := by
      have : a ^ 2 ≤ 1 / 16 := by nlinarith
      have : b * a ≤ 1 / 16 := by nlinarith
      nlinarith
    linarith
  have hpow3 : b ^ 3 + b ^ 2 * a + b * a ^ 2 + a ^ 3 ≤ 4 / 64 := by
    have : a ^ 2 ≤ 1 / 16 := by nlinarith
    have : b ^ 2 ≤ 1 / 16 := by nlinarith
    have : a ^ 3 ≤ 1 / 64 := by nlinarith
    have : b ^ 3 ≤ 1 / 64 := by nlinarith
    have : b ^ 2 * a ≤ 1 / 64 := by nlinarith
    have : b * a ^ 2 ≤ 1 / 64 := by nlinarith
    linarith
  have hnonneg :
      0 ≤ (b ^ 5 + b ^ 4 * a + b ^ 3 * a ^ 2 + b ^ 2 * a ^ 3 + b * a ^ 4 + a ^ 5) +
          22 * (b ^ 2 + a * b + a ^ 2) := by
    positivity
  have hslope :
      0 < (b ^ 5 + b ^ 4 * a + b ^ 3 * a ^ 2 + b ^ 2 * a ^ 3 + b * a ^ 4 + a ^ 5) -
          7 * (b ^ 4 + b ^ 3 * a + b ^ 2 * a ^ 2 + b * a ^ 3 + a ^ 4) -
          5 * (b ^ 3 + b ^ 2 * a + b * a ^ 2 + a ^ 3) +
          22 * (b ^ 2 + a * b + a ^ 2) +
          15 * (b + a) - 1 := by
    linarith
  have hfac :
      (b ^ 6 - 7 * b ^ 5 - 5 * b ^ 4 + 22 * b ^ 3 + 15 * b ^ 2 - b - 1) -
      (a ^ 6 - 7 * a ^ 5 - 5 * a ^ 4 + 22 * a ^ 3 + 15 * a ^ 2 - a - 1) =
      (b - a) *
        ((b ^ 5 + b ^ 4 * a + b ^ 3 * a ^ 2 + b ^ 2 * a ^ 3 + b * a ^ 4 + a ^ 5) -
         7 * (b ^ 4 + b ^ 3 * a + b ^ 2 * a ^ 2 + b * a ^ 3 + a ^ 4) -
         5 * (b ^ 3 + b ^ 2 * a + b * a ^ 2 + a ^ 3) +
         22 * (b ^ 2 + a * b + a ^ 2) +
         15 * (b + a) - 1) := by ring
  have hpos : 0 < (b - a) *
      ((b ^ 5 + b ^ 4 * a + b ^ 3 * a ^ 2 + b ^ 2 * a ^ 3 + b * a ^ 4 + a ^ 5) -
       7 * (b ^ 4 + b ^ 3 * a + b ^ 2 * a ^ 2 + b * a ^ 3 + a ^ 4) -
       5 * (b ^ 3 + b ^ 2 * a + b * a ^ 2 + a ^ 3) +
       22 * (b ^ 2 + a * b + a ^ 2) +
       15 * (b + a) - 1) := mul_pos (sub_pos.mpr hab) hslope
  linarith

lemma Q_triv_R_eval_sep : Q_triv_R.eval (10 / 41 : ℝ) < 0 := by
  rw [Q_triv_R_eval]; norm_num

lemma Q_rot_R_eval_sep : 0 < Q_rot_R.eval (10 / 41 : ℝ) := by
  rw [Q_rot_R_eval]; norm_num

lemma Q_rot_R_eval_tenth : Q_rot_R.eval (1 / 10 : ℝ) < 0 := by
  rw [Q_rot_R_eval]; norm_num

lemma Q_triv_R_neg_on_sep {x : ℝ} (hx1 : -1 / 4 ≤ x) (hx2 : x ≤ 10 / 41) :
    Q_triv_R.eval x < 0 := by
  by_cases h0 : x ≤ 0
  · exact Q_triv_R_neg_on_neg_quarter hx1 h0
  · push Not at h0
    by_cases h1 : x ≤ 1 / 10
    · exact Q_triv_R_neg_on_small_pos h0.le h1
    · push Not at h1
      rcases lt_or_eq_of_le hx2 with hlt | rfl
      · exact (Q_triv_R_strictMono_on h1.le hlt (by norm_num)).trans Q_triv_R_eval_sep
      · exact Q_triv_R_eval_sep

/-! ### Existence, uniqueness, and exact multiplicity of `lamStar` and `muStar` -/

theorem exists_lamStar :
    ∃ r : ℝ, 1 / 10 < r ∧ r < 10 / 41 ∧ Q_rot_R.eval r = 0 := by
  have hcont : ContinuousOn (fun x : ℝ => Q_rot_R.eval x) (Set.Icc (1 / 10 : ℝ) (10 / 41)) := by
    have hfun : (fun x : ℝ => Q_rot_R.eval x) =
        fun x => x ^ 6 - 7 * x ^ 5 + x ^ 4 + 25 * x ^ 3 + 15 * x ^ 2 - x - 1 := by
      funext x; exact Q_rot_R_eval x
    rw [hfun]
    fun_prop
  have h0mem : (0 : ℝ) ∈ Set.Icc (Q_rot_R.eval (1 / 10)) (Q_rot_R.eval (10 / 41)) :=
    ⟨Q_rot_R_eval_tenth.le, Q_rot_R_eval_sep.le⟩
  obtain ⟨r, ⟨hr1, hr2⟩, hr0⟩ :=
    intermediate_value_Icc (by norm_num : (1 / 10 : ℝ) ≤ 10 / 41) hcont h0mem
  have hne1 : r ≠ 1 / 10 := by
    intro h; subst h; linarith [Q_rot_R_eval_tenth]
  have hne2 : r ≠ 10 / 41 := by
    intro h; subst h; linarith [Q_rot_R_eval_sep]
  exact ⟨r, lt_of_le_of_ne hr1 hne1.symm, lt_of_le_of_ne hr2 hne2, hr0⟩

/-- The unique smallest-modulus eigenvalue `λ_* ≈ 0.2430732232` of `L24`. -/
noncomputable def lamStar : ℝ := Classical.choose exists_lamStar

theorem lamStar_gt_tenth : (1 / 10 : ℝ) < lamStar :=
  (Classical.choose_spec exists_lamStar).1

theorem lamStar_lt_sep : lamStar < 10 / 41 :=
  (Classical.choose_spec exists_lamStar).2.1

theorem Q_rot_R_eval_lamStar : Q_rot_R.eval lamStar = 0 :=
  (Classical.choose_spec exists_lamStar).2.2

theorem lamStar_pos : 0 < lamStar := by linarith [lamStar_gt_tenth]

/-- The dominant eigenvalue `μ_* = λ_*⁻¹ ≈ 4.1139866695 > 41/10` of `g24 = L24⁻¹`. -/
noncomputable def muStar : ℝ := lamStar⁻¹

theorem muStar_gt_sep : (41 / 10 : ℝ) < muStar := by
  rw [muStar, show (41 / 10 : ℝ) = (10 / 41 : ℝ)⁻¹ by norm_num]
  exact inv_strictAnti₀ lamStar_pos lamStar_lt_sep

theorem muStar_pos : 0 < muStar := by linarith [muStar_gt_sep]

theorem Q_rot_R_unique_root {x : ℝ} (hx1 : -1 / 4 ≤ x) (hx2 : x ≤ 1 / 4)
    (h0 : Q_rot_R.eval x = 0) : x = lamStar := by
  have hxgt : 1 / 10 < x := by
    by_contra hle
    push Not at hle
    by_cases hneg : x ≤ 0
    · linarith [Q_rot_R_neg_on_neg_quarter hx1 hneg]
    · push Not at hneg
      linarith [Q_rot_R_neg_on_small_pos hneg.le hle]
  rcases lt_trichotomy x lamStar with hlt | heq | hgt
  · have := Q_rot_R_strictMono_on hxgt.le hlt (by linarith [lamStar_lt_sep])
    linarith [Q_rot_R_eval_lamStar]
  · exact heq
  · have := Q_rot_R_strictMono_on lamStar_gt_tenth.le hgt hx2
    linarith [Q_rot_R_eval_lamStar]

theorem Q_rot_R_deriv_lamStar_pos : 0 < Q_rot_R.derivative.eval lamStar := by
  rw [Q_rot_R_deriv_eval]
  have h1 : (1 / 10 : ℝ) < lamStar := lamStar_gt_tenth
  have h2 : lamStar < 1 / 4 := by linarith [lamStar_lt_sep]
  have h0 : 0 ≤ lamStar := by linarith
  have h4 : lamStar ^ 4 ≤ 1 / 256 := by
    have : lamStar ^ 2 ≤ 1 / 16 := by nlinarith
    nlinarith
  have hpos : 0 ≤ 6 * lamStar ^ 5 + 4 * lamStar ^ 3 + 75 * lamStar ^ 2 := by positivity
  linarith

theorem Q_rot_R_ne_zero : Q_rot_R ≠ 0 := by
  intro h
  have := congrArg (Polynomial.eval (0 : ℝ)) h
  rw [Q_rot_R_eval] at this
  norm_num at this

theorem Q_triv_R_ne_zero : Q_triv_R ≠ 0 := by
  intro h
  have := congrArg (Polynomial.eval (0 : ℝ)) h
  rw [Q_triv_R_eval] at this
  norm_num at this

theorem polyPhi_R_ne_zero : polyPhi_R ≠ 0 := by
  intro h
  have := congrArg (Polynomial.eval (0 : ℝ)) h
  rw [polyPhi_R_eval] at this
  norm_num at this

theorem Q_rot_R_rootMult_lamStar : Q_rot_R.rootMultiplicity lamStar = 1 := by
  have hpos : 0 < Q_rot_R.rootMultiplicity lamStar :=
    (Polynomial.rootMultiplicity_pos Q_rot_R_ne_zero).mpr Q_rot_R_eval_lamStar
  have hle1 : Q_rot_R.rootMultiplicity lamStar ≤ 1 := by
    by_contra hgt
    push Not at hgt
    have hdvd : (X - C lamStar) ^ 2 ∣ Q_rot_R :=
      dvd_trans (pow_dvd_pow (X - C lamStar) (by omega))
        (Polynomial.pow_rootMultiplicity_dvd Q_rot_R lamStar)
    rcases hdvd with ⟨S, hS⟩
    have hderiv := congrArg Polynomial.derivative hS
    have hval := congrArg (Polynomial.eval lamStar) hderiv
    simp only [derivative_mul, derivative_pow, derivative_sub, derivative_X, derivative_C,
      sub_zero, mul_one, Nat.cast_ofNat, eval_add, eval_mul, eval_pow, eval_sub, eval_X,
      eval_C, sub_self] at hval
    norm_num at hval
    linarith [Q_rot_R_deriv_lamStar_pos]
  omega

theorem L24_R_charpoly_rootMult_lamStar :
    L24_R.charpoly.rootMultiplicity lamStar = 2 := by
  rw [L24_R_charpoly]
  have hphi0 : polyPhi_R.rootMultiplicity lamStar = 0 :=
    Polynomial.rootMultiplicity_eq_zero
      (ne_of_lt (polyPhi_R_neg_on_quarter (by linarith [lamStar_gt_tenth]) (by linarith [lamStar_lt_sep])))
  have htriv0 : Q_triv_R.rootMultiplicity lamStar = 0 :=
    Polynomial.rootMultiplicity_eq_zero
      (ne_of_lt (Q_triv_R_neg_on_sep (by linarith [lamStar_gt_tenth]) lamStar_lt_sep.le))
  have hne_all : polyPhi_R ^ 3 * Q_triv_R * Q_rot_R ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 3 polyPhi_R_ne_zero) Q_triv_R_ne_zero)
      (pow_ne_zero 2 Q_rot_R_ne_zero)
  have hne1 : polyPhi_R ^ 3 * Q_triv_R ≠ 0 :=
    mul_ne_zero (pow_ne_zero 3 polyPhi_R_ne_zero) Q_triv_R_ne_zero
  have hphi3 : (polyPhi_R ^ 3).rootMultiplicity lamStar = 0 := by
    rw [show polyPhi_R ^ 3 = polyPhi_R * (polyPhi_R * polyPhi_R) by ring,
      Polynomial.rootMultiplicity_mul (mul_ne_zero polyPhi_R_ne_zero (mul_ne_zero polyPhi_R_ne_zero polyPhi_R_ne_zero)),
      Polynomial.rootMultiplicity_mul (mul_ne_zero polyPhi_R_ne_zero polyPhi_R_ne_zero),
      hphi0]
  have hrot2 : (Q_rot_R ^ 2).rootMultiplicity lamStar = 2 := by
    rw [sq, Polynomial.rootMultiplicity_mul (mul_ne_zero Q_rot_R_ne_zero Q_rot_R_ne_zero),
      Q_rot_R_rootMult_lamStar]
  rw [Polynomial.rootMultiplicity_mul hne_all, Polynomial.rootMultiplicity_mul hne1,
    hphi3, htriv0, hrot2]

theorem L24_R_charpoly_root_le_sep {x : ℝ} (hroot : L24_R.charpoly.IsRoot x)
    (hx : |x| ≤ 10 / 41) : x = lamStar := by
  rw [abs_le] at hx
  rw [Polynomial.IsRoot.def, L24_R_charpoly, eval_mul, eval_mul, eval_pow, eval_pow] at hroot
  have hphi : polyPhi_R.eval x ≠ 0 :=
    ne_of_lt (polyPhi_R_neg_on_quarter (by linarith) (by linarith))
  have htriv : Q_triv_R.eval x ≠ 0 :=
    ne_of_lt (Q_triv_R_neg_on_sep (by linarith) hx.2)
  have hq : Q_rot_R.eval x = 0 := by
    rcases mul_eq_zero.mp hroot with h1 | h2
    · rcases mul_eq_zero.mp h1 with h1a | h1b
      · exact absurd (eq_zero_of_pow_eq_zero h1a) hphi
      · exact absurd h1b htriv
    · exact eq_zero_of_pow_eq_zero h2
  exact Q_rot_R_unique_root (by linarith) (by linarith) hq

/-! ### Spectral correspondence between `L24_R` and `g24_R = L24_R⁻¹` -/

theorem L24_R_eigenvalues_ne_zero (i : Fin 24) :
    L24_R_isHermitian.eigenvalues i ≠ 0 := by
  intro h0
  have hroot : L24_R.charpoly.IsRoot (L24_R_isHermitian.eigenvalues i) := by
    rw [L24_R_isHermitian.charpoly_eq, Polynomial.IsRoot.def, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  rw [h0] at hroot
  have heq := L24_R_charpoly_root_le_sep hroot (by norm_num)
  linarith [lamStar_pos]

/-- Exact multiset identity: the eigenvalues of `g24_R` are the reciprocals of the eigenvalues
of `L24_R`, with identical multiplicities. -/
theorem g24_R_charpoly_eq_inv :
    g24_R.charpoly = ∏ i : Fin 24, (X - C (L24_R_isHermitian.eigenvalues i)⁻¹) := by
  let U : Matrix (Fin 24) (Fin 24) ℝ := (L24_R_isHermitian.eigenvectorUnitary : Matrix (Fin 24) (Fin 24) ℝ)
  have hU_mul : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self L24_R_isHermitian.eigenvectorUnitary
  have hU_mul' : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self L24_R_isHermitian.eigenvectorUnitary
  have hspec : L24_R = U * diagonal L24_R_isHermitian.eigenvalues * Uᵀ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def] using
      L24_R_isHermitian.spectral_theorem
  let Dinv : Matrix (Fin 24) (Fin 24) ℝ := diagonal (fun i => (L24_R_isHermitian.eigenvalues i)⁻¹)
  have hD_mul : diagonal L24_R_isHermitian.eigenvalues * Dinv = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    simp only [Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs
    · exact mul_inv_cancel₀ (L24_R_eigenvalues_ne_zero i)
    · rfl
  have hmul : L24_R * (U * Dinv * Uᵀ) = 1 := by
    conv_lhs => rw [hspec]
    calc (U * diagonal L24_R_isHermitian.eigenvalues * Uᵀ) * (U * Dinv * Uᵀ)
        = U * (diagonal L24_R_isHermitian.eigenvalues * ((Uᵀ * U) * Dinv)) * Uᵀ := by
          simp only [Matrix.mul_assoc]
      _ = U * (diagonal L24_R_isHermitian.eigenvalues * Dinv) * Uᵀ := by rw [hU_mul', Matrix.one_mul]
      _ = U * 1 * Uᵀ := by rw [hD_mul]
      _ = U * Uᵀ := by rw [Matrix.mul_one]
      _ = 1 := hU_mul
  have hg_eq : g24_R = U * Dinv * Uᵀ := by
    calc g24_R = g24_R * 1 := (Matrix.mul_one g24_R).symm
      _ = g24_R * (L24_R * (U * Dinv * Uᵀ)) := by rw [hmul]
      _ = (g24_R * L24_R) * (U * Dinv * Uᵀ) := by simp only [Matrix.mul_assoc]
      _ = 1 * (U * Dinv * Uᵀ) := by rw [g24_R_mul_L24_R]
      _ = U * Dinv * Uᵀ := Matrix.one_mul _
  rw [hg_eq, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hU_mul', Matrix.one_mul,
    Matrix.charpoly_diagonal]

theorem g24_R_eigenvalues_multiset :
    Multiset.map g24_R_isHermitian.eigenvalues Finset.univ.val =
      Multiset.map (fun i => (L24_R_isHermitian.eigenvalues i)⁻¹) Finset.univ.val := by
  have h1 : g24_R.charpoly.roots =
      Multiset.map g24_R_isHermitian.eigenvalues Finset.univ.val := by
    simpa [Function.comp_def] using g24_R_isHermitian.roots_charpoly_eq_eigenvalues
  have h2 : g24_R.charpoly.roots =
      Multiset.map (fun i => (L24_R_isHermitian.eigenvalues i)⁻¹) Finset.univ.val := by
    rw [g24_R_charpoly_eq_inv, Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  rw [← h1, h2]

theorem g24_R_eigenvalues₀_multiset :
    Multiset.map g24_R_isHermitian.eigenvalues₀ Finset.univ.val =
      Multiset.map (fun i => (L24_R_isHermitian.eigenvalues i)⁻¹) Finset.univ.val := by
  have h1 : g24_R.charpoly.roots =
      Multiset.map g24_R_isHermitian.eigenvalues₀ Finset.univ.val := by
    simpa [Function.comp_def] using g24_R_isHermitian.roots_charpoly_eq_eigenvalues₀
  have h2 : g24_R.charpoly.roots =
      Multiset.map (fun i => (L24_R_isHermitian.eigenvalues i)⁻¹) Finset.univ.val := by
    rw [g24_R_charpoly_eq_inv, Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  rw [← h1, h2]

/-! ### Main Theorem 1: `muStar` is strictly dominant in modulus with exact multiplicity 2 -/

theorem g24_R_eig_bound (i : Fin 24) :
    g24_R_isHermitian.eigenvalues i = muStar ∨ |g24_R_isHermitian.eigenvalues i| < 41 / 10 := by
  have hmem : g24_R_isHermitian.eigenvalues i ∈
      Multiset.map (fun j => (L24_R_isHermitian.eigenvalues j)⁻¹) Finset.univ.val := by
    rw [← g24_R_eigenvalues_multiset]
    exact Multiset.mem_map_of_mem _ (Finset.mem_univ i)
  rcases Multiset.mem_map.mp hmem with ⟨j, _, hj⟩
  set lam := L24_R_isHermitian.eigenvalues j
  have hroot : L24_R.charpoly.IsRoot lam := by
    rw [L24_R_isHermitian.charpoly_eq, Polynomial.IsRoot.def, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [lam])
  by_cases hle : |lam| ≤ 10 / 41
  · left
    have hlam_eq : lam = lamStar := L24_R_charpoly_root_le_sep hroot hle
    rw [← hj, hlam_eq, muStar]
  · right
    push Not at hle
    rw [← hj, abs_inv]
    have h1 : (0 : ℝ) < 10 / 41 := by norm_num
    have h2 : |lam|⁻¹ < (10 / 41 : ℝ)⁻¹ := inv_strictAnti₀ h1 hle
    linarith [show ((10 / 41 : ℝ)⁻¹ : ℝ) = 41 / 10 by norm_num]

theorem g24_R_eig_abs_le_muStar (i : Fin 24) :
    |g24_R_isHermitian.eigenvalues i| ≤ muStar := by
  rcases g24_R_eig_bound i with h | h
  · rw [h, abs_of_pos muStar_pos]
  · linarith [muStar_gt_sep]

theorem g24_R_eig_abs_eq_muStar_iff (i : Fin 24) :
    |g24_R_isHermitian.eigenvalues i| = muStar ↔ g24_R_isHermitian.eigenvalues i = muStar := by
  constructor
  · intro habs
    rcases g24_R_eig_bound i with h | h
    · exact h
    · linarith [muStar_gt_sep]
  · intro h; rw [h, abs_of_pos muStar_pos]

/-- Exact multiplicity 2 of `muStar` among the eigenvalues of `g24_R`. -/
theorem g24_R_muStar_mult_eq_two :
    (Finset.univ.filter (fun i : Fin 24 => g24_R_isHermitian.eigenvalues i = muStar)).card = 2 := by
  classical
  have hcount_g :
      (Finset.univ.filter (fun i : Fin 24 => g24_R_isHermitian.eigenvalues i = muStar)).card =
      Multiset.count muStar (Multiset.map g24_R_isHermitian.eigenvalues Finset.univ.val) := by
    rw [Multiset.count_map, Finset.card_def, Finset.filter_val]
    congr 1
    exact Multiset.filter_congr fun i _ => eq_comm
  rw [hcount_g, g24_R_eigenvalues_multiset]
  have hcount_L :
      Multiset.count muStar (Multiset.map (fun i => (L24_R_isHermitian.eigenvalues i)⁻¹) Finset.univ.val) =
      Multiset.count lamStar (Multiset.map L24_R_isHermitian.eigenvalues Finset.univ.val) := by
    rw [Multiset.count_map, Multiset.count_map]
    congr 1
    refine Multiset.filter_congr fun i _ => ?_
    simp only [muStar]
    exact ⟨fun h => inv_injective h, fun h => by rw [h]⟩
  rw [hcount_L]
  have hroots : Multiset.map L24_R_isHermitian.eigenvalues Finset.univ.val = L24_R.charpoly.roots := by
    simpa [Function.comp_def] using L24_R_isHermitian.roots_charpoly_eq_eigenvalues.symm
  rw [hroots, Polynomial.count_roots, L24_R_charpoly_rootMult_lamStar]

/-- **Main Refutation of R2 (Spectral-Radius Uniqueness):**
The spectral radius `ρ = muStar > 41/10` of `g24_R = L24_R⁻¹` is attained with **exact
multiplicity 2** (not 1!), and every other eigenvalue has strictly smaller modulus `< 41/10`. -/
theorem g24_spectral_radius_mult_two :
    (Finset.univ.filter (fun i : Fin 24 => |g24_R_isHermitian.eigenvalues i| = muStar)).card = 2 ∧
    (∀ i : Fin 24, |g24_R_isHermitian.eigenvalues i| ≤ muStar) ∧
    (∀ i : Fin 24, |g24_R_isHermitian.eigenvalues i| ≠ muStar →
      |g24_R_isHermitian.eigenvalues i| < 41 / 10) := by
  classical
  refine ⟨?_, g24_R_eig_abs_le_muStar, ?_⟩
  · convert g24_R_muStar_mult_eq_two using 2
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact g24_R_eig_abs_eq_muStar_iff i
  · intro i hne
    rcases g24_R_eig_bound i with h | h
    · exact absurd ((g24_R_eig_abs_eq_muStar_iff i).mpr h) hne
    · exact h

/-- Sorted eigenvalue form: `eigenvalues₀ 0 = eigenvalues₀ 1 = muStar`, and every remaining
eigenvalue has modulus strictly less than `41/10 < muStar`. -/
theorem g24_R_eigenvalues₀_top_two :
    g24_R_isHermitian.eigenvalues₀ (0 : Fin (Fintype.card (Fin 24))) = muStar ∧
    g24_R_isHermitian.eigenvalues₀ (1 : Fin (Fintype.card (Fin 24))) = muStar ∧
    (∀ i : Fin (Fintype.card (Fin 24)), i ≠ 0 → i ≠ 1 →
      |g24_R_isHermitian.eigenvalues₀ i| < 41 / 10) := by
  classical
  set ev₀ := g24_R_isHermitian.eigenvalues₀
  have hanti : Antitone ev₀ := g24_R_isHermitian.eigenvalues₀_antitone
  have hmult :
      (Finset.univ.filter (fun i : Fin (Fintype.card (Fin 24)) => ev₀ i = muStar)).card = 2 := by
    have hcount0 :
        (Finset.univ.filter (fun i : Fin (Fintype.card (Fin 24)) => ev₀ i = muStar)).card =
        Multiset.count muStar (Multiset.map ev₀ Finset.univ.val) := by
      rw [Multiset.count_map, Finset.card_def, Finset.filter_val]
      congr 1
      exact Multiset.filter_congr fun i _ => eq_comm
    rw [hcount0, g24_R_eigenvalues₀_multiset, ← g24_R_eigenvalues_multiset]
    have hcount_g :
        Multiset.count muStar (Multiset.map g24_R_isHermitian.eigenvalues Finset.univ.val) =
        (Finset.univ.filter (fun i : Fin 24 => g24_R_isHermitian.eigenvalues i = muStar)).card := by
      rw [Multiset.count_map, Finset.card_def, Finset.filter_val]
      congr 1
      exact Multiset.filter_congr fun i _ => eq_comm
    rw [hcount_g, g24_R_muStar_mult_eq_two]
  have hbound₀ : ∀ i : Fin (Fintype.card (Fin 24)), ev₀ i = muStar ∨ |ev₀ i| < 41 / 10 := by
    intro i
    have hmem : ev₀ i ∈ Multiset.map g24_R_isHermitian.eigenvalues Finset.univ.val := by
      rw [g24_R_eigenvalues_multiset, ← g24_R_eigenvalues₀_multiset]
      exact Multiset.mem_map_of_mem _ (Finset.mem_univ i)
    rcases Multiset.mem_map.mp hmem with ⟨j, _, hj⟩
    rw [← hj]
    exact g24_R_eig_bound j
  have hle_mu : ∀ i : Fin (Fintype.card (Fin 24)), ev₀ i ≤ muStar := by
    intro i
    rcases hbound₀ i with h | h
    · exact h.le
    · linarith [(abs_le.mp h.le).2, muStar_gt_sep]
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by rw [hmult]; norm_num : 1 < _)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
  have h0_eq : ev₀ 0 = muStar :=
    le_antisymm (hle_mu 0) (ha ▸ hanti (Fin.zero_le a))
  have h1_ge : muStar ≤ ev₀ 1 := by
    have h1val : ((1 : Fin (Fintype.card (Fin 24))) : ℕ) = 1 := by
      have : Fintype.card (Fin 24) = 24 := Fintype.card_fin 24
      simp
    by_cases ha0 : a = 0
    · have hb0 : b ≠ 0 := by rw [← ha0]; exact hab.symm
      have hb1 : (1 : Fin (Fintype.card (Fin 24))) ≤ b := by
        change ((1 : Fin (Fintype.card (Fin 24))) : ℕ) ≤ b.val
        have : b.val ≠ 0 := fun h => hb0 (Fin.ext h)
        omega
      exact hb ▸ hanti hb1
    · have ha1 : (1 : Fin (Fintype.card (Fin 24))) ≤ a := by
        change ((1 : Fin (Fintype.card (Fin 24))) : ℕ) ≤ a.val
        have : a.val ≠ 0 := fun h => ha0 (Fin.ext h)
        omega
      exact ha ▸ hanti ha1
  have h1_eq : ev₀ 1 = muStar := le_antisymm (hle_mu 1) h1_ge
  refine ⟨h0_eq, h1_eq, ?_⟩
  intro i hi0 hi1
  rcases hbound₀ i with hi_eq | hi_lt
  · exfalso
    have h01 : (0 : Fin (Fintype.card (Fin 24))) ≠ 1 := by
      intro h
      have := congrArg Fin.val h
      simp [Fintype.card_fin] at this
    have hsub : ({0, 1, i} : Finset (Fin (Fintype.card (Fin 24)))) ⊆
        Finset.univ.filter (fun j => ev₀ j = muStar) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hx with rfl | rfl | rfl <;> assumption
    have hcard3 : ({0, 1, i} : Finset (Fin (Fintype.card (Fin 24)))).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hi1.symm]
      · simp [h01, hi0.symm]
    have := Finset.card_le_card hsub
    omega
  · exact hi_lt

/-! ### Main Theorem 2: General Elementary Perron–Frobenius Obstruction & Refutation for ALL `g^n` -/

private lemma matrix_pow_spectral {m : ℕ} (U : Matrix (Fin m) (Fin m) ℝ)
    (hU : Uᵀ * U = 1) (d : Fin m → ℝ) :
    ∀ k : ℕ, 1 ≤ k → (U * diagonal d * Uᵀ) ^ k = U * diagonal (fun j => d j ^ k) * Uᵀ
  | 0, hk => by omega
  | 1, _ => by simp
  | k + 2, _ => by
    rw [pow_succ, matrix_pow_spectral U hU d (k + 1) (by omega)]
    calc (U * diagonal (fun j => d j ^ (k + 1)) * Uᵀ) * (U * diagonal d * Uᵀ)
        = U * (diagonal (fun j => d j ^ (k + 1)) * ((Uᵀ * U) * diagonal d)) * Uᵀ := by
          simp only [Matrix.mul_assoc]
      _ = U * (diagonal (fun j => d j ^ (k + 1)) * diagonal d) * Uᵀ := by
          rw [hU, Matrix.one_mul]
      _ = U * diagonal (fun j => d j ^ (k + 2)) * Uᵀ := by
          congr 2
          rw [Matrix.diagonal_mul_diagonal]
          ext i j
          simp [Matrix.diagonal_apply, pow_succ]

private lemma conj_pow_eq {m : ℕ} (P M : Matrix (Fin m) (Fin m) ℝ)
    (hPP : P * P⁻¹ = 1) (hPP' : P⁻¹ * P = 1) :
    ∀ k : ℕ, (P⁻¹ * M * P) ^ k = P⁻¹ * M ^ k * P
  | 0 => by simp [hPP']
  | k + 1 => by
    rw [pow_succ, conj_pow_eq P M hPP hPP' k, pow_succ]
    calc (P⁻¹ * M ^ k * P) * (P⁻¹ * M * P)
        = P⁻¹ * M ^ k * ((P * P⁻¹) * M) * P := by simp only [Matrix.mul_assoc]
      _ = P⁻¹ * M ^ k * (1 * M) * P := by rw [hPP]
      _ = P⁻¹ * (M ^ k * M) * P := by simp only [Matrix.one_mul, Matrix.mul_assoc]

private lemma pow_mulVec_eig {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (v : Fin m → ℝ) (μ : ℝ)
    (hv : M *ᵥ v = μ • v) : ∀ n : ℕ, (M ^ n) *ᵥ v = (μ ^ n) • v
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ', ← Matrix.mulVec_mulVec, pow_mulVec_eig M v μ hv n,
      Matrix.mulVec_smul, hv, smul_smul, pow_succ, mul_comm]

/-- **General Elementary Perron–Frobenius Obstruction:**
Let `G` be ANY real symmetric (`IsHermitian`) `m × m` matrix (`m ≥ 1`) whose spectral radius
`μ > 0` occurs as a positive eigenvalue of multiplicity `≥ 2`. Then for EVERY `n ≥ 1` and
EVERY invertible `P`, the similarity conjugate `P⁻¹ * G ^ n * P` is NOT entrywise positive. -/
theorem herm_dom_mult_ge_two_pow_not_similar_to_positive
    {m : ℕ} [NeZero m] (G : Matrix (Fin m) (Fin m) ℝ) (hG : G.IsHermitian)
    (μ : ℝ) (hμ_pos : 0 < μ)
    (hle : ∀ i : Fin m, |hG.eigenvalues i| ≤ μ)
    (hmult : 2 ≤ (Finset.univ.filter (fun i : Fin m => hG.eigenvalues i = μ)).card)
    (n : ℕ) (hn : 1 ≤ n)
    (P : Matrix (Fin m) (Fin m) ℝ) (hP : IsUnit P) :
    ¬ (∀ i j : Fin m, 0 < (P⁻¹ * G ^ n * P) i j) := by
  intro hApos
  set A : Matrix (Fin m) (Fin m) ℝ := P⁻¹ * G ^ n * P
  set ρ : ℝ := μ ^ n
  have hρ_pos : 0 < ρ := pow_pos hμ_pos n
  have hPdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
  have hPP : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hPdet
  have hPP' : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hPdet
  -- Step 1: Obtain two distinct orthonormal eigenvectors of `G` for `μ`.
  obtain ⟨i₁, hi₁, i₂, hi₂, hi₁₂⟩ :=
    Finset.one_lt_card.mp (lt_of_lt_of_le (by norm_num : 1 < 2) hmult)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
  let e₁ : Fin m → ℝ := ⇑(hG.eigenvectorBasis i₁)
  let e₂ : Fin m → ℝ := ⇑(hG.eigenvectorBasis i₂)
  have he₁_eig : G *ᵥ e₁ = μ • e₁ := by
    simpa [e₁, hi₁] using hG.mulVec_eigenvectorBasis i₁
  have he₂_eig : G *ᵥ e₂ = μ • e₂ := by
    simpa [e₂, hi₂] using hG.mulVec_eigenvectorBasis i₂
  have he_linIndep : ∀ a b : ℝ, a • e₁ + b • e₂ = 0 → a = 0 ∧ b = 0 := by
    intro a b hab
    have hdot1 : dotProduct e₁ (a • e₁ + b • e₂) = 0 := by rw [hab, dotProduct_zero]
    have hdot2 : dotProduct e₂ (a • e₁ + b • e₂) = 0 := by rw [hab, dotProduct_zero]
    have h11 : dotProduct e₁ e₁ = 1 := by
      have hnorm : ‖hG.eigenvectorBasis i₁‖ = 1 := hG.eigenvectorBasis.orthonormal.1 i₁
      have hsq : ‖hG.eigenvectorBasis i₁‖ ^ 2 = 1 := by rw [hnorm]; norm_num
      rw [← real_inner_self_eq_norm_sq] at hsq
      have hi : @inner ℝ _ _ (hG.eigenvectorBasis i₁) (hG.eigenvectorBasis i₁) = dotProduct e₁ e₁ := by
        simpa [e₁, dotProduct, mul_comm] using
          EuclideanSpace.inner_eq_star_dotProduct (hG.eigenvectorBasis i₁) (hG.eigenvectorBasis i₁)
      linarith
    have h22 : dotProduct e₂ e₂ = 1 := by
      have hnorm : ‖hG.eigenvectorBasis i₂‖ = 1 := hG.eigenvectorBasis.orthonormal.1 i₂
      have hsq : ‖hG.eigenvectorBasis i₂‖ ^ 2 = 1 := by rw [hnorm]; norm_num
      rw [← real_inner_self_eq_norm_sq] at hsq
      have hi : @inner ℝ _ _ (hG.eigenvectorBasis i₂) (hG.eigenvectorBasis i₂) = dotProduct e₂ e₂ := by
        simpa [e₂, dotProduct, mul_comm] using
          EuclideanSpace.inner_eq_star_dotProduct (hG.eigenvectorBasis i₂) (hG.eigenvectorBasis i₂)
      linarith
    have h12 : dotProduct e₁ e₂ = 0 := by
      have h0 := hG.eigenvectorBasis.orthonormal.2 hi₁₂
      have hi : @inner ℝ _ _ (hG.eigenvectorBasis i₁) (hG.eigenvectorBasis i₂) = dotProduct e₁ e₂ := by
        simpa [e₁, e₂, dotProduct, mul_comm] using
          EuclideanSpace.inner_eq_star_dotProduct (hG.eigenvectorBasis i₁) (hG.eigenvectorBasis i₂)
      linarith
    have h21 : dotProduct e₂ e₁ = 0 := by rw [dotProduct_comm]; exact h12
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, h11, h22, h12, h21, mul_one, mul_zero,
      add_zero, zero_add] at hdot1 hdot2
    exact ⟨hdot1, hdot2⟩
  -- Step 2: Transport `e₁, e₂` to linearly independent `ρ`-eigenvectors `u, v` of `A`.
  let u : Fin m → ℝ := P⁻¹ *ᵥ e₁
  let v : Fin m → ℝ := P⁻¹ *ᵥ e₂
  have hu_eig : A *ᵥ u = ρ • u := by
    calc A *ᵥ u = (P⁻¹ * G ^ n * P) *ᵥ (P⁻¹ *ᵥ e₁) := rfl
      _ = (P⁻¹ * G ^ n) *ᵥ ((P * P⁻¹) *ᵥ e₁) := by simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = P⁻¹ *ᵥ ((G ^ n) *ᵥ e₁) := by rw [hPP, Matrix.one_mulVec, Matrix.mulVec_mulVec]
      _ = P⁻¹ *ᵥ (ρ • e₁) := by rw [pow_mulVec_eig G e₁ μ he₁_eig n]
      _ = ρ • u := by rw [Matrix.mulVec_smul]
  have hv_eig : A *ᵥ v = ρ • v := by
    calc A *ᵥ v = (P⁻¹ * G ^ n * P) *ᵥ (P⁻¹ *ᵥ e₂) := rfl
      _ = (P⁻¹ * G ^ n) *ᵥ ((P * P⁻¹) *ᵥ e₂) := by simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = P⁻¹ *ᵥ ((G ^ n) *ᵥ e₂) := by rw [hPP, Matrix.one_mulVec, Matrix.mulVec_mulVec]
      _ = P⁻¹ *ᵥ (ρ • e₂) := by rw [pow_mulVec_eig G e₂ μ he₂_eig n]
      _ = ρ • v := by rw [Matrix.mulVec_smul]
  have huv_linIndep : ∀ a b : ℝ, a • u + b • v = 0 → a = 0 ∧ b = 0 := by
    intro a b hab
    have hPab := congrArg (P *ᵥ ·) hab
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_zero, u, v,
      Matrix.mulVec_mulVec, hPP, Matrix.one_mulVec] at hPab
    exact he_linIndep a b hPab
  -- Step 3: Build a nonzero `ρ`-eigenvector `w` of `A` with `w 0 = 0`.
  have hw_exists : ∃ w : Fin m → ℝ, w 0 = 0 ∧ A *ᵥ w = ρ • w ∧ ∃ j₀ : Fin m, w j₀ ≠ 0 := by
    by_cases hu0 : u 0 = 0
    · refine ⟨u, hu0, hu_eig, ?_⟩
      by_contra hall; push Not at hall
      have hu_zero : u = 0 := funext hall
      have := huv_linIndep 1 0 (by simp [hu_zero])
      norm_num at this
    · let w : Fin m → ℝ := (v 0) • u + (-u 0) • v
      refine ⟨w, by simp [w]; ring, ?_, ?_⟩
      · simp only [w, Matrix.mulVec_add, Matrix.mulVec_smul, hu_eig, hv_eig, smul_add, smul_smul]
        ext i; simp; ring
      · by_contra hall; push Not at hall
        have hw_zero : w = 0 := funext hall
        have h := huv_linIndep (v 0) (-u 0) hw_zero
        exact hu0 (by linarith [h.2])
  rcases hw_exists with ⟨w, hw0, hw_eig, j₀, hwj₀⟩
  -- Step 4: Triangle inequality gives `x := A *ᵥ |w| > 0` and `A *ᵥ x > ρ • x` entrywise.
  let absW : Fin m → ℝ := fun i => |w i|
  let x : Fin m → ℝ := A *ᵥ absW
  have hle_x : ∀ i : Fin m, ρ * |w i| ≤ x i := by
    intro i
    have h1 : ρ * |w i| = |(A *ᵥ w) i| := by
      rw [hw_eig, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hρ_pos]
    rw [h1, Matrix.mulVec, dotProduct]
    calc |∑ j : Fin m, A i j * w j|
        ≤ ∑ j : Fin m, |A i j * w j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin m, A i j * |w j| := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [abs_mul, abs_of_pos (hApos i j)]
      _ = x i := rfl
  have hx_pos : ∀ i : Fin m, 0 < x i := by
    intro i
    have hterm : 0 < A i j₀ * |w j₀| := mul_pos (hApos i j₀) (abs_pos.mpr hwj₀)
    have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin m)), 0 ≤ A i j * |w j| :=
      fun j _ => mul_nonneg (hApos i j).le (abs_nonneg _)
    exact lt_of_lt_of_le hterm (Finset.single_le_sum hnonneg (Finset.mem_univ j₀))
  have hz0_pos : 0 < x 0 - ρ * |w 0| := by
    rw [hw0, abs_zero, mul_zero, sub_zero]
    exact hx_pos 0
  have hAx_gt : ∀ i : Fin m, ρ * x i < (A *ᵥ x) i := by
    intro i
    have hdiff : (A *ᵥ x) i - ρ * x i = ∑ j : Fin m, A i j * (x j - ρ * |w j|) := by
      have : ρ * x i = ∑ j : Fin m, A i j * (ρ * |w j|) := by
        simp only [x, Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [this]
      simp only [Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hterm0 : 0 < A i 0 * (x 0 - ρ * |w 0|) := mul_pos (hApos i 0) hz0_pos
    have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin m)), 0 ≤ A i j * (x j - ρ * |w j|) :=
      fun j _ => mul_nonneg (hApos i j).le (sub_nonneg.mpr (hle_x j))
    have hsum_pos : 0 < ∑ j : Fin m, A i j * (x j - ρ * |w j|) :=
      lt_of_lt_of_le hterm0 (Finset.single_le_sum hnonneg (Finset.mem_univ 0))
    linarith
  -- Step 5: Pick uniform gap `ε > 0` with `(ρ + ε) * x i ≤ (A *ᵥ x) i` for all `i`.
  obtain ⟨i_min, _, hi_min⟩ :=
    Finset.exists_min_image (Finset.univ : Finset (Fin m))
      (fun i => ((A *ᵥ x) i - ρ * x i) / x i) Finset.univ_nonempty
  set ε : ℝ := ((A *ᵥ x) i_min - ρ * x i_min) / x i_min
  have hε_pos : 0 < ε := div_pos (sub_pos.mpr (hAx_gt i_min)) (hx_pos i_min)
  have hstep : ∀ i : Fin m, (ρ + ε) * x i ≤ (A *ᵥ x) i := by
    intro i
    have hle_i := hi_min i (Finset.mem_univ i)
    have hmul := (le_div_iff₀ (hx_pos i)).mp hle_i
    linarith
  -- Step 6: Lower bound `(ρ + ε)^k * x i ≤ (A^k *ᵥ x) i` for all `k : ℕ`.
  have hlower : ∀ (k : ℕ) (i : Fin m), (ρ + ε) ^ k * x i ≤ (A ^ k *ᵥ x) i := by
    intro k
    induction k with
    | zero => intro i; simp
    | succ k ih =>
      intro i
      rw [pow_succ', pow_succ', ← Matrix.mulVec_mulVec]
      calc (ρ + ε) * (ρ + ε) ^ k * x i
          = (ρ + ε) ^ k * ((ρ + ε) * x i) := by ring
        _ ≤ (ρ + ε) ^ k * (A *ᵥ x) i :=
            mul_le_mul_of_nonneg_left (hstep i) (pow_nonneg (by linarith) k)
        _ = ∑ j : Fin m, A i j * ((ρ + ε) ^ k * x j) := by
            simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
        _ ≤ ∑ j : Fin m, A i j * ((A ^ k *ᵥ x) j) :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (ih j) (hApos i j).le
        _ = (A *ᵥ (A ^ k *ᵥ x)) i := rfl
  -- Step 7: Spectral upper bound `|(A^k *ᵥ x) 0| ≤ C * ρ^k` for all `k ≥ 1`.
  let U : Matrix (Fin m) (Fin m) ℝ := (hG.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)
  have hU' : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hG.eigenvectorUnitary
  have hspecG : G = U * diagonal hG.eigenvalues * Uᵀ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def] using hG.spectral_theorem
  let M : Matrix (Fin m) (Fin m) ℝ := P⁻¹ * U
  let q : Fin m → ℝ := Uᵀ *ᵥ (P *ᵥ x)
  let C : ℝ := ∑ j : Fin m, |M 0 j| * |q j|
  have hupper : ∀ k : ℕ, 1 ≤ k → (A ^ k *ᵥ x) 0 ≤ C * ρ ^ k := by
    intro k hk
    have hnk : 1 ≤ n * k := Nat.mul_pos hn hk
    have hAk : A ^ k = P⁻¹ * G ^ (n * k) * P := by
      have := conj_pow_eq P (G ^ n) hPP hPP' k
      simpa [A, pow_mul] using this
    have hgpow : G ^ (n * k) = U * diagonal (fun j => hG.eigenvalues j ^ (n * k)) * Uᵀ := by
      conv_lhs => rw [hspecG]
      exact matrix_pow_spectral U hU' hG.eigenvalues (n * k) hnk
    have hvec : (A ^ k *ᵥ x) 0 = ∑ j : Fin m, M 0 j * (hG.eigenvalues j ^ (n * k) * q j) := by
      rw [hAk, hgpow]
      have h1 : (P⁻¹ * (U * diagonal (fun j => hG.eigenvalues j ^ (n * k)) * Uᵀ) * P) *ᵥ x =
          M *ᵥ (diagonal (fun j => hG.eigenvalues j ^ (n * k)) *ᵥ q) := by
        simp only [M, q, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [h1]
      change ∑ j : Fin m, M 0 j * ((diagonal (fun j => hG.eigenvalues j ^ (n * k)) *ᵥ q) j) = _
      simp_rw [Matrix.mulVec_diagonal]
    calc (A ^ k *ᵥ x) 0
        ≤ |(A ^ k *ᵥ x) 0| := le_abs_self _
      _ = |∑ j : Fin m, M 0 j * (hG.eigenvalues j ^ (n * k) * q j)| := by rw [hvec]
      _ ≤ ∑ j : Fin m, |M 0 j * (hG.eigenvalues j ^ (n * k) * q j)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin m, |M 0 j| * |hG.eigenvalues j| ^ (n * k) * |q j| := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [abs_mul, abs_mul, abs_pow]; ring
      _ ≤ ∑ j : Fin m, |M 0 j| * ρ ^ k * |q j| := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hle_eig : |hG.eigenvalues j| ^ (n * k) ≤ ρ ^ k := by
            rw [show ρ ^ k = μ ^ (n * k) by rw [← pow_mul]]
            exact pow_le_pow_left₀ (abs_nonneg _) (hle j) (n * k)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle_eig (abs_nonneg _))
            (abs_nonneg _)
      _ = C * ρ ^ k := by
          simp only [C, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => by ring
  -- Step 8: Bernoulli contradiction between `(ρ + ε)^k * x 0 ≤ C * ρ^k` for large `k`.
  obtain ⟨k, hk⟩ := exists_nat_gt (max 1 (C / x 0 * (ρ / ε)))
  have hk1 : 1 ≤ k := by
    have : (1 : ℝ) < (k : ℝ) := lt_of_le_of_lt (le_max_left _ _) hk
    exact_mod_cast this.le
  have hcomb : (ρ + ε) ^ k * x 0 ≤ C * ρ ^ k :=
    (hlower k 0).trans (hupper k hk1)
  have hdiv : ((ρ + ε) / ρ) ^ k * x 0 ≤ C := by
    rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (pow_pos hρ_pos k)]
    exact hcomb
  have hbern : 1 + (k : ℝ) * (ε / ρ) ≤ ((ρ + ε) / ρ) ^ k := by
    have hrw : (ρ + ε) / ρ = 1 + ε / ρ := by field_simp
    rw [hrw]
    exact one_add_mul_le_pow (by have : 0 < ε / ρ := div_pos hε_pos hρ_pos; linarith) k
  have hlin : (1 + (k : ℝ) * (ε / ρ)) * x 0 ≤ C :=
    (mul_le_mul_of_nonneg_right hbern (hx_pos 0).le).trans hdiv
  have hbig : C / x 0 * (ρ / ε) < (k : ℝ) := lt_of_le_of_lt (le_max_right _ _) hk
  have hcontra : C < (k : ℝ) * (ε / ρ) * x 0 := by
    have h1 : C / x 0 < (k : ℝ) * (ε / ρ) := by
      have := (mul_lt_mul_iff_left₀ (div_pos hε_pos hρ_pos)).mpr hbig
      have hsimp : C / x 0 * (ρ / ε) * (ε / ρ) = C / x 0 := by field_simp
      linarith
    exact (div_lt_iff₀ (hx_pos 0)).mp h1
  linarith [hx_pos 0]

/-- **Main Refutation of Knill's `g^n`-Positivity Conjecture (Section 10.2):**
For EVERY positive integer `n ≥ 1` and EVERY invertible real matrix `P`,
the similarity conjugate `P⁻¹ * g24_R ^ n * P` is NOT entrywise positive. -/
theorem g24_pow_not_similar_to_positive (n : ℕ) (hn : 1 ≤ n)
    (P : Matrix (Fin 24) (Fin 24) ℝ) (hP : IsUnit P) :
    ¬ (∀ i j : Fin 24, 0 < (P⁻¹ * g24_R ^ n * P) i j) := by
  classical
  exact herm_dom_mult_ge_two_pow_not_similar_to_positive g24_R g24_R_isHermitian
    muStar muStar_pos g24_R_eig_abs_le_muStar (by rw [g24_R_muStar_mult_eq_two]) n hn P hP

end KnillCounterexample
