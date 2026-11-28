import KnillCounterexample.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

/-!
# Exact Characteristic Polynomial Factorization of `L24` and `g24`

Using the `ℤ/3ℤ` discrete Fourier transform over `ℂ` (with primitive cube root of unity
`ω = -1/2 + (√3/2)i`, `ω^2 + ω + 1 = 0`) and exact Krylov–companion similarity matrices
over `ℤ` (for `L_triv`) and the Eisenstein integers `ℤ[ω]` (for `L_rot`), we prove in
the Lean 4 kernel without `sorry` or `native_decide`:

  `L24.charpoly = (X^2 - X - 1)^3 * Q_triv * Q_rot^2`

over `ℤ[X]` (and hence over `ℝ[X]` and `ℂ[X]`), where:
  `Q_triv = X^6 - 7*X^5 - 5*X^4 + 22*X^3 + 15*X^2 - X - 1`,
  `Q_rot  = X^6 - 7*X^5 + X^4 + 25*X^3 + 15*X^2 - X - 1 = Q_triv + 3*X^3*(2*X + 1)`.
-/

namespace KnillCounterexample

open Matrix Polynomial

/-! ### Target polynomials -/

noncomputable def polyPhi : ℤ[X] := X ^ 2 - X - 1
noncomputable def Q_triv : ℤ[X] := X ^ 6 - 7 * X ^ 5 - 5 * X ^ 4 + 22 * X ^ 3 + 15 * X ^ 2 - X - 1
noncomputable def Q_rot  : ℤ[X] := X ^ 6 - 7 * X ^ 5 + X ^ 4 + 25 * X ^ 3 + 15 * X ^ 2 - X - 1

theorem Q_rot_sub_Q_triv : Q_rot - Q_triv = 3 * X ^ 3 * (2 * X + 1) := by
  unfold Q_rot Q_triv
  ring

noncomputable def P_triv : ℤ[X] :=
  X ^ 8 - 8 * X ^ 7 + X ^ 6 + 34 * X ^ 5 - 2 * X ^ 4 - 38 * X ^ 3 - 15 * X ^ 2 + 2 * X + 1

noncomputable def P_rot : ℤ[X] :=
  X ^ 8 - 8 * X ^ 7 + 7 * X ^ 6 + 31 * X ^ 5 - 11 * X ^ 4 - 41 * X ^ 3 - 15 * X ^ 2 + 2 * X + 1

theorem P_triv_eq : P_triv = polyPhi * Q_triv := by
  unfold P_triv polyPhi Q_triv; ring

theorem P_rot_eq : P_rot = polyPhi * Q_rot := by
  unfold P_rot polyPhi Q_rot; ring

/-! ### Companion matrix characteristic polynomial (general theorem for all `n`) -/

/-- Companion matrix of size `n × n` whose last column is `c : Fin n → R` and
whose subdiagonal is `1`. Its characteristic polynomial is `X^n - ∑ i, C (c i) * X^i`. -/
def companion {R : Type*} [Zero R] [One R] {n : ℕ} (c : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  fun i j =>
    if j.val + 1 = n then c i
    else if i.val = j.val + 1 then 1
    else 0

private lemma det_submatrix_companion_last {R : Type*} [CommRing R] {n : ℕ}
    (c : Fin (n + 1) → R) :
    ((companion c).charmatrix.submatrix Fin.succ Fin.castSucc).det = (-1 : R[X]) ^ n := by
  have htri : ((companion c).charmatrix.submatrix Fin.succ Fin.castSucc).BlockTriangular id := by
    intro i j hij
    change (companion c).charmatrix i.succ j.castSucc = 0
    have hlt : j.val < i.val := hij
    have hne : i.succ ≠ j.castSucc := fun h => by
      have := congrArg Fin.val h; dsimp at this; omega
    have hnotlast : j.val ≠ n := by omega
    have hnotoff : i.val ≠ j.val := by omega
    simp [charmatrix_apply, Matrix.diagonal_apply, companion, hne, hnotlast, hnotoff]
  rw [Matrix.det_of_isUpperTriangular htri]
  have hdiag : ∀ i : Fin n,
      (companion c).charmatrix i.succ i.castSucc = (-1 : R[X]) := by
    intro i
    have hne : i.succ ≠ i.castSucc := fun h => by
      have := congrArg Fin.val h; dsimp at this; omega
    have hnotlast : i.val ≠ n := by omega
    simp [charmatrix_apply, Matrix.diagonal_apply, companion, hne, hnotlast]
  simp [hdiag]

/-- Characteristic polynomial of the companion matrix `companion c`. -/
theorem charpoly_companion {R : Type*} [CommRing R] :
    ∀ {n : ℕ} (c : Fin n → R),
      (companion c).charpoly = X ^ n - ∑ i : Fin n, C (c i) * X ^ i.val
  | 0, c => by
    simp [Matrix.charpoly_isEmpty]
  | n + 1, c => by
    rw [Matrix.charpoly, Matrix.det_succ_row_zero]
    have hrow : ∀ j : Fin (n + 1),
        (companion c).charmatrix 0 j =
          (if j = 0 then X else 0) + (if j = Fin.last n then -C (c 0) else 0) := by
      intro j
      simp only [charmatrix_apply, Matrix.diagonal_apply, companion]
      by_cases hj0 : j = 0 <;> by_cases hjl : j = Fin.last n
      · subst hj0
        have hn0 : n = 0 := by
          have := congrArg Fin.val hjl; simpa using this.symm
        subst hn0
        simp [sub_eq_add_neg]
      · subst hj0
        have hn0 : n ≠ 0 := by
          intro h; apply hjl; apply Fin.ext; dsimp; omega
        simp [hjl, hn0]
      · subst hjl
        have hne : (0 : Fin (n + 1)) ≠ Fin.last n := fun h => hj0 h.symm
        simp [hne, hj0]
      · have hne : (0 : Fin (n + 1)) ≠ j := fun h => hj0 h.symm
        have hnotlast : j.val ≠ n := by
          intro h; apply hjl; apply Fin.ext; exact h
        simp [hne, hj0, hjl, hnotlast]
    have hsum :
        ∑ j : Fin (n + 1), (-1 : R[X]) ^ j.val * (companion c).charmatrix 0 j *
            ((companion c).charmatrix.submatrix Fin.succ j.succAbove).det =
        X * ((companion c).charmatrix.submatrix Fin.succ (0 : Fin (n + 1)).succAbove).det +
        (-1 : R[X]) ^ n * (-C (c 0)) *
            ((companion c).charmatrix.submatrix Fin.succ (Fin.last n).succAbove).det := by
      simp_rw [hrow, mul_add, add_mul, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_eq_single (0 : Fin (n + 1))]
        · simp
        · intro b _ hb; simp [hb]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [Finset.sum_eq_single (Fin.last n)]
        · simp
        · intro b _ hb; simp [hb]
        · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum]
    have hsub0 : (companion c).charmatrix.submatrix Fin.succ (0 : Fin (n + 1)).succAbove =
        (companion (c ∘ Fin.succ)).charmatrix := by
      ext i j
      simp only [Matrix.submatrix_apply, Fin.succAbove_zero, charmatrix_apply,
        Matrix.diagonal_apply, companion, Function.comp_apply]
      have hiff : i.succ = j.succ ↔ i = j := Fin.succ_inj
      simp [hiff]
    have hsubL : (companion c).charmatrix.submatrix Fin.succ (Fin.last n).succAbove =
        (companion c).charmatrix.submatrix Fin.succ Fin.castSucc := by
      ext i j; simp [Fin.succAbove_last]
    rw [hsub0, hsubL, det_submatrix_companion_last]
    have hih := charpoly_companion (c ∘ Fin.succ)
    rw [Matrix.charpoly] at hih
    rw [hih]
    have hsign : (-1 : R[X]) ^ n * (-C (c 0)) * (-1 : R[X]) ^ n = -C (c 0) := by
      calc (-1 : R[X]) ^ n * (-C (c 0)) * (-1 : R[X]) ^ n
          = ((-1 : R[X]) * (-1 : R[X])) ^ n * (-C (c 0)) := by rw [mul_pow]; ring
        _ = 1 ^ n * (-C (c 0)) := by norm_num
        _ = -C (c 0) := by simp
    rw [hsign, Fin.sum_univ_succ]
    simp only [Function.comp_apply, Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ',
      mul_sub, Finset.mul_sum]
    have hshift : ∑ x : Fin n, X * (C (c x.succ) * X ^ x.val) =
        ∑ x : Fin n, C (c x.succ) * (X * X ^ x.val) := by
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [hshift]
    ring

/-! ### Part 1: Exact characteristic polynomial of `L_triv = A8 + B8 + B8ᵀ` over `ℤ` -/

def L_triv : Matrix (Fin 8) (Fin 8) ℤ := A8 + B8 + B8ᵀ

def c_triv : Fin 8 → ℤ
  | ⟨0, _⟩ => -1
  | ⟨1, _⟩ => -2
  | ⟨2, _⟩ => 15
  | ⟨3, _⟩ => 38
  | ⟨4, _⟩ => 2
  | ⟨5, _⟩ => -34
  | ⟨6, _⟩ => -1
  | ⟨7, _⟩ => 8

def C_triv : Matrix (Fin 8) (Fin 8) ℤ :=
  !![1, 1, 5, 29, 200, 1428, 10298, 74418;
     0, 0, 3, 26, 195, 1420, 10285, 74397;
     0, 0, 2, 17, 130, 951, 6903, 49963;
     0, 1, 6, 43, 307, 2217, 16019, 115826;
     0, 1, 5, 35, 250, 1805, 13049, 94362;
     0, 0, 4, 33, 247, 1800, 13041, 94349;
     0, 1, 6, 45, 324, 2347, 16970, 122729;
     0, 1, 7, 48, 347, 2501, 18082, 130733]

def C_triv_adj : Matrix (Fin 8) (Fin 8) ℤ :=
  !![-6, -84, -942, -1040, 499, 625, 418, 129;
     0, -30, -426, -432, 249, 297, 138, 39;
     0, 1218, 14700, 16434, -7728, -9696, -6702, -2004;
     0, 996, 12660, 14098, -6740, -8342, -5678, -1680;
     0, -1446, -17892, -19984, 9440, 11786, 8126, 2418;
     0, -306, -3918, -4368, 2088, 2580, 1758, 522;
     0, 414, 5184, 5788, -2741, -3413, -2348, -699;
     0, -48, -600, -670, 317, 395, 272, 81]

private theorem L_triv_krylov : L_triv * C_triv = C_triv * companion c_triv := by
  decide

private theorem C_triv_mul_adj : C_triv * C_triv_adj = (-6 : ℤ) • (1 : Matrix (Fin 8) (Fin 8) ℤ) := by
  decide

private theorem C_triv_det_ne_zero : C_triv.det ≠ 0 := by
  intro h0
  have h := congrArg Matrix.det C_triv_mul_adj
  rw [Matrix.det_mul, h0, zero_mul, Matrix.det_smul, Matrix.det_one, Fintype.card_fin] at h
  norm_num at h

theorem charpoly_L_triv : L_triv.charpoly = polyPhi * Q_triv := by
  rw [Matrix.charpoly_eq_of_mul_eq_mul C_triv_det_ne_zero L_triv_krylov,
    charpoly_companion, ← P_triv_eq]
  rw [Fin.sum_univ_eight]
  change X ^ 8 - (C (-1 : ℤ) * X ^ 0 + C (-2 : ℤ) * X ^ 1 + C (15 : ℤ) * X ^ 2 +
    C (38 : ℤ) * X ^ 3 + C (2 : ℤ) * X ^ 4 + C (-34 : ℤ) * X ^ 5 +
    C (-1 : ℤ) * X ^ 6 + C (8 : ℤ) * X ^ 7) = P_triv
  unfold P_triv
  simp only [map_neg, map_ofNat, map_one]
  ring

/-! ### Part 2: Exact characteristic polynomial of `L_rot(ω) = A8 + ω B8 + (-1 - ω) B8ᵀ` -/

/-- Eisenstein integer ring `ℤ[ω]` with `ω^2 + ω + 1 = 0`, represented as `(a, b) ↦ a + b*ω`. -/
@[ext]
structure Eisenstein where
  a : ℤ
  b : ℤ
  deriving DecidableEq

namespace Eisenstein

def zero : Eisenstein := ⟨0, 0⟩
def one : Eisenstein := ⟨1, 0⟩
def omega : Eisenstein := ⟨0, 1⟩
def neg (x : Eisenstein) : Eisenstein := ⟨-x.a, -x.b⟩
def add (x y : Eisenstein) : Eisenstein := ⟨x.a + y.a, x.b + y.b⟩
def mul (x y : Eisenstein) : Eisenstein :=
  ⟨x.a * y.a - x.b * y.b, x.a * y.b + x.b * y.a - x.b * y.b⟩

instance : Zero Eisenstein := ⟨zero⟩
instance : One Eisenstein := ⟨one⟩
instance : Add Eisenstein := ⟨add⟩
instance : Neg Eisenstein := ⟨neg⟩
instance : Mul Eisenstein := ⟨mul⟩

@[simp] lemma zero_a : (0 : Eisenstein).a = 0 := rfl
@[simp] lemma zero_b : (0 : Eisenstein).b = 0 := rfl
@[simp] lemma one_a : (1 : Eisenstein).a = 1 := rfl
@[simp] lemma one_b : (1 : Eisenstein).b = 0 := rfl
@[simp] lemma add_a (x y : Eisenstein) : (x + y).a = x.a + y.a := rfl
@[simp] lemma add_b (x y : Eisenstein) : (x + y).b = x.b + y.b := rfl
@[simp] lemma neg_a (x : Eisenstein) : (-x).a = -x.a := rfl
@[simp] lemma neg_b (x : Eisenstein) : (-x).b = -x.b := rfl
@[simp] lemma mul_a (x y : Eisenstein) : (x * y).a = x.a * y.a - x.b * y.b := rfl
@[simp] lemma mul_b (x y : Eisenstein) : (x * y).b = x.a * y.b + x.b * y.a - x.b * y.b := rfl

instance : CommRing Eisenstein where
  add_assoc x y z := by ext <;> simp <;> ring
  zero_add x := by ext <;> simp
  add_zero x := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel x := by ext <;> simp
  add_comm x y := by ext <;> simp <;> ring
  mul_assoc x y z := by ext <;> simp <;> ring
  one_mul x := by ext <;> simp
  mul_one x := by ext <;> simp
  left_distrib x y z := by ext <;> simp <;> ring
  right_distrib x y z := by ext <;> simp <;> ring
  zero_mul x := by ext <;> simp
  mul_zero x := by ext <;> simp
  mul_comm x y := by ext <;> simp <;> ring

def ofInt (n : ℤ) : Eisenstein := ⟨n, 0⟩

def ofIntHom : ℤ →+* Eisenstein where
  toFun := ofInt
  map_one' := rfl
  map_mul' x y := by ext <;> simp [ofInt]
  map_zero' := rfl
  map_add' x y := by ext <;> simp [ofInt]

/-- Ring homomorphism `ℤ[ω] →+* ℂ` sending `ω` to any root `w : ℂ` of `w^2 + w + 1 = 0`. -/
def toComplex (w : ℂ) (hw : w ^ 2 + w + 1 = 0) : Eisenstein →+* ℂ where
  toFun x := (x.a : ℂ) + (x.b : ℂ) * w
  map_one' := by simp
  map_mul' x y := by
    change ((x.a * y.a - x.b * y.b : ℤ) : ℂ) + ((x.a * y.b + x.b * y.a - x.b * y.b : ℤ) : ℂ) * w =
      ((x.a : ℂ) + (x.b : ℂ) * w) * ((y.a : ℂ) + (y.b : ℂ) * w)
    push_cast
    linear_combination -(x.b : ℂ) * (y.b : ℂ) * hw
  map_zero' := by simp
  map_add' x y := by
    change ((x.a + y.a : ℤ) : ℂ) + ((x.b + y.b : ℤ) : ℂ) * w = _
    push_cast; ring

end Eisenstein

def L_rot_E : Matrix (Fin 8) (Fin 8) Eisenstein :=
  A8.map Eisenstein.ofIntHom +
    Eisenstein.omega • B8.map Eisenstein.ofIntHom +
    (⟨-1, -1⟩ : Eisenstein) • B8ᵀ.map Eisenstein.ofIntHom

def c_rot_Z : Fin 8 → ℤ
  | ⟨0, _⟩ => -1
  | ⟨1, _⟩ => -2
  | ⟨2, _⟩ => 15
  | ⟨3, _⟩ => 41
  | ⟨4, _⟩ => 11
  | ⟨5, _⟩ => -31
  | ⟨6, _⟩ => -7
  | ⟨7, _⟩ => 8

def c_rot_E : Fin 8 → Eisenstein := fun i => Eisenstein.ofInt (c_rot_Z i)

def C_rot : Matrix (Fin 8) (Fin 8) Eisenstein :=
  !![⟨0, 0⟩, ⟨1, 0⟩, ⟨5, 1⟩, ⟨30, 7⟩, ⟨181, 45⟩, ⟨1102, 278⟩, ⟨6717, 1703⟩, ⟨40961, 10401⟩;
     ⟨0, 0⟩, ⟨1, 0⟩, ⟨4, -1⟩, ⟨23, -7⟩, ⟨136, -45⟩, ⟨824, -278⟩, ⟨5014, -1703⟩, ⟨30560, -10401⟩;
     ⟨0, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨21, 0⟩, ⟨133, 0⟩, ⟨819, 0⟩, ⟨5006, 0⟩, ⟨30547, 0⟩;
     ⟨1, 0⟩, ⟨1, 0⟩, ⟨7, 0⟩, ⟨39, 0⟩, ⟨236, 0⟩, ⟨1433, 0⟩, ⟨8732, 0⟩, ⟨53238, 0⟩;
     ⟨0, 0⟩, ⟨1, 0⟩, ⟨6, 1⟩, ⟨38, 6⟩, ⟨234, 39⟩, ⟨1430, 239⟩, ⟨8727, 1464⟩, ⟨53230, 8937⟩;
     ⟨0, 0⟩, ⟨1, 0⟩, ⟨5, -1⟩, ⟨32, -6⟩, ⟨195, -39⟩, ⟨1191, -239⟩, ⟨7263, -1464⟩, ⟨44293, -8937⟩;
     ⟨0, 0⟩, ⟨1, 0⟩, ⟨7, 0⟩, ⟨42, 0⟩, ⟨257, 0⟩, ⟨1566, 0⟩, ⟨9551, 0⟩, ⟨58244, 0⟩;
     ⟨0, 0⟩, ⟨1, 1⟩, ⟨5, 5⟩, ⟨32, 32⟩, ⟨194, 194⟩, ⟨1186, 1186⟩, ⟨7234, 7234⟩, ⟨44128, 44128⟩]

def C_rot_adj : Matrix (Fin 8) (Fin 8) Eisenstein :=
  !![⟨23, 49⟩, ⟨-26, -49⟩, ⟨15, 0⟩, ⟨3, 0⟩, ⟨-25, -41⟩, ⟨16, 41⟩, ⟨-18, 0⟩, ⟨0, -27⟩;
     ⟨12, -45⟩, ⟨57, 45⟩, ⟨9, 0⟩, ⟨0, 0⟩, ⟨13, 8⟩, ⟨5, -8⟩, ⟨-36, 0⟩, ⟨0, 48⟩;
     ⟨-386, -577⟩, ⟨191, 577⟩, ⟨-261, 0⟩, ⟨0, 0⟩, ⟨359, 562⟩, ⟨-203, -562⟩, ⟨294, 0⟩, ⟨0, 255⟩;
     ⟨-446, -424⟩, ⟨-22, 424⟩, ⟨-321, 0⟩, ⟨0, 0⟩, ⟨337, 542⟩, ⟨-205, -542⟩, ⟨420, 0⟩, ⟨0, 84⟩;
     ⟨372, 489⟩, ⟨-117, -489⟩, ⟨255, 0⟩, ⟨0, 0⟩, ⟨-328, -515⟩, ⟨187, 515⟩, ⟨-303, 0⟩, ⟨0, -189⟩;
     ⟨223, 209⟩, ⟨14, -209⟩, ⟨162, 0⟩, ⟨0, 0⟩, ⟨-168, -267⟩, ⟨99, 267⟩, ⟨-210, 0⟩, ⟨0, -42⟩;
     ⟨-148, -161⟩, ⟨13, 161⟩, ⟨-105, 0⟩, ⟨0, 0⟩, ⟨120, 189⟩, ⟨-69, -189⟩, ⟨132, 0⟩, ⟨0, 48⟩;
     ⟨17, 19⟩, ⟨-2, -19⟩, ⟨12, 0⟩, ⟨0, 0⟩, ⟨-14, -22⟩, ⟨8, 22⟩, ⟨-15, 0⟩, ⟨0, -6⟩]

private theorem L_rot_krylov : L_rot_E * C_rot = C_rot * companion c_rot_E := by
  decide

private theorem C_rot_mul_adj :
    C_rot * C_rot_adj = (⟨3, 0⟩ : Eisenstein) • (1 : Matrix (Fin 8) (Fin 8) Eisenstein) := by
  decide

/-- For any `w : ℂ` with `w^2 + w + 1 = 0`, the complex Bloch matrix
`A8 + w • B8 + (-1 - w) • B8ᵀ` has characteristic polynomial `(X^2 - X - 1) * Q_rot`. -/
theorem charpoly_L_rot_C (w : ℂ) (hw : w ^ 2 + w + 1 = 0) :
    (A8.map (Int.castRingHom ℂ) +
      w • B8.map (Int.castRingHom ℂ) +
      (-1 - w) • (B8.map (Int.castRingHom ℂ))ᵀ).charpoly =
    (polyPhi * Q_rot).map (Int.castRingHom ℂ) := by
  let φ := Eisenstein.toComplex w hw
  have hM : L_rot_E.map φ =
      A8.map (Int.castRingHom ℂ) +
        w • B8.map (Int.castRingHom ℂ) +
        (-1 - w) • (B8.map (Int.castRingHom ℂ))ᵀ := by
    ext i j
    simp only [L_rot_E, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.transpose_apply]
    rw [map_add, map_add, map_mul, map_mul]
    have h1 : ∀ z : ℤ, φ (Eisenstein.ofIntHom z) = (Int.castRingHom ℂ) z := by
      intro z; simp [φ, Eisenstein.toComplex, Eisenstein.ofIntHom]
    have h2 : φ Eisenstein.omega = w := by simp [φ, Eisenstein.toComplex, Eisenstein.omega]
    have h3 : φ ⟨-1, -1⟩ = -1 - w := by simp [φ, Eisenstein.toComplex]; ring
    rw [h1, h1, h1, h2, h3]
  rw [← hM]
  have hmul : (L_rot_E.map φ) * (C_rot.map φ) = (C_rot.map φ) * ((companion c_rot_E).map φ) := by
    rw [← Matrix.map_mul, ← Matrix.map_mul, L_rot_krylov]
  have hinv : (C_rot.map φ) * (C_rot_adj.map φ) = (3 : ℂ) • (1 : Matrix (Fin 8) (Fin 8) ℂ) := by
    rw [← Matrix.map_mul, C_rot_mul_adj]
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> simp [φ, Eisenstein.toComplex]
  have hdet : (C_rot.map φ).det ≠ 0 := by
    intro h0
    have h := congrArg Matrix.det hinv
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_smul, Matrix.det_one, Fintype.card_fin] at h
    norm_num at h
  rw [Matrix.charpoly_eq_of_mul_eq_mul hdet hmul]
  have hcomp : (companion c_rot_E).map φ = (companion c_rot_Z).map (Int.castRingHom ℂ) := by
    ext i j
    simp only [Matrix.map_apply, companion, c_rot_E]
    split_ifs <;> simp [φ, Eisenstein.toComplex, Eisenstein.ofInt]
  rw [hcomp, Matrix.charpoly_map, charpoly_companion, ← P_rot_eq]
  congr 1
  rw [Fin.sum_univ_eight]
  change X ^ 8 - (C (-1 : ℤ) * X ^ 0 + C (-2 : ℤ) * X ^ 1 + C (15 : ℤ) * X ^ 2 +
    C (41 : ℤ) * X ^ 3 + C (11 : ℤ) * X ^ 4 + C (-31 : ℤ) * X ^ 5 +
    C (-7 : ℤ) * X ^ 6 + C (8 : ℤ) * X ^ 7) = P_rot
  unfold P_rot
  simp only [map_neg, map_ofNat, map_one]
  ring

/-! ### Part 3: Block-diagonalization of `L24` over `ℂ` and exact charpoly over `ℤ[X]` -/

/-- Primitive cube root of unity `ω = -1/2 + (√3/2) * I` in `ℂ`. -/
noncomputable def ωC : ℂ := ⟨-(1 / 2 : ℝ), Real.sqrt 3 / 2⟩

lemma ωC_sq_add : ωC ^ 2 + ωC + 1 = 0 := by
  apply Complex.ext
  · simp [ωC, sq]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  · simp [ωC, sq]; ring

lemma ωC_cube : ωC ^ 3 = 1 := by
  linear_combination (ωC - 1) * ωC_sq_add

lemma ωC_sq_eq : (ωC ^ 2) ^ 2 + ωC ^ 2 + 1 = 0 := by
  linear_combination ωC * ωC_cube + ωC_sq_add

/-- Block-diagonal 24 × 24 matrix with three 8 × 8 diagonal blocks `(D0, D1, D2)`. -/
def blockDiag3 {R : Type*} [Zero R] (D0 D1 D2 : Matrix (Fin 8) (Fin 8) R) :
    Matrix (Fin 24) (Fin 24) R :=
  fun i j =>
    if blockOf i = blockOf j then
      if blockOf i = 0 then D0 (offOf i) (offOf j)
      else if blockOf i = 1 then D1 (offOf i) (offOf j)
      else D2 (offOf i) (offOf j)
    else 0

/-- 24 × 24 block DFT matrix `F_dft` (tensored `3 × 3` Vandermonde with `I_8`). -/
noncomputable def F_dft : Matrix (Fin 24) (Fin 24) ℂ :=
  fun i j =>
    if offOf i = offOf j then
      ωC ^ ((blockOf i).val * (blockOf j).val)
    else 0

/-- Conjugate-transpose (unscaled inverse) `F_dft_inv3` with `F_dft * F_dft_inv3 = 3 • 1`. -/
noncomputable def F_dft_inv3 : Matrix (Fin 24) (Fin 24) ℂ :=
  fun i j =>
    if offOf i = offOf j then
      ωC ^ ((3 - ((blockOf i).val * (blockOf j).val) % 3) % 3)
    else 0

private lemma F_dft_mul_inv3 : F_dft * F_dft_inv3 = (3 : ℂ) • (1 : Matrix (Fin 24) (Fin 24) ℂ) := by
  ext i j
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  have hsplit : ∑ k : Fin 24, F_dft i k * F_dft_inv3 k j =
      (∑ r : Fin 8, F_dft i ⟨r.val, by omega⟩ * F_dft_inv3 ⟨r.val, by omega⟩ j) +
      (∑ r : Fin 8, F_dft i ⟨8 + r.val, by omega⟩ * F_dft_inv3 ⟨8 + r.val, by omega⟩ j) +
      (∑ r : Fin 8, F_dft i ⟨16 + r.val, by omega⟩ * F_dft_inv3 ⟨16 + r.val, by omega⟩ j) := by
    have h1 : (Finset.univ : Finset (Fin 24)) =
        (Finset.univ.image (fun r : Fin 8 => (⟨r.val, by omega⟩ : Fin 24))) ∪
        (Finset.univ.image (fun r : Fin 8 => (⟨8 + r.val, by omega⟩ : Fin 24))) ∪
        (Finset.univ.image (fun r : Fin 8 => (⟨16 + r.val, by omega⟩ : Fin 24))) := by
      decide
    rw [h1, Finset.sum_union (by decide), Finset.sum_union (by decide),
      Finset.sum_image (by intro a _ b _ h; exact Fin.ext (by simpa [Fin.ext_iff] using h)),
      Finset.sum_image (by intro a _ b _ h; have := congrArg Fin.val h; dsimp at this; exact Fin.ext (by omega)),
      Finset.sum_image (by intro a _ b _ h; have := congrArg Fin.val h; dsimp at this; exact Fin.ext (by omega))]
  rw [hsplit]
  have hb0 : ∀ r : Fin 8, blockOf ⟨r.val, by omega⟩ = 0 := fun r => Fin.ext (Nat.div_eq_of_lt r.isLt)
  have hb1 : ∀ r : Fin 8, blockOf ⟨8 + r.val, by omega⟩ = 1 := fun r => Fin.ext (by dsimp [blockOf]; omega)
  have hb2 : ∀ r : Fin 8, blockOf ⟨16 + r.val, by omega⟩ = 2 := fun r => Fin.ext (by dsimp [blockOf]; omega)
  have ho0 : ∀ r : Fin 8, offOf ⟨r.val, by omega⟩ = r := fun r => Fin.ext (Nat.mod_eq_of_lt r.isLt)
  have ho1 : ∀ r : Fin 8, offOf ⟨8 + r.val, by omega⟩ = r := fun r => Fin.ext (by dsimp [offOf]; omega)
  have ho2 : ∀ r : Fin 8, offOf ⟨16 + r.val, by omega⟩ = r := fun r => Fin.ext (by dsimp [offOf]; omega)
  by_cases hoff : offOf i = offOf j
  · simp only [F_dft, F_dft_inv3, hb0, hb1, hb2, ho0, ho1, ho2, hoff]
    have hcollapse : ∀ a b : ℂ,
        ∑ r : Fin 8, (if offOf j = r then a else 0) * (if r = offOf j then b else 0) = a * b := by
      intro a b
      rw [Finset.sum_eq_single (offOf j)]
      · simp
      · intro r _ hr; simp [hr, hr.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hcollapse, hcollapse, hcollapse]
    have hbi : blockOf i = 0 ∨ blockOf i = 1 ∨ blockOf i = 2 := by have := (blockOf i).isLt; omega
    have hbj : blockOf j = 0 ∨ blockOf j = 1 ∨ blockOf j = 2 := by have := (blockOf j).isLt; omega
    have h2 : ωC ^ 2 = -1 - ωC := by linear_combination ωC_sq_add
    have h3 : ωC ^ 3 = 1 := ωC_cube
    have h4 : ωC ^ 4 = ωC := by linear_combination ωC * ωC_cube
    have h5 : ωC ^ 5 = -1 - ωC := by linear_combination ωC ^ 2 * ωC_cube + ωC_sq_add
    have h6 : ωC ^ 6 = 1 := by linear_combination (ωC ^ 3 + 1) * (ωC_cube - 1)
    rcases hbi with hi | hi | hi <;> rcases hbj with hj | hj | hj
    · have hij : i = j := by
        apply Fin.ext; have h1 := congrArg Fin.val hi; have h2 := congrArg Fin.val hj
        have h3 := congrArg Fin.val hoff; dsimp [blockOf, offOf] at h1 h2 h3; omega
      simp [hi, hj, hij]; ring
    · have hij : i ≠ j := fun h => by rw [h, hj] at hi; exact absurd hi (by decide)
      simp only [hi, hj, hij, ↓reduceIte, mul_zero, Fin.val_zero, Fin.val_one, Fin.val_two]
      ring_nf; simp only [h2, h3, h4, h5, h6]; ring
    · have hij : i ≠ j := fun h => by rw [h, hj] at hi; exact absurd hi (by decide)
      simp only [hi, hj, hij, ↓reduceIte, mul_zero, Fin.val_zero, Fin.val_one, Fin.val_two]
      ring_nf; simp only [h2, h3, h4, h5, h6]; ring
    · have hij : i ≠ j := fun h => by rw [h, hj] at hi; exact absurd hi (by decide)
      simp only [hi, hj, hij, ↓reduceIte, mul_zero, Fin.val_zero, Fin.val_one, Fin.val_two]
      ring_nf; simp only [h2, h3, h4, h5, h6]; ring
    · have hij : i = j := by
        apply Fin.ext; have h1 := congrArg Fin.val hi; have h2 := congrArg Fin.val hj
        have h3 := congrArg Fin.val hoff; dsimp [blockOf, offOf] at h1 h2 h3; omega
      simp only [hi, hj, hij, ↓reduceIte, mul_one, Fin.val_zero, Fin.val_one, Fin.val_two]
      ring_nf; simp only [h2, h3, h4, h5, h6]; ring
    · have hij : i ≠ j := fun h => by rw [h, hj] at hi; exact absurd hi (by decide)
      simp only [hi, hj, hij, ↓reduceIte, mul_zero, Fin.val_zero, Fin.val_one, Fin.val_two]
      ring_nf; simp only [h2, h3, h4, h5, h6]; ring
    · have hij : i ≠ j := fun h => by rw [h, hj] at hi; exact absurd hi (by decide)
      simp only [hi, hj, hij, ↓reduceIte, mul_zero, Fin.val_zero, Fin.val_one, Fin.val_two]
      ring_nf; simp only [h2, h3, h4, h5, h6]; ring
    · have hij : i ≠ j := fun h => by rw [h, hj] at hi; exact absurd hi (by decide)
      simp only [hi, hj, hij, ↓reduceIte, mul_zero, Fin.val_zero, Fin.val_one, Fin.val_two]
      ring_nf; simp only [h2, h3, h4, h5, h6]; ring
    · have hij : i = j := by
        apply Fin.ext; have h1 := congrArg Fin.val hi; have h2 := congrArg Fin.val hj
        have h3 := congrArg Fin.val hoff; dsimp [blockOf, offOf] at h1 h2 h3; omega
      simp only [hi, hj, hij, ↓reduceIte, mul_one, Fin.val_zero, Fin.val_one, Fin.val_two]
      ring_nf; simp only [h2, h3, h4, h5, h6]; ring
  · have hij : i ≠ j := fun h => hoff (congrArg offOf h)
    simp only [F_dft, F_dft_inv3, hb0, hb1, hb2, ho0, ho1, ho2, hij, ↓reduceIte, mul_zero]
    have hz : ∀ a b : ℂ,
        ∑ r : Fin 8, (if offOf i = r then a else 0) * (if r = offOf j then b else 0) = 0 := by
      intro a b
      refine Finset.sum_eq_zero fun r _ => ?_
      by_cases h1 : offOf i = r
      · have h2 : r ≠ offOf j := fun h => hoff (h1.trans h)
        simp [h1, h2]
      · simp [h1]
    rw [hz, hz, hz]; ring

private lemma F_dft_det_ne_zero : F_dft.det ≠ 0 := by
  intro h0
  have h := congrArg Matrix.det F_dft_mul_inv3
  rw [Matrix.det_mul, h0, zero_mul, Matrix.det_smul, Matrix.det_one, Fintype.card_fin] at h
  norm_num at h

/-- Block-diagonalization identity `L24_C * F_dft = F_dft * blockDiag3(L_triv, L_rot(ω), L_rot(ω²))`. -/
private theorem L24_C_mul_F_dft :
    let AC := A8.map (Int.castRingHom ℂ)
    let BC := B8.map (Int.castRingHom ℂ)
    let D0 := AC + BC + BCᵀ
    let D1 := AC + ωC • BC + (-1 - ωC) • BCᵀ
    let D2 := AC + (ωC ^ 2) • BC + (-1 - ωC ^ 2) • BCᵀ
    L24.map (Int.castRingHom ℂ) * F_dft = F_dft * blockDiag3 D0 D1 D2 := by
  intro AC BC D0 D1 D2
  have hL : L24.map (Int.castRingHom ℂ) = blockCirc3 AC BC BCᵀ := by
    rw [L24_eq_blockCirc3]
    ext i j
    simp only [Matrix.map_apply, blockCirc3, AC, BC, Matrix.transpose_apply]
    split_ifs <;> rfl
  rw [hL]
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply]
  have hsplit : ∀ f : Fin 24 → ℂ, ∑ k : Fin 24, f k =
      (∑ r : Fin 8, f ⟨r.val, by omega⟩) +
      (∑ r : Fin 8, f ⟨8 + r.val, by omega⟩) +
      (∑ r : Fin 8, f ⟨16 + r.val, by omega⟩) := by
    intro f
    have h1 : (Finset.univ : Finset (Fin 24)) =
        (Finset.univ.image (fun r : Fin 8 => (⟨r.val, by omega⟩ : Fin 24))) ∪
        (Finset.univ.image (fun r : Fin 8 => (⟨8 + r.val, by omega⟩ : Fin 24))) ∪
        (Finset.univ.image (fun r : Fin 8 => (⟨16 + r.val, by omega⟩ : Fin 24))) := by
      decide
    rw [h1, Finset.sum_union (by decide), Finset.sum_union (by decide),
      Finset.sum_image (by intro a _ b _ h; exact Fin.ext (by simpa [Fin.ext_iff] using h)),
      Finset.sum_image (by intro a _ b _ h; have := congrArg Fin.val h; dsimp at this; exact Fin.ext (by omega)),
      Finset.sum_image (by intro a _ b _ h; have := congrArg Fin.val h; dsimp at this; exact Fin.ext (by omega))]
  rw [hsplit, hsplit]
  have hb0 : ∀ r : Fin 8, blockOf ⟨r.val, by omega⟩ = 0 := fun r => Fin.ext (Nat.div_eq_of_lt r.isLt)
  have hb1 : ∀ r : Fin 8, blockOf ⟨8 + r.val, by omega⟩ = 1 := fun r => Fin.ext (by dsimp [blockOf]; omega)
  have hb2 : ∀ r : Fin 8, blockOf ⟨16 + r.val, by omega⟩ = 2 := fun r => Fin.ext (by dsimp [blockOf]; omega)
  have ho0 : ∀ r : Fin 8, offOf ⟨r.val, by omega⟩ = r := fun r => Fin.ext (Nat.mod_eq_of_lt r.isLt)
  have ho1 : ∀ r : Fin 8, offOf ⟨8 + r.val, by omega⟩ = r := fun r => Fin.ext (by dsimp [offOf]; omega)
  have ho2 : ∀ r : Fin 8, offOf ⟨16 + r.val, by omega⟩ = r := fun r => Fin.ext (by dsimp [offOf]; omega)
  have hpick_R : ∀ (M : Matrix (Fin 8) (Fin 8) ℂ) (c : ℂ),
      ∑ r : Fin 8, M (offOf i) r * (if r = offOf j then c else 0) = M (offOf i) (offOf j) * c := by
    intro M c
    rw [Finset.sum_eq_single (offOf j)]
    · simp
    · intro r _ hr; simp [hr]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hpick_L : ∀ (c : ℂ) (M : Matrix (Fin 8) (Fin 8) ℂ),
      ∑ r : Fin 8, (if offOf i = r then c else 0) * M r (offOf j) = c * M (offOf i) (offOf j) := by
    intro c M
    rw [Finset.sum_eq_single (offOf i)]
    · simp
    · intro r _ hr; simp [hr.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hbi : blockOf i = 0 ∨ blockOf i = 1 ∨ blockOf i = 2 := by have := (blockOf i).isLt; omega
  have hbj : blockOf j = 0 ∨ blockOf j = 1 ∨ blockOf j = 2 := by have := (blockOf j).isLt; omega
  have h2 : ωC ^ 2 = -1 - ωC := by linear_combination ωC_sq_add
  have h3 : ωC ^ 3 = 1 := ωC_cube
  have h4 : ωC ^ 4 = ωC := by linear_combination ωC * ωC_cube
  have h5 : ωC ^ 5 = -1 - ωC := by linear_combination ωC ^ 2 * ωC_cube + ωC_sq_add
  have h6 : ωC ^ 6 = 1 := by linear_combination (ωC ^ 3 + 1) * (ωC_cube - 1)
  rcases hbi with hi | hi | hi <;> rcases hbj with hj | hj | hj <;>
    (simp only [blockCirc3, blockDiag3, F_dft, hi, hj, hb0, hb1, hb2, ho0, ho1, ho2,
      Fin.val_zero, Fin.val_one, Fin.val_two,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceMod, Nat.reduceMul, Nat.reduceEqDiff,
      show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
      show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
      show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide,
      ↓reduceIte, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add,
      hpick_R, hpick_L];
     dsimp only [D0, D1, D2];
     simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul];
     ring_nf;
     try simp only [h2, h3, h4, h6];
     try ring)

/-- Characteristic polynomial of `blockDiag3 D0 D1 D2` equals the product of the three block charpolys. -/
private theorem charpoly_blockDiag3 {R : Type*} [CommRing R]
    (D0 D1 D2 : Matrix (Fin 8) (Fin 8) R) :
    (blockDiag3 D0 D1 D2).charpoly = D0.charpoly * D1.charpoly * D2.charpoly := by
  let e : Fin 24 ≃ (Fin 8 ⊕ (Fin 8 ⊕ Fin 8)) :=
    { toFun := fun i =>
        if h0 : i.val < 8 then Sum.inl ⟨i.val, h0⟩
        else if h1 : i.val < 16 then Sum.inr (Sum.inl ⟨i.val - 8, by omega⟩)
        else Sum.inr (Sum.inr ⟨i.val - 16, by omega⟩)
      invFun := fun s =>
        match s with
        | Sum.inl r => ⟨r.val, by omega⟩
        | Sum.inr (Sum.inl r) => ⟨8 + r.val, by omega⟩
        | Sum.inr (Sum.inr r) => ⟨16 + r.val, by omega⟩
      left_inv := fun i => by
        dsimp
        split_ifs <;> apply Fin.ext <;> dsimp <;> omega
      right_inv := fun s => by
        rcases s with r | (r | r)
        · simp [r.isLt]
        · have : ¬ (8 + r.val < 8) := by omega
          have : 8 + r.val < 16 := by omega
          simp [‹¬ (8 + r.val < 8)›, ‹8 + r.val < 16›]
        · have : ¬ (16 + r.val < 8) := by omega
          have : ¬ (16 + r.val < 16) := by omega
          simp [‹¬ (16 + r.val < 8)›, ‹¬ (16 + r.val < 16)›] }
  rw [← Matrix.charpoly_reindex e]
  have hb0 : ∀ r : Fin 8, blockOf ⟨r.val, by omega⟩ = 0 := fun r => Fin.ext (Nat.div_eq_of_lt r.isLt)
  have hb1 : ∀ r : Fin 8, blockOf ⟨8 + r.val, by omega⟩ = 1 := fun r => Fin.ext (by dsimp [blockOf]; omega)
  have hb2 : ∀ r : Fin 8, blockOf ⟨16 + r.val, by omega⟩ = 2 := fun r => Fin.ext (by dsimp [blockOf]; omega)
  have ho0 : ∀ r : Fin 8, offOf ⟨r.val, by omega⟩ = r := fun r => Fin.ext (Nat.mod_eq_of_lt r.isLt)
  have ho1 : ∀ r : Fin 8, offOf ⟨8 + r.val, by omega⟩ = r := fun r => Fin.ext (by dsimp [offOf]; omega)
  have ho2 : ∀ r : Fin 8, offOf ⟨16 + r.val, by omega⟩ = r := fun r => Fin.ext (by dsimp [offOf]; omega)
  have hre : Matrix.reindex e e (blockDiag3 D0 D1 D2) =
      Matrix.fromBlocks D0 0 0 (Matrix.fromBlocks D1 0 0 D2) := by
    ext x y
    rcases x with r | (r | r) <;> rcases y with c | (c | c) <;>
      simp [e, blockDiag3, hb0, hb1, hb2, ho0, ho1, ho2, Matrix.fromBlocks]
  rw [hre, Matrix.charpoly_fromBlocks_zero₁₂, Matrix.charpoly_fromBlocks_zero₁₂, mul_assoc]

/-- Exact characteristic polynomial of `L24` over `ℂ[X]`. -/
theorem charpoly_L24_C :
    (L24.map (Int.castRingHom ℂ)).charpoly =
      (polyPhi ^ 3 * Q_triv * Q_rot ^ 2).map (Int.castRingHom ℂ) := by
  rw [Matrix.charpoly_eq_of_mul_eq_mul F_dft_det_ne_zero L24_C_mul_F_dft, charpoly_blockDiag3]
  have hD0 : A8.map (Int.castRingHom ℂ) + B8.map (Int.castRingHom ℂ) +
      (B8.map (Int.castRingHom ℂ))ᵀ = L_triv.map (Int.castRingHom ℂ) := by
    ext i j; simp [L_triv]
  rw [hD0, Matrix.charpoly_map, charpoly_L_triv,
    charpoly_L_rot_C ωC ωC_sq_add, charpoly_L_rot_C (ωC ^ 2) ωC_sq_eq]
  simp only [Polynomial.map_mul, Polynomial.map_pow]
  ring

/-- Exact characteristic polynomial of `L24` over `ℤ[X]`. -/
theorem charpoly_L24_Z :
    L24.charpoly = polyPhi ^ 3 * Q_triv * Q_rot ^ 2 := by
  have h := charpoly_L24_C
  rw [Matrix.charpoly_map] at h
  exact Polynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective h

/-- Exact characteristic polynomial of `L24` over `ℝ[X]`. -/
theorem charpoly_L24_R :
    (L24.map (Int.castRingHom ℝ)).charpoly =
      (polyPhi ^ 3 * Q_triv * Q_rot ^ 2).map (Int.castRingHom ℝ) := by
  rw [Matrix.charpoly_map, charpoly_L24_Z]

/-- `det(L24) = 1` (unimodularity of the connection matrix). -/
theorem det_L24 : L24.det = 1 := by
  rw [Matrix.det_eq_sign_charpoly_coeff, Polynomial.coeff_zero_eq_eval_zero, charpoly_L24_Z]
  have hev : (polyPhi ^ 3 * Q_triv * Q_rot ^ 2).eval 0 = 1 := by
    unfold polyPhi Q_triv Q_rot
    norm_num
  rw [hev]
  decide

end KnillCounterexample
