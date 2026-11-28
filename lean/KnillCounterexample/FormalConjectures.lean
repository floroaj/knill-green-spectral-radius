import KnillCounterexample.Main
import Mathlib.AlgebraicTopology.SimplicialComplex.Basic

/-!
# Bridge to the `google-deepmind/formal-conjectures` statement format

`formal_conjectures_draft/GreenSpectralRadius.lean` states the spectral-radius reading (R2) of
Knill's Question 10.2 (B) and his power-positivity remark for arbitrary finite complexes
`K : PreAbstractSimplicialComplex (Fin n)`, with the connection matrix indexed by the faces of `K`.

This file repeats the definitions of that draft verbatim (namespace `Knill.GreenSpectralRadius`)
and proves its three statements from the `G24` theorems of `KnillCounterexample.Main`, by
transporting them along the bijection `S24 : Fin 24 ≃ faces of K24`.
-/

namespace Knill.GreenSpectralRadius

/-- Connection matrix indexed by the faces of the complex: the entry at `(σ, τ)` is `1` if
`σ ∩ τ ≠ ∅` and `0` otherwise. -/
noncomputable def connectionMatrix (n : ℕ)
    (K : PreAbstractSimplicialComplex (Fin n)) :
    Matrix {σ : Finset (Fin n) // σ ∈ K} {σ : Finset (Fin n) // σ ∈ K} ℝ := by
  classical
  exact fun σ τ => if Disjoint σ.val τ.val then 0 else 1

/-- The 1-skeleton of `K`: the graph on the vertices of `K` in which two distinct vertices are
adjacent when they span a face. -/
def oneSkeleton (n : ℕ) (K : PreAbstractSimplicialComplex (Fin n)) :
    SimpleGraph {v : Fin n // ({v} : Finset (Fin n)) ∈ K} :=
  SimpleGraph.fromRel fun u v => ({u.val, v.val} : Finset (Fin n)) ∈ K

/-- `K` is a flag (Whitney, clique) complex: every nonempty set of vertices whose pairs are
faces is a face. -/
def IsFlag (n : ℕ) (K : PreAbstractSimplicialComplex (Fin n)) : Prop :=
  ∀ s : Finset (Fin n), s.Nonempty →
    (∀ u ∈ s, ∀ v ∈ s, ({u, v} : Finset (Fin n)) ∈ K) → s ∈ K

/-- The number of eigenvalues of the Green matrix `g = L⁻¹`, counted with algebraic
multiplicity, whose absolute value equals the spectral radius of `g`. The Green matrix is real
symmetric, so these eigenvalues are `ρ` and `-ρ`. -/
noncomputable def spectralRadiusMultiplicity (n : ℕ)
    (K : PreAbstractSimplicialComplex (Fin n)) : ℕ := by
  classical
  letI := Fintype.ofFinite {σ : Finset (Fin n) // σ ∈ K}
  let g := (connectionMatrix n K)⁻¹
  let ρ := sSup ((fun μ : ℝ => |μ|) '' spectrum ℝ g)
  exact g.charpoly.rootMultiplicity ρ + g.charpoly.rootMultiplicity (-ρ)

/-- Some positive power of the Green matrix `g = L⁻¹` is similar over `ℝ` to a matrix with
positive entries. -/
def HasPositiveGreenPower (n : ℕ) (K : PreAbstractSimplicialComplex (Fin n)) : Prop := by
  classical
  letI := Fintype.ofFinite {σ : Finset (Fin n) // σ ∈ K}
  exact ∃ m : ℕ, 1 ≤ m ∧
    ∃ P : Matrix {σ : Finset (Fin n) // σ ∈ K} {σ : Finset (Fin n) // σ ∈ K} ℝ,
      IsUnit P ∧ ∀ σ τ, 0 < (P⁻¹ * (connectionMatrix n K)⁻¹ ^ m * P) σ τ

end Knill.GreenSpectralRadius

namespace KnillCounterexample

open Matrix Polynomial Knill.GreenSpectralRadius

/-! ### `G24` as a `PreAbstractSimplicialComplex` -/

/-- The complex `G24` as a `PreAbstractSimplicialComplex (Fin 9)`. -/
def K24 : PreAbstractSimplicialComplex (Fin 9) where
  faces := {s | s ∈ G24}
  isRelLowerSet_faces := by
    intro s hs
    obtain ⟨hne, hdown⟩ := G24_isSimplicialComplex s hs
    exact ⟨hne, fun t hts ht => hdown t ht hts⟩

theorem mem_K24 {s : Finset (Fin 9)} : s ∈ K24 ↔ s ∈ G24 := Iff.rfl

/-- The enumeration `S24` as a bijection from `Fin 24` onto the faces of `K24`. -/
noncomputable def e24 : Fin 24 ≃ {σ : Finset (Fin 9) // σ ∈ K24} :=
  Equiv.ofBijective
    (fun i => ⟨S24 i, mem_K24.mpr (Finset.mem_image_of_mem S24 (Finset.mem_univ i))⟩)
    ⟨fun i j h => S24_injective (congrArg Subtype.val h),
     fun ⟨s, hs⟩ => by
       obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (mem_K24.mp hs)
       exact ⟨i, rfl⟩⟩

theorem e24_val (i : Fin 24) : (e24 i).val = S24 i := rfl

theorem connectionMatrix_K24 (i j : Fin 24) :
    connectionMatrix 9 K24 (e24 i) (e24 j) = L24_R i j := by
  simp only [connectionMatrix, L24_R, L24, Matrix.map_apply, e24_val]
  by_cases h : (S24 i ∩ S24 j).Nonempty
  · have hd : ¬ Disjoint (S24 i) (S24 j) := by
      rwa [Finset.not_disjoint_iff_nonempty_inter]
    simp [h, hd]
  · have hd : Disjoint (S24 i) (S24 j) := by
      rw [Finset.disjoint_iff_inter_eq_empty]
      exact Finset.not_nonempty_iff_eq_empty.mp h
    simp [h, hd]

/-- The connection matrix of `K24` is `L24`, reindexed along `e24`. -/
theorem connectionMatrix_K24_eq : connectionMatrix 9 K24 = reindex e24 e24 L24_R := by
  ext σ τ
  obtain ⟨i, rfl⟩ := e24.surjective σ
  obtain ⟨j, rfl⟩ := e24.surjective τ
  simp [connectionMatrix_K24]

/-! ### Spectral data of `g24_R` in characteristic-polynomial form -/

theorem exists_eigenvalue_eq_muStar :
    ∃ i : Fin 24, g24_R_isHermitian.eigenvalues i = muStar := by
  have hne : (Finset.univ.filter
      (fun i : Fin 24 => g24_R_isHermitian.eigenvalues i = muStar)).Nonempty := by
    rw [← Finset.card_pos, g24_R_muStar_mult_eq_two]
    norm_num
  obtain ⟨i, hi⟩ := hne
  exact ⟨i, (Finset.mem_filter.mp hi).2⟩

/-- The spectral radius of `g24_R` is `muStar`. -/
theorem sSup_abs_spectrum_g24_R :
    sSup ((fun μ : ℝ => |μ|) '' spectrum ℝ g24_R) = muStar := by
  rw [g24_R_isHermitian.spectrum_real_eq_range_eigenvalues]
  apply IsGreatest.csSup_eq
  constructor
  · obtain ⟨i, hi⟩ := exists_eigenvalue_eq_muStar
    refine ⟨_, ⟨i, rfl⟩, ?_⟩
    show |g24_R_isHermitian.eigenvalues i| = muStar
    rw [hi, abs_of_pos muStar_pos]
  · rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact g24_R_eig_abs_le_muStar i

theorem g24_R_charpoly_roots :
    g24_R.charpoly.roots = Multiset.map g24_R_isHermitian.eigenvalues Finset.univ.val := by
  simpa [Function.comp_def] using g24_R_isHermitian.roots_charpoly_eq_eigenvalues

/-- `muStar` is a root of the characteristic polynomial of `g24_R` of multiplicity exactly 2. -/
theorem g24_R_charpoly_rootMultiplicity_muStar :
    g24_R.charpoly.rootMultiplicity muStar = 2 := by
  classical
  have hcount :
      (Finset.univ.filter (fun i : Fin 24 => g24_R_isHermitian.eigenvalues i = muStar)).card =
      Multiset.count muStar (Multiset.map g24_R_isHermitian.eigenvalues Finset.univ.val) := by
    rw [Multiset.count_map, Finset.card_def, Finset.filter_val]
    congr 1
    exact Multiset.filter_congr fun i _ => eq_comm
  rw [← Polynomial.count_roots, g24_R_charpoly_roots, ← hcount, g24_R_muStar_mult_eq_two]

/-- `-muStar` is not an eigenvalue of `g24_R`. -/
theorem g24_R_charpoly_rootMultiplicity_neg_muStar :
    g24_R.charpoly.rootMultiplicity (-muStar) = 0 := by
  apply Polynomial.rootMultiplicity_eq_zero
  intro hroot
  have hmem : -muStar ∈ g24_R.charpoly.roots :=
    (Polynomial.mem_roots (Matrix.charpoly_monic g24_R).ne_zero).mpr hroot
  rw [g24_R_charpoly_roots, Multiset.mem_map] at hmem
  obtain ⟨i, -, hi⟩ := hmem
  have habs : |g24_R_isHermitian.eigenvalues i| = muStar := by
    rw [hi, abs_neg, abs_of_pos muStar_pos]
  have heq := (g24_R_eig_abs_eq_muStar_iff i).mp habs
  linarith [muStar_pos]

/-! ### Transport along an arbitrary reindexing of `Fin 24` -/

section Reindex

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem inv_reindex_L24_R (e : Fin 24 ≃ ι) :
    (reindex e e L24_R)⁻¹ = reindex e e g24_R := by
  rw [Matrix.inv_reindex, Matrix.inv_eq_right_inv L24_R_mul_g24_R]

theorem spectrum_reindex (e : Fin 24 ≃ ι) (A : Matrix (Fin 24) (Fin 24) ℝ) :
    spectrum ℝ (reindex e e A) = spectrum ℝ A := by
  have h := AlgEquiv.spectrum_eq (Matrix.reindexAlgEquiv ℝ ℝ e) A
  rwa [Matrix.coe_reindexAlgEquiv] at h

theorem spectralRadiusMultiplicity_reindex (e : Fin 24 ≃ ι) (M : Matrix ι ι ℝ)
    (hM : M = reindex e e L24_R) :
    M⁻¹.charpoly.rootMultiplicity (sSup ((fun μ : ℝ => |μ|) '' spectrum ℝ M⁻¹)) +
      M⁻¹.charpoly.rootMultiplicity (-sSup ((fun μ : ℝ => |μ|) '' spectrum ℝ M⁻¹)) = 2 := by
  subst hM
  rw [inv_reindex_L24_R, spectrum_reindex, Matrix.charpoly_reindex, sSup_abs_spectrum_g24_R,
    g24_R_charpoly_rootMultiplicity_muStar, g24_R_charpoly_rootMultiplicity_neg_muStar]

theorem not_positive_power_reindex (e : Fin 24 ≃ ι) (M : Matrix ι ι ℝ)
    (hM : M = reindex e e L24_R) (m : ℕ) (hm : 1 ≤ m) (P : Matrix ι ι ℝ) (hP : IsUnit P) :
    ¬ ∀ σ τ, 0 < (P⁻¹ * M⁻¹ ^ m * P) σ τ := by
  subst hM
  intro hpos
  let φ : Matrix ι ι ℝ ≃ₐ[ℝ] Matrix (Fin 24) (Fin 24) ℝ := Matrix.reindexAlgEquiv ℝ ℝ e.symm
  refine g24_pow_not_similar_to_positive m hm (φ P) (hP.map φ) ?_
  intro i j
  have h1 : (φ P)⁻¹ = φ P⁻¹ := by
    simp only [φ, Matrix.coe_reindexAlgEquiv, Matrix.inv_reindex]
  have h2 : g24_R = φ (reindex e e L24_R)⁻¹ := by
    rw [inv_reindex_L24_R]
    ext a b
    simp [φ]
  rw [h1, h2, ← map_pow, ← map_mul, ← map_mul]
  simpa [φ] using hpos (e i) (e j)

end Reindex

/-! ### The three statements for `K24` -/

theorem isFlag_K24 : IsFlag 9 K24 := by
  intro s hs hpair
  refine mem_K24.mpr ((G24_isWhitneyComplex s).mpr ⟨hs, ?_⟩)
  intro u hu v hv huv
  exact ⟨huv, mem_K24.mp (hpair u (Finset.mem_coe.mp hu) v (Finset.mem_coe.mp hv))⟩

theorem singleton_mem_G24 : ∀ v : Fin 9, ({v} : Finset (Fin 9)) ∈ G24 := by decide

theorem oneSkeleton_K24_connected : (oneSkeleton 9 K24).Connected := by
  let f : graph24 →g oneSkeleton 9 K24 :=
    { toFun := fun v => ⟨v, mem_K24.mpr (singleton_mem_G24 v)⟩
      map_rel' := by
        intro a b hab
        have hab' : a ≠ b ∧ ({a, b} : Finset (Fin 9)) ∈ G24 := hab
        rw [oneSkeleton, SimpleGraph.fromRel_adj]
        exact ⟨fun h => hab'.1 (congrArg Subtype.val h), Or.inl (mem_K24.mpr hab'.2)⟩ }
  exact graph24_connected.map f (fun ⟨v, _⟩ => ⟨v, rfl⟩)

theorem spectralRadiusMultiplicity_K24 : spectralRadiusMultiplicity 9 K24 = 2 := by
  classical
  let _ : Fintype {σ : Finset (Fin 9) // σ ∈ K24} := Fintype.ofFinite _
  exact spectralRadiusMultiplicity_reindex e24 _ connectionMatrix_K24_eq

theorem not_hasPositiveGreenPower_K24 : ¬ HasPositiveGreenPower 9 K24 := by
  classical
  let _ : Fintype {σ : Finset (Fin 9) // σ ∈ K24} := Fintype.ofFinite _
  rintro ⟨m, hm, P, hP, hpos⟩
  exact not_positive_power_reindex e24 _ connectionMatrix_K24_eq m hm P hP hpos

end KnillCounterexample

namespace Knill.GreenSpectralRadius

open KnillCounterexample

/-- **Statement 1 of the draft.** The spectral-radius eigenvalue of the Green matrix of a
connected complex is not always simple. -/
theorem questionB_spectralRadius :
    ¬ ∀ (n : ℕ) (K : PreAbstractSimplicialComplex (Fin n)),
      (oneSkeleton n K).Connected → spectralRadiusMultiplicity n K = 1 := by
  intro h
  have h2 := h 9 K24 oneSkeleton_K24_connected
  rw [spectralRadiusMultiplicity_K24] at h2
  exact absurd h2 (by decide)

/-- **Statement 2 of the draft.** The same holds within connected flag complexes. -/
theorem questionB_spectralRadius_flag :
    ¬ ∀ (n : ℕ) (K : PreAbstractSimplicialComplex (Fin n)),
      IsFlag n K → (oneSkeleton n K).Connected → spectralRadiusMultiplicity n K = 1 := by
  intro h
  have h2 := h 9 K24 isFlag_K24 oneSkeleton_K24_connected
  rw [spectralRadiusMultiplicity_K24] at h2
  exact absurd h2 (by decide)

/-- **Statement 3 of the draft.** Not every connected complex has a positive power of its
Green matrix that is similar over `ℝ` to an entrywise positive matrix. -/
theorem green_power_positive :
    ¬ ∀ (n : ℕ) (K : PreAbstractSimplicialComplex (Fin n)),
      (oneSkeleton n K).Connected → HasPositiveGreenPower n K := by
  intro h
  exact not_hasPositiveGreenPower_K24 (h 9 K24 oneSkeleton_K24_connected)

end Knill.GreenSpectralRadius
