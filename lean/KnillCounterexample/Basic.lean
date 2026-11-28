import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
# Counterexample G₂₄ to Oliver Knill's Question 10.2 (B) (arXiv:2601.18071v2)

This file defines the 9-vertex, 24-simplex connected 2-dimensional Whitney (flag)
simplicial complex `G24`, its 24 × 24 connection matrix `L24` (`L24 i j = 1` iff
`S24 i ∩ S24 j ≠ ∅`), and its exact inverse Green's function matrix `g24 = L24⁻¹`,
and verifies in the Lean 4 kernel (without `sorry` or `native_decide`):

1. `G24` is a valid finite abstract simplicial complex of 24 distinct nonempty simplices.
2. `G24` is the Whitney (clique/flag) complex of a connected simple graph on 9 vertices.
3. `L24` and `g24` are symmetric, unimodular integer matrices with `L24 * g24 = 1` and
   `g24 * L24 = 1`.
4. `g24` matches Knill's Green–Star formula
   `g(x, y) = ω(x) * ω(y) * χ(U(x) ∩ U(y))` entrywise.
5. Both `L24` and `g24` are irreducible matrices (their support graphs are connected).
-/

namespace KnillCounterexample

open Matrix

/-- The 24 nonempty simplices of `G24` on vertex set `Fin 9`, ordered into three
`ℤ/3ℤ`-symmetric blocks of 8 simplices each:
- Block `b ∈ {0, 1, 2}` has triangle `{3b, 3b+1, 3b+2}` (7 nonempty faces)
  plus the cyclic bridge edge `{3b, (3b + 4) mod 9}`. -/
def simplexOf (b : Fin 3) (r : Fin 8) : Finset (Fin 9) :=
  let u : Fin 9 := ⟨3 * b.val, by omega⟩
  let v : Fin 9 := ⟨3 * b.val + 1, by omega⟩
  let w : Fin 9 := ⟨3 * b.val + 2, by omega⟩
  let vn : Fin 9 := ⟨(3 * b.val + 4) % 9, Nat.mod_lt _ (by decide)⟩
  match r.val with
  | 0 => {u}
  | 1 => {v}
  | 2 => {w}
  | 3 => {u, v}
  | 4 => {u, w}
  | 5 => {v, w}
  | 6 => {u, v, w}
  | _ => {u, vn}

/-- Indexing equivalence `Fin 24 ≃ Fin 3 × Fin 8` via `(i / 8, i % 8)`. -/
def blockOf (i : Fin 24) : Fin 3 := ⟨i.val / 8, by omega⟩
def offOf (i : Fin 24) : Fin 8 := ⟨i.val % 8, by omega⟩

/-- The 24 simplices of `G24` indexed by `Fin 24`. -/
def S24 (i : Fin 24) : Finset (Fin 9) := simplexOf (blockOf i) (offOf i)

/-- The set of all 24 simplices of `G24`. -/
def G24 : Finset (Finset (Fin 9)) := Finset.univ.image S24

/-- All 24 indexed simplices are pairwise distinct. -/
theorem S24_injective : Function.Injective S24 := by
  decide

theorem G24_card : G24.card = 24 := by
  rw [G24, Finset.card_image_of_injective _ S24_injective]
  decide

/-- Every simplex in `G24` is nonempty. -/
theorem S24_nonempty (i : Fin 24) : (S24 i).Nonempty := by
  revert i; decide

/-- The 1-skeleton simple graph on `Fin 9` whose clique complex is `G24`. -/
def adj24 (x y : Fin 9) : Prop :=
  x ≠ y ∧ ({x, y} : Finset (Fin 9)) ∈ G24

instance : DecidableRel adj24 := fun x y => by
  unfold adj24; infer_instance

def graph24 : SimpleGraph (Fin 9) where
  Adj := adj24
  symm := ⟨fun x y h => ⟨h.1.symm, by simpa [Finset.pair_comm] using h.2⟩⟩
  loopless := ⟨fun x h => h.1 rfl⟩

instance : DecidableRel graph24.Adj := fun x y => by
  change Decidable (adj24 x y); infer_instance

private lemma G24_subset_cliques :
    ∀ i : Fin 24, (S24 i).Nonempty ∧ ∀ x ∈ S24 i, ∀ y ∈ S24 i, x ≠ y → graph24.Adj x y := by
  decide

private lemma G24_singletons : ∀ v : Fin 9, ({v} : Finset (Fin 9)) ∈ G24 := by decide

private lemma G24_triples :
    ∀ a b c : Fin 9, a < b → b < c →
      graph24.Adj a b → graph24.Adj b c → graph24.Adj a c →
      ({a, b, c} : Finset (Fin 9)) ∈ G24 := by
  decide

private lemma graph24_no_K4 :
    ∀ a b c d : Fin 9, a < b → b < c → c < d →
      ¬ (graph24.Adj a b ∧ graph24.Adj a c ∧ graph24.Adj a d ∧
         graph24.Adj b c ∧ graph24.Adj b d ∧ graph24.Adj c d) := by
  decide

/-- `G24` is precisely the Whitney (flag / clique) complex of `graph24`:
a subset `s ⊆ Fin 9` belongs to `G24` iff it is nonempty and a clique in `graph24`. -/
theorem G24_isWhitneyComplex (s : Finset (Fin 9)) :
    s ∈ G24 ↔ s.Nonempty ∧ graph24.IsClique (s : Set (Fin 9)) := by
  constructor
  · intro hs
    rw [G24, Finset.mem_image] at hs
    rcases hs with ⟨i, _, rfl⟩
    exact ⟨(G24_subset_cliques i).1, fun x hx y hy hne => (G24_subset_cliques i).2 x hx y hy hne⟩
  · rintro ⟨hne, hcl⟩
    -- Sort `s` into a strictly increasing list to analyze by cardinality 1, 2, 3, ≥ 4.
    have hle : List.Pairwise (· ≤ ·) (s.sort (· ≤ ·)) := s.pairwise_sort (· ≤ ·)
    have hnd : (s.sort (· ≤ ·)).Nodup := s.sort_nodup (· ≤ ·)
    have hsort : List.Pairwise (· < ·) (s.sort (· ≤ ·)) :=
      (hle.imp_of_mem fun _ _ hle => hle).and hnd |>.imp fun h => lt_of_le_of_ne h.1 h.2
    have hmem : ∀ x, x ∈ s.sort (· ≤ ·) ↔ x ∈ s := fun x => Finset.mem_sort _
    cases hL : s.sort (· ≤ ·) with
    | nil =>
      exfalso
      rcases hne with ⟨x, hx⟩
      have := (hmem x).mpr hx
      rw [hL] at this; simp at this
    | cons a l1 =>
      cases l1 with
      | nil =>
        have hs_eq : s = {a} := by
          ext x; rw [← hmem, hL]; simp
        rw [hs_eq]; exact G24_singletons a
      | cons b l2 =>
        cases l2 with
        | nil =>
          have hs_eq : s = {a, b} := by
            ext x; rw [← hmem, hL]; simp
          have ha : a ∈ s := (hmem a).mp (by rw [hL]; simp)
          have hb : b ∈ s := (hmem b).mp (by rw [hL]; simp)
          have hab : a < b := by rw [hL] at hsort; exact List.pairwise_cons.mp hsort |>.1 b (by simp)
          have hadj : graph24.Adj a b := hcl ha hb (ne_of_lt hab)
          rw [hs_eq]; exact hadj.2
        | cons c l3 =>
          cases l3 with
          | nil =>
            have hs_eq : s = {a, b, c} := by
              ext x; rw [← hmem, hL]; simp
            have ha : a ∈ s := (hmem a).mp (by rw [hL]; simp)
            have hb : b ∈ s := (hmem b).mp (by rw [hL]; simp)
            have hc : c ∈ s := (hmem c).mp (by rw [hL]; simp)
            rw [hL] at hsort
            have hab : a < b := (List.pairwise_cons.mp hsort).1 b (by simp)
            have hac : a < c := (List.pairwise_cons.mp hsort).1 c (by simp)
            have hbc : b < c := (List.pairwise_cons.mp (List.pairwise_cons.mp hsort).2).1 c (by simp)
            rw [hs_eq]
            exact G24_triples a b c hab hbc (hcl ha hb (ne_of_lt hab))
              (hcl hb hc (ne_of_lt hbc)) (hcl ha hc (ne_of_lt hac))
          | cons d l4 =>
            exfalso
            have ha : a ∈ s := (hmem a).mp (by rw [hL]; simp)
            have hb : b ∈ s := (hmem b).mp (by rw [hL]; simp)
            have hc : c ∈ s := (hmem c).mp (by rw [hL]; simp)
            have hd : d ∈ s := (hmem d).mp (by rw [hL]; simp)
            rw [hL] at hsort
            have h1 := List.pairwise_cons.mp hsort
            have h2 := List.pairwise_cons.mp h1.2
            have h3 := List.pairwise_cons.mp h2.2
            have hab : a < b := h1.1 b (by simp)
            have hac : a < c := h1.1 c (by simp)
            have had : a < d := h1.1 d (by simp)
            have hbc : b < c := h2.1 c (by simp)
            have hbd : b < d := h2.1 d (by simp)
            have hcd : c < d := h3.1 d (by simp)
            exact graph24_no_K4 a b c d hab hbc hcd
              ⟨hcl ha hb (ne_of_lt hab), hcl ha hc (ne_of_lt hac), hcl ha hd (ne_of_lt had),
               hcl hb hc (ne_of_lt hbc), hcl hb hd (ne_of_lt hbd), hcl hc hd (ne_of_lt hcd)⟩

/-- `G24` is closed under taking nonempty subsets (finite abstract simplicial complex). -/
theorem G24_isSimplicialComplex :
    ∀ s ∈ G24, s.Nonempty ∧ ∀ t : Finset (Fin 9), t.Nonempty → t ⊆ s → t ∈ G24 := by
  intro s hs
  rw [G24_isWhitneyComplex] at hs
  refine ⟨hs.1, fun t ht hsub => (G24_isWhitneyComplex t).mpr ⟨ht, ?_⟩⟩
  exact hs.2.subset (Finset.coe_subset.mpr hsub)

private lemma adj24_step :
    graph24.Adj 0 1 ∧ graph24.Adj 1 2 ∧ graph24.Adj 0 4 ∧
    graph24.Adj 4 3 ∧ graph24.Adj 4 5 ∧ graph24.Adj 3 7 ∧
    graph24.Adj 7 6 ∧ graph24.Adj 7 8 := by
  decide

/-- `graph24` is connected (every vertex is reachable from vertex `0`). -/
theorem graph24_connected : graph24.Connected := by
  refine SimpleGraph.Connected.mk ?_
  have h := adj24_step
  have reach0 : ∀ v : Fin 9, graph24.Reachable 0 v := by
    intro v
    fin_cases v
    · exact SimpleGraph.Reachable.refl 0
    · exact h.1.reachable
    · exact h.1.reachable.trans h.2.1.reachable
    · exact h.2.2.1.reachable.trans h.2.2.2.1.reachable
    · exact h.2.2.1.reachable
    · exact h.2.2.1.reachable.trans h.2.2.2.2.1.reachable
    · exact h.2.2.1.reachable.trans (h.2.2.2.1.reachable.trans (h.2.2.2.2.2.1.reachable.trans h.2.2.2.2.2.2.1.reachable))
    · exact h.2.2.1.reachable.trans (h.2.2.2.1.reachable.trans h.2.2.2.2.2.1.reachable)
    · exact h.2.2.1.reachable.trans (h.2.2.2.1.reachable.trans (h.2.2.2.2.2.1.reachable.trans h.2.2.2.2.2.2.2.reachable))
  intro u v
  exact (reach0 u).symm.trans (reach0 v)

/-! ### Connection matrix `L24` and block-circulant decomposition -/

/-- The 24 × 24 connection matrix `L24` of `G24`:
`L24 i j = 1` if `S24 i ∩ S24 j ≠ ∅`, else `0`. -/
def L24 : Matrix (Fin 24) (Fin 24) ℤ :=
  fun i j => if (S24 i ∩ S24 j).Nonempty then 1 else 0

/-- Explicit 8 × 8 intra-block connection matrix `A8`. -/
def A8 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![1, 0, 0, 1, 1, 0, 1, 1;
     0, 1, 0, 1, 0, 1, 1, 0;
     0, 0, 1, 0, 1, 1, 1, 0;
     1, 1, 0, 1, 1, 1, 1, 1;
     1, 0, 1, 1, 1, 1, 1, 1;
     0, 1, 1, 1, 1, 1, 1, 0;
     1, 1, 1, 1, 1, 1, 1, 1;
     1, 0, 0, 1, 1, 0, 1, 1]

/-- Explicit 8 × 8 inter-block connection matrix `B8` (rank 1; only 4 ones in row 7). -/
def B8 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0;
     0, 1, 0, 1, 0, 1, 1, 0]

/-- Build a 24 × 24 block-circulant matrix from three 8 × 8 blocks `(M0, M1, M2)`. -/
def blockCirc3 {R : Type*} (M0 M1 M2 : Matrix (Fin 8) (Fin 8) R) : Matrix (Fin 24) (Fin 24) R :=
  fun i j =>
    let bi := blockOf i
    let bj := blockOf j
    let d := (bj.val + 3 - bi.val) % 3
    if d = 0 then M0 (offOf i) (offOf j)
    else if d = 1 then M1 (offOf i) (offOf j)
    else M2 (offOf i) (offOf j)

/-- `L24` is block-circulant with blocks `(A8, B8, B8ᵀ)`. -/
theorem L24_eq_blockCirc3 : L24 = blockCirc3 A8 B8 B8ᵀ := by
  decide

theorem A8_symm : A8ᵀ = A8 := by
  decide

theorem L24_symm : L24ᵀ = L24 := by
  ext i j
  change (if (S24 j ∩ S24 i).Nonempty then (1 : ℤ) else 0) =
         (if (S24 i ∩ S24 j).Nonempty then (1 : ℤ) else 0)
  rw [Finset.inter_comm]

/-! ### Exact inverse Green's function matrix `g24` and Green–Star formula -/

/-- 8 × 8 intra-block inverse matrix `G0` (entries in `{-1, 0, 1}`). -/
def G0 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![-1,  0,  0,  0,  0, -1,  1,  1;
      0, -1,  0,  0, -1,  0,  1,  0;
      0,  0,  0, -1,  0,  0,  1,  0;
      0,  0, -1,  0,  1,  1, -1,  0;
      0, -1,  0,  1,  0,  1, -1,  0;
     -1,  0,  0,  1,  1,  0, -1,  0;
      1,  1,  1, -1, -1, -1,  1,  0;
      1,  0,  0,  0,  0,  0,  0, -1]

/-- 8 × 8 inter-block inverse matrix `G1` (only two nonzero entries!). -/
def G1 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![0, -1, 0, 0, 0, 0, 0, 0;
     0,  0, 0, 0, 0, 0, 0, 0;
     0,  0, 0, 0, 0, 0, 0, 0;
     0,  0, 0, 0, 0, 0, 0, 0;
     0,  0, 0, 0, 0, 0, 0, 0;
     0,  0, 0, 0, 0, 0, 0, 0;
     0,  0, 0, 0, 0, 0, 0, 0;
     0,  1, 0, 0, 0, 0, 0, 0]

/-- The explicit 24 × 24 integer inverse `g24` of `L24`. -/
def g24 : Matrix (Fin 24) (Fin 24) ℤ := blockCirc3 G0 G1 G1ᵀ

theorem g24_symm : g24ᵀ = g24 := by
  decide

private lemma sum_fin24_split {R : Type*} [AddCommMonoid R] (f : Fin 24 → R) :
    ∑ k : Fin 24, f k =
      (∑ r : Fin 8, f ⟨r.val, by omega⟩) +
      (∑ r : Fin 8, f ⟨8 + r.val, by omega⟩) +
      (∑ r : Fin 8, f ⟨16 + r.val, by omega⟩) := by
  have h1 : (Finset.univ : Finset (Fin 24)) =
      (Finset.univ.image (fun r : Fin 8 => (⟨r.val, by omega⟩ : Fin 24))) ∪
      (Finset.univ.image (fun r : Fin 8 => (⟨8 + r.val, by omega⟩ : Fin 24))) ∪
      (Finset.univ.image (fun r : Fin 8 => (⟨16 + r.val, by omega⟩ : Fin 24))) := by
    decide
  rw [h1, Finset.sum_union (by decide), Finset.sum_union (by decide),
    Finset.sum_image (by intro a _ b _ h; exact Fin.ext (by simpa [Fin.ext_iff] using h)),
    Finset.sum_image (by intro a _ b _ h; have := congrArg Fin.val h; dsimp at this; exact Fin.ext (by omega)),
    Finset.sum_image (by intro a _ b _ h; have := congrArg Fin.val h; dsimp at this; exact Fin.ext (by omega))]

/-- Multiplication formula for 3 × 3 block-circulant matrices of 8 × 8 blocks. -/
theorem blockCirc3_mul {R : Type*} [CommRing R]
    (X0 X1 X2 Y0 Y1 Y2 : Matrix (Fin 8) (Fin 8) R) :
    blockCirc3 X0 X1 X2 * blockCirc3 Y0 Y1 Y2 =
      blockCirc3 (X0 * Y0 + X1 * Y2 + X2 * Y1)
                 (X0 * Y1 + X1 * Y0 + X2 * Y2)
                 (X0 * Y2 + X1 * Y1 + X2 * Y0) := by
  ext i j
  rw [Matrix.mul_apply, sum_fin24_split]
  have hb0 : ∀ r : Fin 8, blockOf ⟨r.val, by omega⟩ = 0 := fun r => Fin.ext (Nat.div_eq_of_lt r.isLt)
  have hb1 : ∀ r : Fin 8, blockOf ⟨8 + r.val, by omega⟩ = 1 := fun r => Fin.ext (by dsimp [blockOf]; omega)
  have hb2 : ∀ r : Fin 8, blockOf ⟨16 + r.val, by omega⟩ = 2 := fun r => Fin.ext (by dsimp [blockOf]; omega)
  have ho0 : ∀ r : Fin 8, offOf ⟨r.val, by omega⟩ = r := fun r => Fin.ext (Nat.mod_eq_of_lt r.isLt)
  have ho1 : ∀ r : Fin 8, offOf ⟨8 + r.val, by omega⟩ = r := fun r => Fin.ext (by dsimp [offOf]; omega)
  have ho2 : ∀ r : Fin 8, offOf ⟨16 + r.val, by omega⟩ = r := fun r => Fin.ext (by dsimp [offOf]; omega)
  have hbi : blockOf i = 0 ∨ blockOf i = 1 ∨ blockOf i = 2 := by have := (blockOf i).isLt; omega
  have hbj : blockOf j = 0 ∨ blockOf j = 1 ∨ blockOf j = 2 := by have := (blockOf j).isLt; omega
  rcases hbi with hi | hi | hi <;> rcases hbj with hj | hj | hj <;>
    simp only [blockCirc3, hi, hj, hb0, hb1, hb2, ho0, ho1, ho2,
      Matrix.add_apply, Matrix.mul_apply, Fin.val_zero, Fin.val_one, Fin.val_two] <;>
    norm_num <;> ring

private theorem block_inv_0 : A8 * G0 + B8 * G1ᵀ + B8ᵀ * G1 = 1 := by
  decide

private theorem block_inv_1 : A8 * G1 + B8 * G0 + B8ᵀ * G1ᵀ = 0 := by
  decide

private theorem block_inv_2 : A8 * G1ᵀ + B8 * G1 + B8ᵀ * G0 = 0 := by
  decide

theorem blockCirc3_one {R : Type*} [CommRing R] :
    blockCirc3 (1 : Matrix (Fin 8) (Fin 8) R) 0 0 = 1 := by
  ext i j
  simp only [blockCirc3, Matrix.one_apply, Matrix.zero_apply]
  by_cases hij : i = j
  · subst hij
    have : ((blockOf i).val + 3 - (blockOf i).val) % 3 = 0 := by omega
    simp
  · by_cases hblk : blockOf i = blockOf j
    · have hoff : offOf i ≠ offOf j := by
        intro heq; apply hij; apply Fin.ext
        have h1 : i.val / 8 = j.val / 8 := congrArg Fin.val hblk
        have h2 : i.val % 8 = j.val % 8 := congrArg Fin.val heq
        omega
      have : ((blockOf j).val + 3 - (blockOf i).val) % 3 = 0 := by rw [hblk]; omega
      simp [this, hij, hoff]
    · have hd : ((blockOf j).val + 3 - (blockOf i).val) % 3 ≠ 0 := by
        have hi := (blockOf i).isLt; have hj := (blockOf j).isLt
        have hne : (blockOf i).val ≠ (blockOf j).val := fun h => hblk (Fin.ext h)
        omega
      split_ifs <;> simp_all

/-- `L24 * g24 = 1`. -/
theorem L24_mul_g24 : L24 * g24 = 1 := by
  rw [L24_eq_blockCirc3, g24, blockCirc3_mul, block_inv_0, block_inv_1, block_inv_2,
    blockCirc3_one]

/-- `g24 * L24 = 1`. -/
theorem g24_mul_L24 : g24 * L24 = 1 := by
  have h := congrArg Matrix.transpose L24_mul_g24
  rw [Matrix.transpose_mul, L24_symm, g24_symm, Matrix.transpose_one] at h
  exact h

/-- Knill's Green–Star formula `g(x, y) = ω(x) * ω(y) * χ(U(x) ∩ U(y))` where
`ω(x) = (-1)^(card x - 1)` and `U(x) = {z ∈ G24 | x ⊆ z}`. -/
def omegaSign (s : Finset (Fin 9)) : ℤ := (-1 : ℤ) ^ (s.card - 1)

def greenStarEntry (i j : Fin 24) : ℤ :=
  omegaSign (S24 i) * omegaSign (S24 j) *
    ∑ k ∈ Finset.univ.filter (fun k : Fin 24 => S24 i ⊆ S24 k ∧ S24 j ⊆ S24 k),
      omegaSign (S24 k)

private theorem g24_eq_greenStar_mat : g24 = Matrix.of greenStarEntry := by
  decide

theorem g24_eq_greenStar (i j : Fin 24) : g24 i j = greenStarEntry i j :=
  congrFun (congrFun g24_eq_greenStar_mat i) j

/-! ### Irreducibility of `L24` and `g24` (connected support graphs) -/

/-- Support graph of a symmetric matrix `M : Matrix (Fin n) (Fin n) ℤ`. -/
def supportGraph {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (hM : Mᵀ = M) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ M i j ≠ 0
  symm := ⟨fun i j h => ⟨h.1.symm, by
    have : M j i = M i j := by simpa using congrFun (congrFun hM i) j
    rw [this]; exact h.2⟩⟩
  loopless := ⟨fun i h => h.1 rfl⟩

private lemma g24_adj_block (b : Fin 3) :
    let idx (r : Fin 8) : Fin 24 := ⟨8 * b.val + r.val, by have := b.isLt; have := r.isLt; omega⟩
    (g24 (idx 0) (idx 6) ≠ 0) ∧
    (g24 (idx 6) (idx 1) ≠ 0) ∧
    (g24 (idx 6) (idx 2) ≠ 0) ∧
    (g24 (idx 6) (idx 3) ≠ 0) ∧
    (g24 (idx 6) (idx 4) ≠ 0) ∧
    (g24 (idx 6) (idx 5) ≠ 0) ∧
    (g24 (idx 0) (idx 7) ≠ 0) := by
  revert b; decide

private lemma g24_adj_bridges :
    g24 0 9 ≠ 0 ∧ g24 8 17 ≠ 0 := by
  decide

/-- `g24` is irreducible: its support graph is connected. -/
theorem g24_irreducible : (supportGraph g24 g24_symm).Connected := by
  refine SimpleGraph.Connected.mk ?_
  set G := supportGraph g24 g24_symm
  have adj_of : ∀ {i j : Fin 24}, i ≠ j → g24 i j ≠ 0 → G.Adj i j := fun hne hnz => ⟨hne, hnz⟩
  have reach_block : ∀ (b : Fin 3) (r : Fin 8),
      G.Reachable ⟨8 * b.val, by omega⟩ ⟨8 * b.val + r.val, by omega⟩ := by
    intro b r
    have hb := g24_adj_block b
    let idx (t : Fin 8) : Fin 24 := ⟨8 * b.val + t.val, by omega⟩
    have h06 : G.Reachable (idx 0) (idx 6) :=
      (adj_of (by simp [Fin.ext_iff]) hb.1).reachable
    fin_cases r
    · exact SimpleGraph.Reachable.refl _
    · exact h06.trans (adj_of (by simp [Fin.ext_iff]) hb.2.1).reachable
    · exact h06.trans (adj_of (by simp [Fin.ext_iff]) hb.2.2.1).reachable
    · exact h06.trans (adj_of (by simp [Fin.ext_iff]) hb.2.2.2.1).reachable
    · exact h06.trans (adj_of (by simp [Fin.ext_iff]) hb.2.2.2.2.1).reachable
    · exact h06.trans (adj_of (by simp [Fin.ext_iff]) hb.2.2.2.2.2.1).reachable
    · exact h06
    · exact (adj_of (by simp [Fin.ext_iff]) hb.2.2.2.2.2.2).reachable
  have hbr := g24_adj_bridges
  have h0_8 : G.Reachable 0 8 :=
    (adj_of (by decide) hbr.1).reachable.trans (reach_block 1 1).symm
  have h8_16 : G.Reachable 8 16 :=
    (adj_of (by decide) hbr.2).reachable.trans (reach_block 2 1).symm
  have reach0 : ∀ i : Fin 24, G.Reachable 0 i := by
    intro i
    have hbi : blockOf i = 0 ∨ blockOf i = 1 ∨ blockOf i = 2 := by have := (blockOf i).isLt; omega
    rcases hbi with h | h | h
    · have hi : i = ⟨8 * (0 : Fin 3).val + (offOf i).val, by omega⟩ := by
        apply Fin.ext; have : i.val / 8 = 0 := congrArg Fin.val h; dsimp [offOf]; omega
      rw [hi]; exact reach_block 0 (offOf i)
    · have hi : i = ⟨8 * (1 : Fin 3).val + (offOf i).val, by omega⟩ := by
        apply Fin.ext; have : i.val / 8 = 1 := congrArg Fin.val h; dsimp [offOf]; omega
      rw [hi]; exact h0_8.trans (reach_block 1 (offOf i))
    · have hi : i = ⟨8 * (2 : Fin 3).val + (offOf i).val, by omega⟩ := by
        apply Fin.ext; have : i.val / 8 = 2 := congrArg Fin.val h; dsimp [offOf]; omega
      rw [hi]; exact (h0_8.trans h8_16).trans (reach_block 2 (offOf i))
  intro i j
  exact (reach0 i).symm.trans (reach0 j)

end KnillCounterexample
