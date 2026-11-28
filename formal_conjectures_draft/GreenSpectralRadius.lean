/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import FormalConjecturesUtil

/-!
# Knill's Question B: the spectral radius of the Green matrix

*References:*
- [O. Knill, Remarks about Connection and Dirac matrices, version 2, Sections 1.4 and 10.2, Question B](https://arxiv.org/abs/2601.18071v2)
- [J. J. Gebendorfer, Odd Cycles and the Maximal Green Eigenvalue of Connection Matrices, 9 August 2026; manuscript archive](https://github.com/user-attachments/files/33368337/Knill_Intake_Gebendorfer_2026-10-13.zip)

For a finite abstract simplicial complex, the connection matrix $L$ is indexed by the faces,
with $L_{\sigma\tau} = 1$ if $\sigma \cap \tau \ne \varnothing$ and $0$ otherwise. It is
unimodular, and $g = L^{-1}$ is the Green matrix. Knill asks whether $g$ always has a unique
maximal eigenvalue, and remarks that $g^n$ looks conjugate to a matrix with positive entries.

This file states the spectral-radius reading: the eigenvalue of $g$ of greatest absolute value
is unique and simple. The largest algebraic eigenvalue is a separate reading. The odd cycles of
the second reference refute that reading and do not refute this one. This reading is trivially
false without connectedness: two isolated vertices give $g = I_2$.
-/

@[expose] public section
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

set_option linter.style.formal_proof_palomar false in
/-- Does the Green matrix $g = L^{-1}$ of every connected finite abstract simplicial complex
have a unique simple eigenvalue of greatest absolute value? No. For the clique complex of three
triangles joined in a cycle by three vertex-disjoint edges ($9$ vertices, $24$ faces), the
spectral radius of $g$ is a positive eigenvalue of multiplicity $2$. -/
@[question, category research solved, AMS 5 15,
  formal_proof using lean4 at
    "https://github.com/OWNER/knill-green-spectral-radius/blob/COMMIT/lean/KnillCounterexample/FormalConjectures.lean"]
theorem questionB_spectralRadius :
    ¬ ∀ (n : ℕ) (K : PreAbstractSimplicialComplex (Fin n)),
      (oneSkeleton n K).Connected → spectralRadiusMultiplicity n K = 1 := by
  sorry

set_option linter.style.formal_proof_palomar false in
/-- The spectral-radius eigenvalue of the Green matrix is not always simple on connected flag
complexes either. The same $24$-face complex is a flag complex. -/
@[category research solved, AMS 5 15,
  formal_proof using lean4 at
    "https://github.com/OWNER/knill-green-spectral-radius/blob/COMMIT/lean/KnillCounterexample/FormalConjectures.lean"]
theorem questionB_spectralRadius_flag :
    ¬ ∀ (n : ℕ) (K : PreAbstractSimplicialComplex (Fin n)),
      IsFlag n K → (oneSkeleton n K).Connected → spectralRadiusMultiplicity n K = 1 := by
  sorry

set_option linter.style.formal_proof_palomar false in
/-- Knill remarks that $g^n = L^{-n}$ looks conjugate to a matrix with positive entries. For
the same $24$-face complex, no power $g^m$ with $m \ge 1$ is similar over $\mathbb{R}$ to a
matrix with positive entries. -/
@[category research solved, AMS 5 15,
  formal_proof using lean4 at
    "https://github.com/OWNER/knill-green-spectral-radius/blob/COMMIT/lean/KnillCounterexample/FormalConjectures.lean"]
theorem green_power_positive :
    ¬ ∀ (n : ℕ) (K : PreAbstractSimplicialComplex (Fin n)),
      (oneSkeleton n K).Connected → HasPositiveGreenPower n K := by
  sorry

end Knill.GreenSpectralRadius
