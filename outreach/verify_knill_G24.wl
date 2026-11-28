(*
  Verification of G_24 and the infinite odd-cycle family {G_{8k}} in
  Oliver Knill's exact Mathematica convention from arXiv:2601.18071v2.
*)

Generate[A_] := If[A == {}, A, Delete[Union[Sort[Flatten[Map[Subsets, A], 1]]], 1]];
Whitney[s_] := Generate[FindClique[s, Infinity, All]];
L = Length;
Connection[G_] := Table[If[L[Intersection[G[[i]], G[[j]]]] > 0, 1, 0], {i, L[G]}, {j, L[G]}];

(* 1. Explicit counterexample G_24 (k = 3) *)
CyclicTriangleGraph[k_] := Graph[Range[3 k], Flatten[Table[{
  3 b + 1 <-> 3 b + 2,
  3 b + 2 <-> 3 b + 3,
  3 b + 3 <-> 3 b + 1,
  3 b + 1 <-> Mod[3 b + 4, 3 k] + 1
}, {b, 0, k - 1}]]];

K24 = CyclicTriangleGraph[3];
G24 = Whitney[K24];
A24 = Connection[G24];
g24 = Inverse[A24];

Print["Connected: ", ConnectedGraphQ[K24]];
Print["N = ", L[G24], ", f-vector = ", Delete[BinCounts[Map[L, G24]], 1]];
Print["det(L24) = ", Det[A24], ", Tr(g24) = ", Tr[g24], ", Total(g24) = ", Total[g24, 2]];
Print["Irreducible g24: ", ConnectedGraphQ[AdjacencyGraph[Unitize[g24 - DiagonalMatrix[Diagonal[g24]]]]]];
Print["Exact factorized charpoly(L24): ", Factor[CharacteristicPolynomial[A24, x]]];
Print["Top 4 eigenvalues of g24 by |mu|:"];
Print[SortBy[Eigenvalues[N[g24, 30]], -Abs[#] &][[1 ;; 4]]];

(* 2. Check infinite family for k = 3, 4, 5, 6, 7 *)
Do[
  Gk = Whitney[CyclicTriangleGraph[k]];
  gk = Inverse[Connection[Gk]];
  eigs = SortBy[Eigenvalues[N[gk, 25]], -Abs[#] &];
  rho = Abs[eigs[[1]]];
  mult = Count[eigs, e_ /; Abs[Abs[e] - rho] < 10^-15];
  Print["k = ", k, " (N = ", L[Gk], "): rho(g) = ", N[rho, 14], ", multiplicity = ", mult],
  {k, 3, 7}
];
