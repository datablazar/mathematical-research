(* Exact centred sine/cosine certificate. No input files or external packages. *)
ClearAll["Global`*"];
test[expr_] := If[! TrueQ[expr], Print["Failed: ", expr]; Exit[1]];
visits[starts_] := Sort[Flatten[Outer[Plus, {0, 1, 3}, starts]]];
{a, b} = visits /@ {{0, 4, 9}, {0, 5, 9}};
diff[t_] := Sort[Flatten[Outer[Subtract, t, t]]];
gaps[t_] := Sort[Differences[t]];
test[a =!= b && a =!= Reverse[Last[b] - b]];
test[diff[a] === diff[b] && gaps[a] === gaps[b]];
test[diff[a] =!= diff[ReplacePart[b, 2 -> 2]]];
gram[dates_] := Module[{x, y, n = Length[dates]},
 x = Table[{Cos[Pi t/2], Sin[Pi t/2], Cos[2 Pi t/3], Sin[2 Pi t/3]}, {t, dates}];
 y = (# - Mean[x]) & /@ x;
 Simplify[Transpose[y].y]];
angles[dates_] := Module[{k = gram[dates], g, h, c, s, p, q},
 {g, h, c} = {k[[1;;2, 1;;2]], k[[3;;4, 3;;4]], k[[1;;2, 3;;4]]};
 test[PositiveDefiniteMatrixQ[k]];
 s = Inverse[g].c.Inverse[h].Transpose[c];
 p = Expand[CharacteristicPolynomial[s,z]];
 q = Numerator[Together[p]];
 Print["dates ",dates,"; monic polynomial ",p];
 Print["joint ceiling ",N[(1+Sqrt[Max[Eigenvalues[s]]])/2,13]];
 Print["signs ",Table[Sign[p /. z -> t], {t,{0,1/8,2/9,(12/25)^2,1/4}}]];
 q];
test[Expand[angles[a]] === 1-13 z+39 z^2];
test[Expand[angles[b]] === 25-292 z+780 z^2];
test[angles[Reverse[Last[b] - b]] === angles[b]];
test[Sort[Differences[a]] === Join[ConstantArray[1,4],ConstantArray[2,4]]];
Print["OK. Exact Gram matrices, sign brackets, reflection and a corrupted-date control."];
