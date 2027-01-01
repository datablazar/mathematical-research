(* Compact formula in Division section 2. Each row has a negative entry. *)
scores[row_] := Table[
  Total[Take[row,i-1]] + Sum[row[[j]] Product[t[k],{k,i,j-1}],{j,i,Length[row]}],
  {i,1,First@FirstPosition[row,_?Negative]}];
chamber[rows_,perm_] := Module[{d=Length[perm],u,qs},
  u=Array[t,d-1]; qs=Union@@(scores/@rows[[All,perm]]);
  Minimize[{p,And@@Join[Thread[0<=u],Thread[u<=1],Thread[qs<=p]]},Append[u,p],Reals]];
trial[rows_,expected_] := Module[{orders,res,value,winners},
  orders=Permutations[Range[Length[First[rows]]]];
  res=chamber[rows,#]&/@orders;
  value=Min[res[[All,1]]];
  winners=Select[Range[Length[res]],TrueQ[res[[#,1]]==value]&];
  Print["Minima by permutation: ",res[[All,1]]];
  Print["Winning orders: ",orders[[winners]],"  minimum: ",value,
        "  first ratios: ",RootReduce /@ (Array[t,Length[First[rows]]-1]/.res[[First[winners],2]])];
  If[!TrueQ[value==expected],Exit[1]]];
fam[d_] := With[{e=IdentityMatrix[d]},Append[-Differences[e],-e[[1]]+e[[2]]+e[[-1]]]];
trial[fam[3],2-Sqrt[3]];
trial[7{{-1,2,0},{0,-1,2},{1,0,-1}},7(2Sqrt[3]-3)];
trial[{{-1,2,2},{2,-1,2}},1];
trial[fam[4],Root[-1+5#-3#^2+#^3&,1]];
