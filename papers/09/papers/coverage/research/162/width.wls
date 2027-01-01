(* Six-row witness. Real row and column offsets. No simplex reduction. *)
ClearAll["Global`*"];
check[name_,q_] := If[TrueQ[q],Print["PASS ",name],Print["FAIL ",name," ",q];Exit[1]];
(* Work directly with 15 original interval constraints. Fix y1=0. *)
rows = Join[Table[RotateLeft[{{1/3,5/6},{-1/2,0},{}},j],{j,0,2}],
 Table[RotateLeft[{{0,1/2-2t},{-1/3+t,1/6-t},{-1/6-t,1/3}},j],{j,0,2}]];
ys={0,u,v}; xs=Array[x,6]; vars=Join[xs,{u,v}];
cells=Flatten[Table[If[Length[rows[[i,j]]]==2,
 rows[[i,j,1]]<=xs[[i]]-ys[[j]]<=rows[[i,j,2]],Nothing],{i,6},{j,3}]];
check["15 intervals",Length[cells]==15];
(* Maximal sets of missed cells with price at most four have prices
   (2,2), (2,1,1), or (1,1,1,1). Every cheaper set extends to one. *)
bad=Join[Subsets[Range[6],{2}],
 Flatten[Table[Prepend[p,i],{i,6},{p,Subsets[Range[7,15],{2}]}],1],
 Subsets[Range[7,15],{4}]];
check["357 maximal cheap omissions",Length[bad]==357];
(* Select one retained pair on each forward arc. Summing lower minus
   next upper around this cycle must give at most zero for any fit.
   A linear obstruction strictly positive throughout (0,1/12] suffices. *)
positions=Position[rows,{_,_},{2}];
id[i_,j_]:=First@FirstPosition[positions,{i,j}];
arcs[j_]:=With[{k=Mod[j,3]+1},Table[If[
 Length[rows[[i,j]]]==2&&Length[rows[[i,k]]]==2,
 {{id[i,j],id[i,k]},rows[[i,j,1]]-rows[[i,k,2]]},Nothing],{i,6}]];
cycles=Tuples[arcs/@Range[3]];
positive[cycle_]:=With[{z=Total[cycle[[All,2]]]},(z/.t->0)>=0&&(z/.t->1/12)>0];
witnesses=Union[Flatten[#[[All,1]]]&/@Select[cycles,positive]];
certified[omit_]:=AnyTrue[witnesses,Intersection[#,omit]=={}&];
check["all cheap omissions have a strict cycle on (0,1/12]",AllTrue[bad,certified]];
check["at zero a cheap omission is feasible",Length[FindInstance[
 (And@@Delete[cells,{{1},{3}}])/.t->0,vars,Reals]]==1];
check["even at zero at least one anchor cell must fail",
 Reduce[And@@Take[cells,6],vars,Reals]===False];
(* Local width argument. a,b,c lengths and s,r adjacent active slacks. *)
base=a>=0&&b>=0&&c>=0&&0<=s<1&&0<=r<1&&s<=a+b&&r<=b+c&&s+r>=1+b;
side=(a<=1/2&&b<=1/2&&c<=1/2)||(a>=1/2&&b>=1/2&&c>=1/2);
check["same-side midpoint condition",
 Reduce[base&&side&&(s<1/2||r<1/2),{a,b,c,s,r},Reals]===False];
check["one-third condition",
 Reduce[base&&b>=1/3&&(s<=1/3||r<=1/3||(s<2/3&&r<2/3)),{a,b,c,s,r},Reals]===False];
