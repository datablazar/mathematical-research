(* Exact cross-checks. All complex coordinates are represented by two reals. *)
ClearAll["Global`*"];
need[q_, msg_] := If[!TrueQ[q], Print["FAILED ", msg]; Exit[1]];
Print["Wolfram Language ",$VersionNumber];
(* KSW equation (3), printed p.354. Columns are ordered as in their gradient. *)
ksw = {{0,0,2},{0,6,0},{4,0,0},{0,3,1},{2,0,1}};
need[ksw.{3,2,6} == ConstantArray[12,5], "KSW level"];
need[(Total /@ ksw) == {2,6,4,4,3}, "KSW orders"];
target = {0,0,0,-1,1};
rows = IdentityMatrix[5][[{3,2,1}]];
need[{MatrixRank[rows],MatrixRank[Append[rows,target]]}=={3,4},"KSW span"];
Print["KSW Example 5. Level 12. Ordinary orders ",Total /@ ksw,". Ranks 3 and 4."];
(* KSW equation (12), printed p.363. Target first. The two comparisons
   have the same parity but give opposite cosine phases at frequency (1,1). *)
indices12 = {{2,1},{4,0},{0,2}};
need[indices12.{1,2} == {4,4,4} && Total /@ indices12 == {3,4,2}, "KSW (12) orders"];
symbols12 = (x^First[#] y^Last[#] &) /@ indices12;
need[Resolve[Exists[{a,b},ForAll[{x,y},First[symbols12]=={a,b}.Rest[symbols12]]],Reals]===False,
 "KSW (12) target outside span"];
wave12 = (D[Cos[x+y+t],{x,First[#]},{y,Last[#]}] &) /@ indices12 /. {x->0,y->0};
cov12 = Integrate[Outer[Times,wave12,wave12],{t,0,2 Pi}]/(2 Pi);
need[cov12 == {{1,0,0},{0,1,-1},{0,-1,1}}/2, "KSW (12) signed covariance"];
need[cov12.{0,1,1} == {0,0,0} && Abs[cov12].{0,1,1} == {0,1,1}, "unsigned control"];
Print["KSW (12). Level 4. Target outside span. At (1,1) the comparison covariance is -1/2. Dropping signs loses cancellation."];
(* KW, printed p.903. One mixed-parity system missing both direct hypotheses.
   Enumerate all 24 permutations and relax Gamma to arbitrary real coordinates. *)
a[j_] := {8-2j,j};
ix = Range[0,4];
all = a /@ ix;
need[all.{1,2} == ConstantArray[8,5] && (Total /@ all) == Reverse[Range[4,8]],"levels"];
order[q_,r_] := With[{ord = (a[#].{u,v}& /@ Insert[r,q,2])},
  Resolve[Exists[{u,v},Apply[Greater,ord]],Reals]];
separation[q_,r_] := Select[Tuples[{0,1},2],
  Function[ep, And @@ Table[Mod[(a[q]-a[j]).ep,2]==1,{j,r}]]];
rest = DeleteCases[ix,2];
need[(order[2,#]& /@ Permutations[rest]) == ConstantArray[False,24],"KW 2.1"];
need[separation[2,rest] == {},"KW 2.3"];
need[order[1,{0,2,3,4}] && And @@ Thread[Most[all.{1,1}] > Rest[all.{1,1}]],"order control"];
need[MemberQ[separation[1,{0,2,4}],{0,1}],"parity control"];
need[MatrixRank[IdentityMatrix[5][[{1,2,4,5}]]]==4 && MatrixRank[IdentityMatrix[5]]==5,
  "chosen monomials independent"];
Print["Level 8. Target (4,2). No strict second position in 24 permutations, no parity separation in 4 choices. Both positive controls pass."];
(* The two signed directions used in the earlier analytic-martingale construction. *)
p[z_,w_] := {z+w,z-w};
need[Expand[p[z+h,w]-p[z,w]] == {h,h} && Expand[p[z,w+h]-p[z,w]] == {h,-h} &&
  p[z,z] == {2z,0},"signed directions"];
Print["Map (z,w) to (z+w,z-w). Directions (+,+) and (+,-). Diagonal (2z,0)."];
(* Independent smooth-slice check. Off z=w, S>0 and R>0.
   Extension across the one exceptional point uses continuity and
   the removable singularity theorem for subharmonic functions in the proof. *)
ss = x^2+y^2+u^2+v^2;
rr = (x-u)^2+(y-v)^2;
lap[f_] := D[f,{x,2}]+D[f,{y,2}];
need[Together[lap[Sqrt[rr]]-1/Sqrt[rr]]===0, "difference Laplacian"];
need[Together[lap[Sqrt[ss]]-(ss+u^2+v^2)/ss^(3/2)]===0, "size Laplacian"];
need[Expand[2 ss-rr-(x+u)^2-(y+v)^2]===0,"norm bound"];
need[Resolve[ForAll[{s,r,b},s>0 && r>0 && r^2<=2s^2 && 0<=b<=s^2,
  1/r-(s^2+b)/(8s^3)>0],Reals],"positive slice Laplacian"];
need[FullSimplify[(Sqrt[rr]-Sqrt[ss]/8 /. {x->1,u->1,y->0,v->0}) == -Sqrt[2]/8],"diagonal"];
Print["Explicit example. Slice Laplacian strictly positive off the diagonal. F(1,1) = -Sqrt[2]/8."];
Print["PASS exact checks"];
