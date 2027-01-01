(* Exact checks for Sections 1, 3, 4 and 5. Local Wolfram Language only. *)
ClearAll["Global`*"];
need[b_,name_] := If[!TrueQ[b],Print["FAILED ",name]; Exit[1]];
(* Rational q=3/4 belongs to the admissible family. Fourth powers make
   all entries rational. This tests faces, negative coordinates and ties. *)
div[a_,b_] := If[b == 0,0,a/b];
rad[x_,y_] := Max[Abs[x]^(3/4),Abs[y]];
ratio[x_,y_] := div[y,rad[x,y]];
keep[x_,y_] := 1-ratio[x,y]^2;
coeff[x_,y_] := div[x ratio[x,y],rad[x,y]];
abc[{x_,y_,z_}] := {coeff[x,y] keep[y,z],div[keep[x,y] y z keep[y,z],x],coeff[y,z]};
residual[{x_,y_,z_},f_] := x y z - {y^2 z,x^2,x z^2}.f;
grid=Join[{0},Flatten[Table[sg (j/4)^4,{sg,{-1,1}},{j,1,3}]]];
pts=Tuples[grid,3];
val=abc/@pts;
need[AllTrue[MapThread[residual,{pts,val}],#==0&],"identity"];
bad=MapThread[residual,{pts,ReplacePart[#,2->0]&/@val}];
need[Count[bad,Except[0]]>0,"omitting B should fail"];
(* Check all distinct pairs without a floating-point fourth root. *)
pairs=Subsets[Range[Length[pts]],{2}];
gaps=Map[Function[ij,With[{i=First[ij],j=Last[ij]},
  Max[Abs[val[[i]]-val[[j]]]]^4/Max[Abs[pts[[i]]-pts[[j]]]]]],pairs];
need[Max[gaps]<=11^4 && Max[gaps]>0,"Holder"];
Print["Rational construction q=3/4: ",Length[pts]," points and ",Length[gaps],
  " pairs. Maximum fourth power of quotient ",Max[gaps],
  ". Omitting B fails at ",Count[bad,Except[0]]," points."];
(* A tensor product coefficient extractor. Verify the full moment matrix
   and that the surviving polynomial terms have exactly zero exponent. *)
n=0; survivors=0; cut=0;
Do[
 nodes=Table[1+j/deg,{j,0,deg}];
 vand=Table[nodes[[i]]^j,{j,0,deg},{i,1,deg+1}];
 weights=Inverse[vand];
 need[vand.weights==IdentityMatrix[deg+1],"Vandermonde"];
 Do[
  ell=weights[[All,r+1]];
  Do[
   got=ell.(nodes^(s+j));
   want=Boole[s+j==r];
   need[got==want,"projection"];
   If[got!=0,need[(s+j-r)*w==0,"power cancellation"];survivors++];
   n++,{s,0,deg-k},{j,0,k}],
 {r,0,deg},{k,0,deg}],
{deg,1,10}];
Print["Interpolation checks ",n,". Surviving powers ",survivors,"."];
(* A zero cut is essential in the obstruction family. *)
Do[
 (* rows (-1,n,n),(n,-1,n). First scales show strict excess with
    positive weights for every order if the third weight is not largest.
    If it is largest then the two other coordinates must be considered
    after the earlier positive power. Check every chamber directly. *)
 rows={{-1,m,m},{m,-1,m}};
 Do[
  scores=Flatten[Function[row,Table[Total[Take[row,i-1]]+
      Sum[row[[j]]*ww[[j]]/ww[[i]],{j,i,3}],{i,1,First@FirstPosition[row,_?Negative]}]] /@
        rows[[All,ord]]];
  need[Resolve[Exists[{a,b},a>=b>=1 && And@@Thread[scores<=m-1]],Reals]===False,
    "positive-weight countercheck"]; cut++,
 {ord,Permutations[{1,2,3}]},{ww,{{a,b,1}}}];
 (* Substitute the actual compact ratios (1,0) in the original order. *)
 ratios={1,0};
 compact=Flatten[Function[row,Table[Total[Take[row,i-1]]+
      Sum[row[[j]]*Product[ratios[[k]],{k,i,j-1}],{j,i,3}],
      {i,1,First@FirstPosition[row,_?Negative]}]] /@ rows];
 need[Max[compact]==m-1,"cut"],
 {m,{1,2,4}}];
Print["Positive-weight-only feasibility rejects all ",cut," chambers at the cut endpoints."];
(* For the single-scale transition, check endpoint jets including the
   derivative of order k+1. Dropping one order must break that check. *)
Do[
 phi[e_] := 1-Integrate[(u-1)^e (2-u)^e,{u,1,t}]/Integrate[(u-1)^e (2-u)^e,{u,1,2}];
 good=phi[k+1]; bad=phi[k];
 need[(good/.t->1)==1 && (good/.t->2)==0,"cutoff values"];
 Do[need[And@@Table[(D[good,{t,j}]/.t->end)==0,{j,1,k+1}],"cutoff jets"];
    need[(D[bad,{t,k+1}]/.t->end)!=0,"cutoff control"],{end,{1,2}}],{k,0,5}];
Print["Cutoff endpoint jets k=0 through 5 passed. All lower-order controls rejected."];
(* Symbolic monotonicity is checked for the two-region max in the
   sharp-family argument, independent of symbolic minimisation. *)
need[Resolve[ForAll[{r,s,p,a,b},Implies[0<p<1 && 0<=a<=r && 0<=b<=s,
  a+b-p Max[1,a,b]<=r+s-p Max[1,r,s]]],Reals],"max monotonicity"];
need[And@@Table[IrreduciblePolynomialQ[t^(d-1)+2 t-2],{d,3,14}],"degree family"];
Print["Max monotonicity on the stated real domain passed. Irreducible family d=3 through 14."];
