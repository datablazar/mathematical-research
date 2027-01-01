(* Exact checks on the higher-information claims. Only the first three
   coefficients are needed for the rank-two reconstruction. *)
ClearAll["Global`*"];
check[name_,q_] := If[TrueQ[q], Print["PASS ",name], Print["FAIL ", name]; Exit[1]];
z=s/Sqrt[1+2s];
left=(1+2s)(1-d u s+d(d+2) v s^2/2-d(d+2)(d+4) w s^3/6);
right=1-a z+b z^3/2;
co=Table[FullSimplify[SeriesCoefficient[left-right,{s,0,j}]],{j,1,3}];
check["triangular moment inversion", AllTrue[co,
  (Together[#/.{a->d u-2,b->3(d u-2)+2d(d+2)v-d(d+2)(d+4)w/3}/.
   v->(6d u-4)/(d(d+2))]===0)&]];
check["nonsingular coefficient map", Factor[Det[Table[D[co[[j]],t],
  {j,3},{t,{a,v,b}}]]]==-d(d+2)/4 // Simplify];
check["two matched and one distinct", Integrate[2Sin[x]/Pi,{x,0,Pi/2}]==2/Pi &&
  Integrate[2Sin[x]^3/Pi,{x,0,Pi/2}]==4/(3Pi) && 4/(3Pi)>(2/Pi)^3];
check["arcsine and Abel normalization",
  FullSimplify[Integrate[1/Sqrt[(y-r)(t-y)],{y,r,t},Assumptions->0<r<t]]==Pi];
(* For C the changing dates are t=1,3. Each derivative is divided by Pi.
   Work on the unscaled sine and cosine columns at 1/4 and 1/3. *)
times={0,1,3,4,5,7,9,10,12};
col[x_] := {Cos[Pi x/2],Sin[Pi x/2],Cos[2Pi x/3],Sin[2Pi x/3]};
cent=col/@times; cent=(#-Mean[cent])&/@cent;
gram=Simplify[Transpose[cent].cent];
dg[i_] := With[{v=D[col[x],x]/Pi/.x->times[[i]],z0=cent[[i]]},
  Outer[Times,z0,v]+Outer[Times,v,z0]];
jac[i_] := Module[{M0=gram+h dg[i],R,S,T,U},
   R=M0[[;;2,;;2]]; S=M0[[3;;,3;;]]; T=M0[[;;2,3;;]];
   U=Inverse[R].T.Inverse[S].Transpose[T];
   Simplify[D[{Tr[U],Det[U]},h]/.h->0]];
L=Transpose[jac/@{2,3}];
Print["Jacobian of trace and determinant divided by pi ",InputForm[L]];
Print["determinant divided by pi^2 ",InputForm[FullSimplify[Det[L]]]];
check["local invertibility",FullSimplify[Det[L]!=0]];
(* A date shift rotates the columns of each fit. The raw Gram entries
   need not stay fixed. Only the trace and determinant are invariant. *)
check["Jacobian determinant",FullSimplify[Det[L]==(89+12 Sqrt[3])/79092]];
check["translation control",Simplify[Total[Table[jac[i],{i,9}]]]=={0,0}];
(* Realize the two matched examples on the same span. *)
center[theta_] := Module[{c=({Cos[#],Sin[#],Cos[11#],Sin[11#]}&/@theta)},
    FullSimplify[(#-Mean[c])&/@c]];
testSpec[theta_,wanted_] := Module[{g=center[theta],R,S,T,H},
    g=FullSimplify[Transpose[g].g];
    R=g[[;;2,;;2]]; S=g[[3;;,3;;]]; T=g[[;;2,3;;]];
    H=Inverse[R].T.Inverse[S].Transpose[T];
    FullSimplify[Det[R]>0&&Det[S]>0&&Tr[H]==Total[wanted]&&Det[H]==Times@@wanted]];
e=Flatten[Table[{x,-x},{x,{Pi/5,2Pi/5,Pi/6,Pi/2}}]];
check["eight visits, common axis and perpendicular axes",testSpec[e,{1,0}]];
(* Rather than treating the shift as an algebraic angle,
   check the full second family for an arbitrary real phase theta. *)
f=Join[Range[0,3] Pi/2,theta+Range[0,3] Pi/2];
$Assumptions=Element[theta,Reals];
check["eight visits, equal angles",testSpec[f,{Cos[6theta]^2,Cos[6theta]^2}]];
check["phase substitution",FullSimplify[Cos[ArcSin[2/Pi]]^2==1-4/Pi^2]];
