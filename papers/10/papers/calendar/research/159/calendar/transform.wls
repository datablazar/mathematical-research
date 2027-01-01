(* Check the two normal integrals via square completion, without taking
   a complex square root.  The Cauchy variable v is common to all pairs. *)
ClearAll["Global`*"];
check[tag_,q_] := If[TrueQ[q],Print["PASS ",tag],Print["FAIL ",tag];Exit[1]];
aa=1+s(1+c); bb=1+s(1-c);
cc=s v Sqrt[1-c^2];
check["quadratic completion", Together[Expand[aa x^2+bb y^2-2 I cc x y-
   (bb (y-I cc x/bb)^2+(aa+cc^2/bb) x^2)]]===0];
check["determinant", Expand[aa bb+cc^2-(1+2s+(1-c^2)s^2(1+v^2))]===0];
check["positive factors including shared axis",
 Resolve[ForAll[{s,c},Implies[s>0&&0<=c<=1,aa>0&&bb>0]],Reals]];
(* For one principal pair every polynomial factor in the question has a
   reciprocal root corresponding to a squared sine. Repeats are retained. *)
dpoly[cs_] := Expand[Times@@(1+(1-#^2) z& /@ cs)];
(* These test lists have rational squared cosines. FactorList handles
   the empty list of roots and retains multiplicity explicitly. *)
recover[p_,k_] := Module[{f=Rest[FactorList[p]]},
  Sort@Join[ConstantArray[1,k-Exponent[p,z]],
    Flatten[Table[ConstantArray[Sqrt[1+1/(z/.First[Solve[row[[1]]==0,z]])],
                    row[[2]]],{row,f}]]]];
cases={{0},{1},{1,1},{0,1,1},{1/2,1/2,1},{0,1/4,2/3,1},{0,1/7,1/7,1,1}};
Do[check["roots "<>ToString[cs,InputForm],Sort[cs]==recover[dpoly[cs],Length[cs]]],{cs,cases}];
(* Equal sums of squared cosines give equal marginal covariance. *)
p=dpoly[{1/Sqrt[2],1/Sqrt[2]}]; q=dpoly[{0,1}];
check["same first sum",Coefficient[p,z,1]==Coefficient[q,z,1]];
check["different laws",Resolve[ForAll[z,Implies[z>0,p>q>0]],Reals]];
(* The lower endpoint is essential without an unused direction. *)
check["two axes fill the space", Resolve[ForAll[{c,x,y},Implies[0<=c<=1&&x^2+y^2==1,
 (1-c)/2<=((1+c)x^2+(1-c)y^2)/2<=(1+c)/2]],Reals]];
