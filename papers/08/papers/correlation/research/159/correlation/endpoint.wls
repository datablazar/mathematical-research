(* Seven pairs, K = T Id - 11^t. All inputs and tests exact. *)
ClearAll["Global`*"];
check[tag_,q_] := If[TrueQ[q],Print["PASS ",tag],Print["FAIL ",tag];Exit[1]];
cols[a_,b_] := Transpose[Join[{a},IdentityMatrix[Length[a]][[b]]]];
xx=cols[{0,0,1,0,0,0,1},{4,5}];
yy=cols[{0,1,1,-1,0,0,0},{6,7}];
kk=7 IdentityMatrix[7]-ConstantArray[1,{7,7}];
gg=Transpose[xx].kk.xx;
hh=Transpose[yy].kk.yy;
bb=Transpose[xx].kk.yy;
ss=Inverse[hh].Transpose[bb];
mm=Inverse[gg].bb.ss;
check["positive marginal Gram blocks", PositiveDefiniteMatrixQ[gg] && PositiveDefiniteMatrixQ[hh]];
check["base and disjoint frees", MatrixRank[bb[[2;;,2;;]]]==1 && MatrixRank[bb]==3];
check["exact operators", 42 mm=={{22,-5,-2},{-14,28,7},{-2,10,4}} && 14 ss=={{4,-6,-1},{-2,-4,-3},{12,-4,-3}}];
pp[z_]:=84 z^3-108 z^2+32 z-1;
check["determinant",Expand[84 Det[z IdentityMatrix[3]-mm]-pp[z]]===0];
check["irreducible",IrreduciblePolynomialQ[pp[z],Modulus->11] && IrreduciblePolynomialQ[pp[z^2]]];
root=Max[Eigenvalues[mm]];
check["isolating interval",85777924/10^8<root<85777925/10^8];
hh0[z_]:={35z^2-29z+1,14z^2-18z+1/2,14z^2-15z+1};
check["eigenvector", And@@(PolynomialRemainder[#,pp[z],z]==0& /@ (mm.hh0[z]-z hh0[z]))];
w=hh0[root]; v=ss.w;
check["positive alignment",w[[1]]>0 && v[[1]]>0];
x=xx.(w/First[w]); y=yy.(v/First[v]);
coords={x[[4]],x[[5]],y[[6]],y[[7]]};
check["four rational edge brackets",Floor[1000coords]=={-2472,-835,528,1240}];
scatter[a_,b_] := Total[Flatten[Table[(a[[i]]-a[[j]])(b[[i]]-b[[j]]),{i,Length[a]},{j,i-1}]]];
sq=RootReduce[scatter[x,y]^2/(scatter[x,x]scatter[y,y])];
check["pair-difference witness",scatter[x,y]>0 && sq==root];
check["sharp sextic",Expand[MinimalPolynomial[Sqrt[sq],z]-pp[z^2]]===0];
(* Interval enclosure of the unscaled derivative signs throughout four squares. *)
range[a_] := Interval[{a,a+1}]/1000;
xbox={0,0,1,range[-2472],range[-835],range[-1],range[999]};
ybox={0,1,1,range[-1000],range[0],range[528],range[1240]};
sc[a_,b_]:=7 Total[a b]-Total[a]Total[b];
dy[a_,b_,i_] := (7a[[i]]-Total[a])sc[b,b]-(7b[[i]]-Total[b])sc[a,b];
lo=Table[Max[dy[xbox,ybox,i]],{i,4,5}];
hi=Table[Min[dy[ybox,xbox,i]],{i,6,7}];
check["whole square derivatives", lo[[1]]< -58 && lo[[2]]< -16 && hi[[1]]>7 && hi[[2]]>49];
Print["outward derivative signs ",{lo,hi}];
check["wrong root control",CountRoots[pp[z],{z,0,85777924/10^8}]==2];
(* If both coordinates of one appended row are allowed to vary, the cross
   block can have higher rank. Disjointness is essential in the rank proof. *)
bad=cols[{0,0,1,0,0,0,0},{4,5,6}];
check["overlap control",MatrixRank[Transpose[bad].kk.bad]==4];
Print["quartic and sextic polynomials over Q"];
Print[InputForm[{MinimalPolynomial[Sqrt[(10+Sqrt[89])/22],z],MinimalPolynomial[Sqrt[sq],z]}]];
