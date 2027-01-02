(* Polynomial times exp(-|t|) in the smoothing density. The smooth compact
   Fourier factor supplied by the bump is external to this calculation. *)
need[q_,tag_] := If[! TrueQ[q],Print["FAILED ",tag];Abort[]];
(* Starting from Pi exp(-c t)/c for t>=0, differentiate in c.
   Normalise at t=0 and test the jets across t=0 exactly. *)
f=Exp[-c t]/c;
Do[
 f=Together[-D[f,c]/(2 (a-1) c)];
 g=Simplify[(f /. c->1)/(f /. {c->1,t->0})];
 jet=Normal@Series[g,{t,0,2 a-1}];
 odd=Expand[jet-(jet /. t->-t)];
 need[Expand[odd-Coefficient[odd,t,2 a-1] t^(2 a-1)]===0,"lower odd jet"];
 need[Coefficient[odd,t,2 a-1]=!=0,"first unmatched derivative"];
 need[Exponent[Expand[FullSimplify[Exp[t] g]],t]===a-1,"polynomial"];
 If[a==8,base=jet],{a,2,10}];
Print["Orders a=2 through 10. First nonmatching derivative at order 2a-1."];
(* The odd jump in the product is the sum of the scaled jumps.
   All terms of lower odd degree vanish. *)
Do[
 ft=Normal@Series[Product[base /. t->t/2^h,{h,0,l}],{t,0,15}];
 need[Coefficient[ft,t,15]===Coefficient[base,t,15] Sum[2^(-15 h),{h,0,l}],"scaled jump"],
 {l,1,5}];
Print["Six factors or fewer at a=8. The degree-15 jump sums geometrically."];
(* Degree (4,4) under weights (1,2). Unit direction v=(1,-1)/sqrt(2)
   is annihilated at (1,1). No qualifying direction persists on a line. *)
row={x^4,y^2}; ker={y^2,-x^4};
need[Reduce[{x^4==0,y^2==0},{x,y},Reals]===(x==0&&y==0),"constant rank"];
need[Expand[row.ker]===0,"orthogonal"];
proj=Outer[Times,ker,ker]/(ker.ker);
need[Map[Together,proj.proj-proj,{2}]===ConstantArray[0,{2,2}],"projection"];
need[Map[Together,(proj /. {x->a x,y->a^2 y})-proj,{2}]===ConstantArray[0,{2,2}],"invariance"];
need[Resolve[ForAll[{x,y,u,v},x^2+y^2>0&&x^4 u+y^2 v==0&&16 x^4 u+4 y^2 v==0,u v==0],Reals],"line"];
need[({1,1}.{1,-1}===0)&&({16,4}.{1,-1}=!=0),"off line"];
Print["Anisotropic example. Constant rank, homogeneous idempotent projection, positive weight at (1,1) kernel and no positive-weight line."];
