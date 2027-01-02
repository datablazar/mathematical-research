(* Exact computations. Continuous estimates, domains and constants are in the article. *)
check[tag_, expr_] := If[TrueQ[expr], Print["PASS  ",tag],
   Print["FAILED  ",tag,"  ",InputForm[expr]]; Abort[]];
(* Running maximum, x/M=t^2, y/M=s^2. *)
check["running maximum below record", Resolve[ForAll[{s,t},
   0<=s<=1 && 0<=t<=1, (s^2-t^2)^2<=4(s-t)^2],Reals]];
check["running maximum above record", Resolve[ForAll[{s,t},
   s>=1 && 0<=t<=1, (1-t^2)(2s^2-1-t^2)<=4(s-t)^2],Reals]];
value[a_,t_]:=Piecewise[{{a^2/2-t^2,2t<=a}},(t-a)^2];
slope[a_,t_]:=Piecewise[{{-1,2t<=a}},1-a/t];
check["endpoint tangent and bounded slope",With[{b=value[a,t],d=slope[a,t]},
 Resolve[ForAll[{a,t},a>=0 && t>=0, (t-a)^2<=2b && -1<=d<=1],Reals]]];
check["endpoint potential, all nonnegative arguments",
 With[{b=value[a,t],d=slope[a,t],c=value[a,s]},
 Resolve[ForAll[{a,t,s},a>=0 && t>=0 && s>=0,
       c-b<=d (s^2-t^2)+2(s-t)^2],Reals]]];
check["from changes of scores to changes of square roots", Resolve[ForAll[{s,t,b,c},
   s>=0 && t>=0 && b>=0 && c>=0 && Abs[t^2-s^2]<=b s+c,
   (t-s)^2<=b^2+2c],Reals]];
check["signed minimum and predictable drift",
 With[{identity=PiecewiseExpand[Max[Min[x,y],0]-Max[x,0]-Max[y,0]+Max[0,x,y],True,Reals]},
       Resolve[ForAll[{x,y},identity==0],Reals]]];
check["rescaled determinant isolates change of ratio",
 Expand[Det[{{u,t v},{r u,t s v}}]-u t v(s-r)]===0];
check["sum of rescaled forcing costs", Sum[2^-j (1+j),{j,0,Infinity}]===4];
(* Taylor coefficient r is multiplied by filter[2^r]. Odd coefficients 
   below 2a-1 vanish. Include cases p>2a. *)
exponents[a_,p_] := Join[Range[0,p-2,2],Range[2a-1,p+2a-3,2]];
filter[rs_,z_] := Times@@((1-z/2^#)& /@rs);
cases=Flatten[Table[{a,p},{a,3,13},{p,2,32,2}],1];
check["general filter, 176 pairs of orders", AllTrue[cases, Function[ap,
   Module[{a=ap[[1]],p=ap[[2]],rs},
    rs=exponents[a,p];
    Length[rs]===p && DuplicateFreeQ[rs] &&
    AllTrue[Range[0,p+2a-2],Function[r,
      ((OddQ[r] && r<2a-1) || (EvenQ[r] && r>=p)) ||
          filter[rs,2^r]===0]]]]]];
check["deleted factors leave uncancelled jets",
  AllTrue[cases,Function[ap,With[{rs=exponents@@ap},
    AllTrue[rs,Function[r,filter[DeleteCases[rs,r],2^r]=!=0]]]]]];
check["contraction factors after one difference",
  AllTrue[cases,Function[ap,AllTrue[Rest[exponents@@ap],Function[r,0<2^-r<=1/4]]]]];
(* Right derivatives of the infinite product: P(z)=q(z)P(z/2).
   Use order a=8 and a model even Taylor jet for the smooth factor. *)
f=Exp[-c z]/c;
Do[f=Together[-D[f,c]/(2 (a-1)c)],{a,2,8}];
base=Simplify[(f/.c->1)/(f/.{c->1,z->0})];
qjet=CoefficientList[Normal@Series[base (1-z^2+z^4/2),{z,0,28}],z];
pj[0]=1;
pj[i_Integer?Positive] := pj[i]=Together[
   Sum[qjet[[i-j+1]] pj[j] 2^-j,{j,0,i-1}]/(1-2^-i)];
check["matched through order 14 and a genuine jump at 15",
  Table[pj[j],{j,1,13,2}]===ConstantArray[0,7] && pj[15]=!=0];
check["direct dyadic jets, orders 2,4,6,8,10,12",
  And@@Table[With[{s=filter[exponents[8,p],x]},
    And@@Table[If[j<p || OddQ[j],
      Sum[Coefficient[s,x,i] 2^(i j) pj[j],{i,0,p}]===0,True],
         {j,0,p+14}]],{p,2,12,2}]];
check["uncorrected single difference fails after division",
   pj[15] (1-2^15)=!=0 && pj[17] (1-2^17)=!=0];
check["lift on both families, p and q even through 12",
 And@@Flatten@Table[Expand[{x^p,y^q}.{y^q,-x^p}]===0 &&
    Expand[(-1)^(p/2) (I h)^p-h^p]===0 &&
    And@@Table[sgn^q===1,{sgn,{-1,1}}],{p,2,12,2},{q,2,12,2}]];
check["different signs off the axes",
 Resolve[ForAll[{x,y,u,v},x^2+y^2>0 && x^4 u+y^2 v==0,u v<=0],Reals]];
row={x^8+I x^2 y (y^2-2x^4),x^8+y^4};
check["irrational branch", Simplify[(row.{5,-1})/.y->Sqrt[2] x^2]===0 &&
    Simplify[(row.{5,-1})/.y->-Sqrt[2] x^2]===0];
check["complex directions at the axis, odd orders 3 through 23",
  And@@Table[With[{b={x^(2p),-x^(2p-4)y^2-I y^p}},
    Expand[(b/.{x->1,y->t}).{t^2+I t^p,1}]===0 &&
    Expand[(b/.{x->-x,y->-y})-ComplexExpand[Conjugate[b]]]==={0,0}],{p,3,23,2}]];
Print["All checks passed."];
