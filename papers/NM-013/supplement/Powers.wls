(* Power estimates, the averaged cutoff and the swept boxes.
   Algebraic reductions are separate from the analytic estimates. *)
need[tag_,test_] := If[TrueQ[test],Print["PASS  ",tag],
    Print["FAILED  ",tag,"  ",InputForm[test]];Abort[]];

(* r=x^(2d), a=y^(2d), q=1+1/d. By homogeneity set y=1 first.
   The slack, after removing (x-1)^2, has nonnegative coefficients. *)
positiveCoefficients[g_] := Module[{f=Cancel[g/(x-1)^2]},
  PolynomialQ[f,x] && Min[CoefficientList[f,x]]>=0];
cases={1,2,3,4,5,6,7,8,12,16,32,64,128,256};
need["two power gaps by coefficient signs for 14 rational powers",
 And@@Table[With[{r=x^(2d),p=1+1/d},
   With[{gap=r x^2-1-p(r-1)},
    positiveCoefficients[gap-r(x-1)^2] &&
    positiveCoefficients[gap-(x^(d+1)-1)^2/d]]],{d,cases}]];
need["zero arguments and unit power", Resolve[ForAll[p,1<=p<=2,
    0<=p-1<=1],Reals] && Expand[t-u-1(t-u)]===0];

(* The underlying weighted AM-GM coefficient identities. *)
need["weighted exponents, whole interval",Resolve[ForAll[p,1<=p<=2,
  2-p>=0 && 2(p-1)>=0 && (2-p)+2(p-1)==p &&
  (2-p)p+2(p-1)p/2==p && 2(p-1)p/2==p(p-1)],Reals]];
need["upper-branch cutoff integral and radial derivative",And@@Table[
  With[{u=(t-h)^(p+1)/((p+1) h),v=(t-2 h)^(p+1)/((p+1) h)},
    FullSimplify[D[u-v,t]==((t-h)^p-(t-2 h)^p)/h,t>2h>0] &&
    FullSimplify[h D[u,t]==(t-h)^p,t>h>0]],{p,{1,257/256,17/16,9/8,5/4}}]];
(* At r/h=2, H^2/h^q=1/(q+1) gives a uniform lower bound. *)
need["cutoff contact, including the endpoint q=1",
 Resolve[ForAll[p,1<=p<=5/4,4/9<=1/(p+1)<=1/2],Reals]];
need["positive quadrant cutoff with order exchange",
 With[{f=PiecewiseExpand[Max[0,Min[x-u y,y-u x]]-
          Max[0,Min[x,y]-u Max[x,y]],True,Reals]},
   Resolve[ForAll[{x,y,u},0<=u<1,f==0],Reals]]];

(* The compact path has future support 4, and the open radius is 5.
   The shifted subbox lies in the central 3/4 of the larger box. *)
need["nested open boxes and shifted box inclusion",
 Resolve[ForAll[{t,z,a},0<=t<=1/2 && -4(1-t)<=z<=4(1-t) &&
    -5t<=a<=5t, -5<z+a<5],Reals] &&
 Resolve[ForAll[{a,y},-4<=a<=4 && -1/4<=y<=1/4,
        -3/4<=a/8-y<=3/4],Reals]];
need["delay mass and moment", Sum[2^(-k-1),{k,0,Infinity}]==1 &&
   Sum[(b+k) 2^(-k-1),{k,0,Infinity}]==b+1];
Print["All checks passed."];
