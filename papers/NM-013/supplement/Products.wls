(* Deterministic lower bound for the maximum of the Riesz products.
   Constant terms are computed by convolution of finite Laurent polynomials. *)
need[q_, tag_] := If[!TrueQ[q], Print["FAILED ",tag]; Abort[]];
p[x_] := 1 + x/2 - x^2/12;
need[Resolve[ForAll[x,-1<=x<=1,p[x]>=Sqrt[1+x]],Reals],"majorant"];
need[Expand[144 (p[x]^2-1-x)-x^2 (x^2-12 x+12)]===0,"identity"];
need[FullSimplify[p[Cos[u]]==23/24+Cos[u]/2-Cos[2u]/24],"support"];
Print["Degree-two majorant passes on [-1,1]. Mean 23/24."];
(* Absolute integer frequencies. Arbitrary unit rational complex phases.
   The indeterminate z represents the unit circle. No quadrature is used. *)
phases={1,-1,I,(3+4 I)/5,(5-12 I)/13};
ct[pol_]:=Coefficient[pol,z,0];
test[ratio_,n_,tf_]:=Module[{g=1,y=0,c,k,a,q,prev,errors=0},
  Do[
    k=ratio^(j-1); a=If[tf,phases[[j]],1];
    c=(a z^k+Conjugate[a] z^(-k))/2; prev=y;
    g=Expand[g (1+c)]; y=Expand[g+y p[c]];
    need[ct[g]===1,"unit mass"];
    q=ct[g]+23 ct[prev]/24;
    If[ct[y]=!=q,errors++];
    If[ratio>=3,need[ct[y]==24(1-(23/24)^j),"mixed mean"]];
    ,{j,1,n}];
  errors];
Do[need[test[r,5,phase]===0,"lacunary separation"],{r,{3,4,5}},{phase,{False,True}}];
need[test[2,5,False]>0,"overlapping frequency control"];
Print["Five factors at ratios three, four and five, zero and rational complex phases. Ratio two breaks the mixed recurrence."];
need[Resolve[ForAll[{g,s,m},g>=0&&m>=0&&s>=0&&g<=Sqrt[m] s,
     94 g<=47^2 m+s^2],Reals],"quadratic comparison"];
Print["Final square inequality. Lower bound n/47 with normalised measure."];
