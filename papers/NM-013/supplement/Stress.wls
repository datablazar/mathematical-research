(* Local checks for the planar proof. No files are read or written. *)
check[name_, test_] := If[TrueQ[test], Print["PASS  ", name], Print["FAIL  ",name, "  ",InputForm[test]]; Abort[]];
Print["Mathematica   Exact checks except the labelled stress test"];
(* Positive examples of exact, arbitrarily close slope ratios. *)
aa = (m^2+1)^2; bb = (2 m)^2; dd = (m^2-1)^2;
ratio = ((m^2+1)^3-(2 m)^3)/(m^2-1)^3;
check["beta=3/2 exact collisions", Expand[aa-bb-dd]===0 &&
   Together[(m^2+1)^3-(2 m)^3-ratio (m^2-1)^3]===0];
check["ratio descends to 1 from above", ((Cancel[ratio/.m->1/t])/.t->0)===1 &&
   With[{f=Factor[ratio], df=Factor[D[ratio,m]]},Resolve[ForAll[m,m>1,f>1 && df<0],Reals]]];
check["relative inverse estimate, including q near 1",
  Resolve[ForAll[{x,u,t}, x>0 && 0<t<=1/10 && Abs[x-u]<=t x,
    u>0 && (1-t) (1+1/u) <= 1+1/x <= (1+t) (1+1/u)],Reals]];
(* High precision alone is not proof. The quadratic inverse is evaluated with 180 digits. *)
err = Table[With[{d=10^(40+k), h=10^40},
   With[{x=h/d, u=N[((d^2+2 d h+6)/(d+6)^2-1)/2,180]},
     Abs[Log[1+1/x]-Log[1+1/u]]]],{k,{1,12,32,64,100}}];
Print["High-precision beta=2, exponents 1,12,32,64,100. Max log shift = ", ToString[N[Max[err],7], InputForm]];
check["perturbed inverse stress", 0<Min[err] && Max[err]<10^-38];
(* Weighted homogeneous H for axes (2,3), positive degrees 6,3 and 0.
   Complex row with conjugation and real rank loss. *)
h0[x_,y_]:= (x^3-y^2)^2 + u^2 y^4 + (v y)^4 + z^2 (x^6+y^4);
check["mixed row degrees including zero", Expand[h0[t^2 x,t^3 y]-t^12 h0[x,y]]===0 &&
  Coefficient[h0[-1,y],y,4]===Expand[h0[0,1]] && h0[1,0]===1+z^2];
check["merging roots of a real sum of squares",
   Factor[Discriminant[h0[1,y]/.{v->0,z->0},y]]===256 u^4 (1+u^2)];
check["complex roots to real arms by modulus",
  Resolve[ForAll[{a,b,c}, a^2+b^2==1, (Abs[c]-1)^2 <= (c-a)^2+b^2], Reals]];
(* Kernel comparison in torus distance units; u is the top distance, v the translated distance. *)
check["translated tail at every dilation", Resolve[ForAll[{u,v,f},
   u>=3 && v>=u-1 && f>=1, f (1+u) <= 2 (1+f v)], Reals]];
check["near region in the other coordinate", Resolve[ForAll[{u,v,f},
   u>=0 && v>=0 && v>=u-1 && f>=1, 1+u <= 2 (1+f v)],Reals]];
(* Two weak bounds together with the volume cut. *)
mass = Integrate[1,{s,0,1}]+Integrate[1/s,{s,1,k},Assumptions->k>=1]+
  Integrate[k/s^2,{s,k,Infinity},Assumptions->k>=1];
check["normalised layer integral = 2 + log K", FullSimplify[mass==2+Log[k],k>=1]];
check["derivative for comparison of a power with inverse log",
  Simplify[D[(1+x) Exp[-b x],x] == (1-b-b x) Exp[-b x]]];
(* The axes and one off-axis kernel. *)
check["cone and line split in the example", Resolve[ForAll[{x,y,u,v},
   x^2+y^2>0 && x^4 u+y^2 v==0, u v<=0 && Implies[16 x^4 u+4 y^2 v==0,u v==0]], Reals]];
check["exact differential lift", Expand[x^4 (-y^2)+y^2 x^4]===0];
Print["All checks passed."];
