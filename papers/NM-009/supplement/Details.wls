(* Exact checks for Sections 2 and 3. No floating point quadrature. *)
ClearAll["Global`*"];
need[q_, tag_] := If[!TrueQ[q], Print["FAILED ", tag]; Exit[1]];
alpha = {{6,0},{4,1},{2,2},{0,3}};
need[alpha.{1,2} == ConstantArray[6,4], "weighted degree"];
ord = Total /@ alpha;
(* Frequency (a,a) and ordinary order give different powers of a.
   Both signs WITHIN each parity class matter. *)
v = Table[a^k D[Cos[th],{th,k}],{k,ord}];
cov = Map[Integrate[#,{th,0,2 Pi}]/(2 Pi)&, Outer[Times,v,v],{2}];
phase = Table[a^(j+k) Cos[(j-k) Pi/2]/2,{j,ord},{k,ord}];
need[cov === phase, "signed covariance"];
need[cov[[1,3]] === -a^10/2 && cov[[2,4]] === -a^8/2, "quarter turns"];
unsigned = Table[If[EvenQ[j-k], a^(j+k)/2, 0],{j,ord},{k,ord}];
need[Count[Flatten[cov-unsigned],Except[0]] == 4, "deliberate sign loss"];
Do[
  rem = cov[[j;;,j;;]];
  diag = Limit[rem/a^(2 ord[[j]]),a->Infinity];
  need[diag === DiagonalMatrix[UnitVector[5-j,1]]/2, "projected rank one"],
  {j,4}];
Print["Degree six. Four projected limits, four wrong entries if phase signs are lost."];

(* A single coordinate survives the scaled cosine test. Compare with
   the wrong direction of scaling and check the one-dimensional barrier. *)
Do[
  shifted = (v /. th -> th-ord[[j]] Pi/2)/a^ord[[j]];
  need[Limit[shifted[[j;;]],a->Infinity] === UnitVector[5-j,1] Cos[th],"distinguished cosine"],
  {j,4}];
badWeights = {1,2};
bad = MapThread[a^#1 Cos[th+(#2-First[ord]) Pi/2]&, {alpha.badWeights,ord}];
retained = Limit[bad/a^(First[alpha].badWeights),a->Infinity];
need[retained==={Cos[th],Sin[th],-Cos[th],-Sin[th]},"a tied scaling retains all four terms"];
g[y_] := u+v0 y-q0 y^2;
gap = Expand[g[y+h Cos[th]]+g[y-h Cos[th]]-2 g[y]];
need[gap===-2 q0 h^2 Cos[th]^2,"barrier identity"];
need[Integrate[gap,{th,0,2 Pi}]==-2 Pi q0 h^2,"strict barrier integral"];
need[Resolve[ForAll[{r,t},t>0&&0<=r<t,2 r (t-r)/t<=t/2],Reals],"periodic error"];
need[Resolve[ForAll[{s0,m0},0<=m0<=1&&0<s0,s0 m0<=s0],Reals],"weighted box tolerance"];
Print["Four cosine limits, equal-score control, barrier integral and periodic error bound."];

(* A smooth cutoff has arbitrary Taylor coefficients at an interior point.
   Check the product rule for every possible hit. L is the high frequency.
   The polynomial is a local jet, not a compactly supported test function. *)
jet = Sum[c[i,j] x^i y^j/(i! j!),{i,0,6},{j,0,3}];
phase0 = th + L p x + L^2 q y;
hits=0;
Do[
 {m,n}=idx;
 lhs = D[jet Cos[phase0],{x,m},{y,n}] /. {x->0,y->0};
 rhs = Sum[Binomial[m,i] Binomial[n,j] c[i,j] L^(6-i-2 j) p^(m-i) q^(n-j)
           Cos[th+(m+n-i-j) Pi/2],{i,0,m},{j,0,n}];
 need[Expand[lhs-rhs] === 0,"cutoff jet"];
 lead=c[0,0] p^m q^n Cos[th+(m+n) Pi/2];
 need[Exponent[lhs-L^6 lead,L] <= 5, "remainder loses a power"];
 hits += (m+1)(n+1)-1,{idx,alpha}];
Print["Cutoff calculation. ",hits," nonprincipal product terms lose at least one power."];
(* Exact sharp vector example. A common shift gives all vector representations. *)
need[Resolve[ForAll[{x,y}, (2 x+y)^2 + 3 y^2 <= (Abs[x]+Abs[y]+Abs[x+y])^2],Reals],
   "vector inequality"];
vertices={{2,0},{1,Sqrt[3]},{0,0}};
normsq[z_]:=z.z;
rad=normsq[# + {x,y}]& /@ vertices;
need[Expand[Mean[rad]-normsq[Mean[vertices]+{x,y}]-4/3] === 0, "centroid"];
need[FullSimplify[rad /. Thread[{x,y}->-Mean[vertices]]] == ConstantArray[4/3,3],
  "attainment"];
need[4/3>1,"no vector extension at one"];
Print["Vector target. Pointwise constant one. Least squared coefficient radius 4/3."];
