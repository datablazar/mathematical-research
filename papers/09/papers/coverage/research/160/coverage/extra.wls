(* Real local masses, strict deficit < 1/100. The analytic proof establishes
   the graph reduction. Check its polynomial inequalities independently. *)
ClearAll["Global`*"];
check[name_,q_] := If[TrueQ[q], Print["PASS ",name], Print["FAIL ",name," ",q]; Exit[1]];
gain[a_] := (1+2a)/(108+72a);
gap[t_] := (2/3+(t-2)/12-t/(t+1))/2;
check["unbalanced integer degrees",
 Reduce[t>=0 && t!=2 && t!=3 && gap[t]<1/60,t,Integers]===False];
check["a last edge at both ends",Reduce[
 r>=2/3 && s>=2/3 && (x-r)^2+(1-x-s)^2<2/100,{r,s,x},Reals]===False];
check["mixed mass threshold",Reduce[
 x<=1/5 && (x-1/4)^2+(x-1/3)^2<=2/100,x,Reals]===False];
check["strict mixed loss at 1/5", ((1/5-1/4)^2+(1/5-1/3)^2)/2===73/7200];
check["one split",Reduce[x>1/5 && (u-v)^2==x^2 &&
 (u-1/4)^2+(v-1/4)^2<=1/100,{u,v,x},Reals]===False];
start=((u+v+x-3/4)^2+(u-1/4)^2+(v-1/4)^2+(x-1/4)^2)/2;
sol=First@Solve[{2x+u==1,2v+u+x==1},{u,v}];
check["two splits, local deficit",Expand[(start/.sol)-(11/4 (x-4/11)^2+1/88)]===0];
check["two splits, old stronger local-only estimate fails",(start/.sol/.x->4/11)<3/224];
check["directed end equations",Reduce[2u+v+y==1 && 2v+u+y==1 &&
  2x+u+v==1 && (u!=v || 3(u+v)+2y!=2),{x,y,u,v},Reals]===False];
check["gain cap",Reduce[0<a<=1/16 && (gain[a]<=0 || gain[a]>1/100),a,Reals]===False];
delta=z/.First@Solve[1/3+z==2/3(1-1/3-a z),z];
check["closing the alternating path",Together[delta-1/(9+6a)]===0 &&
 Together[1/12-(2+a)delta/3-gain[a]]===0];
cycle[d_]:=Module[{m,rhs,t,row},
 m=SparseArray[Join[{{1,1}->3,{1,d}->2},Table[{i,i}->2,{i,2,d}],Table[{i,i-1}->1,{i,2,d}]],{d,d}];
 rhs=Prepend[ConstantArray[1,d-1],2];
 t=LinearSolve[m,rhs];row=2d-Total[t];
 Total[t]===d/3+1/12-gain[2^(1-d)] && Max[t]<=1/2 && Min[t]>=1/4 &&
 If[d==5,1-1/row===363/413,True]];
check["direct rational cyclic solves, odd d = 5 through 151",And@@Table[cycle[d],{d,5,151,2}]];
check["odd parity is essential to this recurrence", !cycle[6]];
