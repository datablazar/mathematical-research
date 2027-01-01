(* Example 4.2. Smooth part away from the origin. *)
need[test_] := If[!TrueQ[test], Print["FAILED ",test]; Exit[1]];
x = {x1,x2,x3,x4}; u = {1,1,0,0}/Sqrt[2];
mat = IdentityMatrix[4] - Outer[Times,u,u] + IdentityMatrix[4]/256;
s = Sqrt[x.mat.x]; r = Sqrt[x.x]; f = s-r/8;
need[Simplify[f /. Thread[x->u]] == -1/16];
Do[
 idx = {j,j+2}; v = x[[idx]]; p = (mat.x)[[idx]];
 lap = Total[Table[D[f,{z,2}],{z,v}]];
 exact = (386/256)/s - p.p/s^3 - (2/r-v.v/r^3)/8;
 need[Together[lap-exact] === 0];
 rot = Thread[x -> {(a+b)/Sqrt[2],(a-b)/Sqrt[2],c,d}];
 gap = 2*256^2*((257/256)*s^2 - p.p);
 sos = (a-(-1)^(j+1)*257*b)^2+512*a^2+2*257^2*{d,c}[[j]]^2;
 need[Expand[(gap /. rot)-sos] === 0];
 Print["Plane ",idx," exact Laplacian and sum of squares passed"],{j,2}];
Print["Witness value -1/16. No assertion about distributional extension."]
