(* Exact checks on the rescaled square geometry in rings.tex.
   h = h_j, r = X h/delta, u is the displacement parameter, g = gamma,
   A = t h/delta. For another column H denotes its scale.
   These inequalities are supporting checks only. *)

g = 1/100;
a = 1+8 h;
factor = (r+h u)/a;
domain = 0 < h <= 1/16 && 1 <= r <= 2 && -1/16 <= u <= 1/16;
centralError = 2 g+1/16;
farHorizontal = 8 Abs[h-H]-g H;
farVertical = (10-g) h;
phi = (x^2-y^2)/2+x^3/6;
field = {-D[phi,{y,2}],D[phi,{x,2}]};
checks = {
  "Affine field" -> (field === {1, 1+x}),
  "Differential constraint" -> Simplify[D[field[[1]],{x,2}]+D[field[[2]],{y,2}]==0],
  "Half < t h / delta < 2" -> Resolve[ForAll[{h,r,u},domain \[Implies] 1/2 < factor < 2],Reals],
  "Whole selected square lies in affine region" -> (centralError+2 g < 1/2),
  "Angle intervals disjoint" -> Resolve[ForAll[h,0 < h <= 1/16 \[Implies] 10 h/a > 2 g h],Reals],
  "Unselected columns farther than 5 h" -> Resolve[
    ForAll[{h,H},0 < h <= 1/16 && 0 < H <= 1/16 && (H <= h/4 || H >= 4 h)
       \[Implies] farHorizontal > 5 h],Reals],
  "Unselected rows farther than 9 h" -> Resolve[
    ForAll[h,0 < h <= 1/16 \[Implies] farVertical > 9 h],Reals],
  "Those separations exclude the support" -> (5/2-centralError>1 && 9/2-centralError>1),
  "No translated support meets a sample" ->
    ((1+g/16)/4 + (1/4+1/(8*16*16))*(3/2+g/16) < 1),
  "Endpoint gap survives uniform component errors" -> (1/16-2/64>0 && 1-1/16-1/64>3/4),
  "Error absorbed by column weight for h >= 8 delta" -> Resolve[
    ForAll[{h,d},0 < d && 8 d <= h <= 1/16 \[Implies] h^3/d^2 >= 512 d],Reals]
};
Scan[Function[item,If[TrueQ[Last[item]],Print["PASS  ",First[item]],
    Print["FAILED  ",First[item]]; Abort[]]],checks];
(* Independent checks for the local inequalities in peaks.tex.
   All inputs are exact. This calculation uses the whole ratio interval. *)

verify[name_, test_] := If[TrueQ[test], Print[name, "   PASS"],
  Print[name, "   FAILED   ", InputForm[test]]; Abort[]];

verify["Fejer second moment", FullSimplify[
  1 + 2 Sum[(1 - h/m)^2, {h, 1, m-1}] == (2 m^2+1)/(3 m),
  Assumptions -> Element[m, Integers] && m >= 1]];
(* Normalise by S A times the old g, with an extra delta for component 1.
   Allow 1 percent for each of the two first-component exclusions.
   For component 2 allow 1 percent each for T/A-1 and the averaging error. *)
verify["post-exclusion ratio", Resolve[ForAll[{x,y},
  Implies[47/50 <= x <= 51/50 && 49/50 <= y <= 51/50,
          9/10 <= x/y <= 11/10]], Reals]];
score[z_] := z/(1+z^2);
verify["strict margin throughout band", Resolve[ForAll[{t,r},
  Implies[0 < t <= 1/4 && 9/10 <= r <= 11/10,
          23 t/20 <= score[3 r t/2] <= 33 t/20]], Reals]];
verify["wrong centre delta=t misses lower edge", Resolve[ForAll[t,
  Implies[0 < t <= 1/4, score[t] < t]], Reals]];
verify["sweep, ratio z at most one", Resolve[ForAll[z,
  Implies[0 < z <= 1, z/2 <= score[z] <= z &&
          z^2/2 <= (1+z^2) score[z]^2]], Reals]];
Print["These are scalar checks only."];
