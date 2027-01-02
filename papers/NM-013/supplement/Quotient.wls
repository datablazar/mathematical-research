(* Independent local checks for the sign upper argument. All arithmetic is exact.
   A one-sided jet has only even powers or odd powers >= 2a-1.
   A nonzero jet at the last cancelled odd order tests necessity of that root. *)

fail[name_] := (Print["FAILED ", name]; Abort[]);
require[name_, value_] := If[!TrueQ[value], fail[name]];

rem = (1 - t^2) (2 s^2 - 1 - t^2);
slack = 4 (s - t)^2 - rem;
require["running maximum anchor",
  Expand[(slack /. s -> 1) - (1 - t)^2 (3 - 2 t - t^2)] === 0];
require["running maximum slope",
  Expand[D[slack, s] - 4 ((1 + t^2) (s - 1) + (1 - t)^2)] === 0];
Print["Running maximum slack at s=1 and its derivative factored exactly."];

(* Mock multiplier with every allowable coefficient nonzero. The denominator
   and sign for the two half-lines are retained in the quotient. *)
count = 0;
negative = 0;
Do[
  even = Range[2, p - 2, 2];
  odd = Range[2 a - 1, 2 a + p - 3, 2];
  roots = Join[{0}, even, odd];
  poly[z_] = Expand[Times @@ (1 - z/2^roots)];
  require["roots", And @@ Table[poly[2^r] == 0, {r, roots}]];
  require["order", Exponent[poly[z], z] == p];
  require["survivor", poly[2^p] != 0];
  require["inverse cost", Times @@ (1 - 2^(-Rest[roots])) >= 1/2];
  require["coefficient cost", Total[Abs[CoefficientList[poly[z], z]]] <= 4];
  d = 2 a - 2;
  allowed[n_] := Boole[EvenQ[n] || n >= 2 a - 1];
  (* Signs of the matching odd coefficients are reflected across zero. *)
  jet[sgn_, beta_, coeff_] := Module[{inv, out, h, den, num},
    den = Table[allowed[r] (sgn/256)^r, {r, 0, d}];
    num = Table[allowed[r] (sgn beta)^r coeff[2^r], {r, 0, p + d}];
    If[!AllTrue[Take[num, p], # == 0 &], Return["pole"]];
    out = ConstantArray[0, d + 1];
    Do[out[[h+1]] = num[[h+p+1]] - Sum[den[[i+1]] out[[h-i+1]], {i, 1, h}], {h, 0, d}];
    out
  ];
  bad[z_] = Expand[Times @@ (1 - z/2^Most[roots])];
  Do[
    jp = jet[1, beta, poly]; jm = jet[-1, beta, poly];
    require["half-jet agreement", ListQ[jp] && jp === jm && First[jp] != 0];
    count++;
    bp = jet[1, beta, bad]; bm = jet[-1, beta, bad];
    require["removed odd root must fail",
       ListQ[bp] && ListQ[bm] && Take[bp, 2 a - 3] === Take[bm, 2 a - 3] &&
       bp[[2 a - 2]] != bm[[2 a - 2]]];
    negative++,
    {beta, {1, 1/2, 1/8}}],
  {p, 2, 16, 2}, {a, 2, 7}];
Print["One-sided quotient controls passed = ", count, ". Removed-last-odd-root controls detected = ", negative, "."];
require["weighted sum", Sum[(1+n)/2^n, {n, 0, Infinity}] == 4];
Print["Dyadic cost sum equals 4."];
Print["PASS"];
