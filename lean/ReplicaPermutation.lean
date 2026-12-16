import Init
open Std Lean.Grind

namespace ReplicaPermutation

/-! ### Part 1: Abstract `OrderedRing` Elimination for the Replica-Permutation Coupling -/

section AbstractCoupling
variable {R : Type} [CommRing R]

/-- Exact partition-entropy combination in `(2 - lam2) * (B1) + lam2 * (B2) - lam2 * (Bucket)`:
    substituting `HPi = HPiV + I` yields `2 * HPiV + (lam2 * c) * I`. -/
theorem partition_entropy_cancellation
    {HPiV I c lam2 : R} :
    (2 - lam2) * HPiV + lam2 * (HPiV + I) + lam2 * (c - 1) * I
      = 2 * HPiV + (lam2 * c) * I := by
  grind

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- Redundancy of the third bound `2 * s / (t + c * nu)` whenever `c <= 2`
    and `0 <= lam2 <= 1`: we have `lam2 * c <= 2`, so
    (1) `2 * HPiV + (lam2 * c) * I <= 2 * (HPiV + I)` for `0 <= I`, and
    (2) `lam2 * t <= 2 * (s - nu)` automatically implies
        `lam2 * (t + c * nu) <= 2 * s` for `0 <= nu`. -/
theorem third_bound_redundant
    {HPiV I s nu t c lam2 : R}
    (hI : 0 ≤ I)
    (hnu : 0 ≤ nu)
    (hlam2_nonneg : 0 ≤ lam2)
    (hlam2_le_one : lam2 ≤ 1)
    (hc_le_two : c ≤ 2)
    (hlam2_cap : lam2 * t ≤ 2 * (s - nu)) :
    2 * HPiV + (lam2 * c) * I ≤ 2 * (HPiV + I) ∧
    lam2 * (t + c * nu) ≤ 2 * s := by
  have hlc : lam2 * c ≤ 2 := by
    have h1 : lam2 * c ≤ lam2 * 2 :=
      OrderedRing.mul_le_mul_of_nonneg_left hc_le_two hlam2_nonneg
    have h02 : (0 : R) ≤ 2 := by grind
    have h2 : lam2 * 2 ≤ 1 * 2 :=
      OrderedRing.mul_le_mul_of_nonneg_right hlam2_le_one h02
    grind
  have hIterm : (lam2 * c) * I ≤ 2 * I :=
    OrderedRing.mul_le_mul_of_nonneg_right hlc hI
  have hnuterm : (lam2 * c) * nu ≤ 2 * nu :=
    OrderedRing.mul_le_mul_of_nonneg_right hlc hnu
  constructor <;> grind

/-- Replica-permutation coupling `(B1) + (B2)` combined with the joint-merge
    bucket optimization bound (Section 6.4). For `1 <= c <= 2` and
    `0 <= lam2 <= 1`, forming `(2 - lam2) * (B1) + lam2 * (B2) + M - lam2 * (Bucket)`
    cancels `C` and `N` identically and completely removes `+(c - 1) * nu` from
    the denominator of `lam2`, requiring only `lam2 * t <= 2 * (s - nu)`. -/
theorem replica_permutation_elimination
    {TJ Hq Gshuf Ed HPi HPiV I C N M D eth s nu t c lam2 : R}
    (hc_le_two : c ≤ 2)
    (hEd : 0 ≤ Ed)
    (hI : 0 ≤ I)
    (hM : 0 ≤ M)
    (hlam2_nonneg : 0 ≤ lam2)
    (hlam2_le_one : lam2 ≤ 1)
    (hlam2_cap : lam2 * t ≤ 2 * (s - nu))
    (hChain : HPi = HPiV + I)
    (hB1 : s * Ed - HPiV ≤ Gshuf)
    (hB2 : s * Ed - HPi + C + N ≤ Gshuf)
    (hHPi : HPi ≤ nu * Ed)
    (hBucket : TJ - Hq ≤ c * D + c * eth + t * Ed + (c - 1) * I + C + M + N) :
    lam2 * (TJ - Hq) ≤ 2 * Gshuf + M + lam2 * (c * D + c * eth) := by
  have h2ml_nonneg : 0 ≤ 2 - lam2 := by grind
  have hB1w : (2 - lam2) * (s * Ed - HPiV) ≤ (2 - lam2) * Gshuf :=
    OrderedRing.mul_le_mul_of_nonneg_left hB1 h2ml_nonneg
  have hB2w : lam2 * (s * Ed - HPi + C + N) ≤ lam2 * Gshuf :=
    OrderedRing.mul_le_mul_of_nonneg_left hB2 hlam2_nonneg
  have hGsum : 2 * (s * Ed) - (2 - lam2) * HPiV - lam2 * HPi + lam2 * C + lam2 * N ≤ 2 * Gshuf := by
    have hadd : (2 - lam2) * (s * Ed - HPiV) + lam2 * (s * Ed - HPi + C + N)
        ≤ (2 - lam2) * Gshuf + lam2 * Gshuf := by grind
    have hlhs : (2 - lam2) * (s * Ed - HPiV) + lam2 * (s * Ed - HPi + C + N)
        = 2 * (s * Ed) - (2 - lam2) * HPiV - lam2 * HPi + lam2 * C + lam2 * N := by grind
    have hrhs : (2 - lam2) * Gshuf + lam2 * Gshuf = 2 * Gshuf := by grind
    rw [hlhs, hrhs] at hadd
    exact hadd
  have hBuckw : lam2 * (TJ - Hq) ≤
      lam2 * (c * D + c * eth) + (lam2 * t) * Ed + (lam2 * (c - 1)) * I
      + lam2 * C + lam2 * M + lam2 * N := by
    have hb := OrderedRing.mul_le_mul_of_nonneg_left hBucket hlam2_nonneg
    have hre : lam2 * (c * D + c * eth + t * Ed + (c - 1) * I + C + M + N)
        = lam2 * (c * D + c * eth) + (lam2 * t) * Ed + (lam2 * (c - 1)) * I
          + lam2 * C + lam2 * M + lam2 * N := by grind
    rw [hre] at hb
    exact hb
  have hlc : lam2 * c ≤ 2 := by
    have h1 : lam2 * c ≤ lam2 * 2 :=
      OrderedRing.mul_le_mul_of_nonneg_left hc_le_two hlam2_nonneg
    have h02 : (0 : R) ≤ 2 := by grind
    have h2 : lam2 * 2 ≤ 1 * 2 :=
      OrderedRing.mul_le_mul_of_nonneg_right hlam2_le_one h02
    grind
  have hIterm : (lam2 * c) * I ≤ 2 * I :=
    OrderedRing.mul_le_mul_of_nonneg_right hlc hI
  have hEdterm : (lam2 * t) * Ed ≤ 2 * (s * Ed) - 2 * (nu * Ed) := by
    have h1 := OrderedRing.mul_le_mul_of_nonneg_right hlam2_cap hEd
    have h2 : 2 * (s - nu) * Ed = 2 * (s * Ed) - 2 * (nu * Ed) := by grind
    rw [h2] at h1
    exact h1
  have hMterm : lam2 * M ≤ M := by
    have h1 := OrderedRing.mul_le_mul_of_nonneg_right hlam2_le_one hM
    grind
  have hEntComb : (2 - lam2) * HPiV + lam2 * HPi + (lam2 * (c - 1)) * I ≤ 2 * HPi := by
    have hId : (2 - lam2) * HPiV + lam2 * HPi + (lam2 * (c - 1)) * I
        = 2 * HPiV + (lam2 * c) * I := by grind
    rw [hId]
    grind
  grind

/-- Passing from the replica-permutation bound on `2 * Gshuf + M` (where
    `M = TJ - Tbar`) to the single-sign i.i.d. low-word return inequality:
    given `2 * Hq + 2 * Gshuf - Tbar - Dsum <= hRet`, eliminating `2 * Gshuf`
    yields `(2 - lam2) * Hq - (1 - lam2) * TJ - Dsum - lam2 * (c * D + c * eth) <= hRet`. -/
theorem low_word_return_combine
    {hRet Hq TJ Tbar Dsum Gshuf D eth c lam2 : R}
    (hShuf : lam2 * (TJ - Hq) ≤ 2 * Gshuf + (TJ - Tbar) + lam2 * (c * D + c * eth))
    (hTrans : 2 * Hq + 2 * Gshuf - Tbar - Dsum ≤ hRet) :
    (2 - lam2) * Hq - (1 - lam2) * TJ - Dsum - lam2 * (c * D + c * eth) ≤ hRet := by
  grind

/-- When `t <= B0`, replacing `(t / B0) * (M + N)` by `M + N` is valid whenever
    `M >= 0` and `N >= 0` (cleared denominator `B0 >= t > 0`). -/
theorem margin_monotone_in_B0
    {t B0 M N : R}
    (htB0 : t ≤ B0) (hM : 0 ≤ M) (hN : 0 ≤ N) :
    t * (M + N) ≤ B0 * (M + N) := by
  have hMN : 0 ≤ M + N := by grind
  exact OrderedRing.mul_le_mul_of_nonneg_right htB0 hMN

end AbstractCoupling

/-! ### Part 2: Exact Kernel-Decidable Rational Certificates (Zero Axioms) -/

/-- Exact rational number `num / den` with strictly positive denominator `den > 0`.
    Pure `Int` arithmetic (no `Nat.gcd` recursion in the kernel) keeps `decide`
    fast and well inside tight memory budgets. -/
structure QRat where
  num : Int
  den : Int

def qInt (n : Int) : QRat := { num := n, den := 1 }
def qRat (n d : Int) : QRat := { num := n, den := d }
def qAdd (a b : QRat) : QRat := { num := a.num * b.den + b.num * a.den, den := a.den * b.den }
def qSub (a b : QRat) : QRat := { num := a.num * b.den - b.num * a.den, den := a.den * b.den }
def qMul (a b : QRat) : QRat := { num := a.num * b.num, den := a.den * b.den }
def qDiv (a b : QRat) : QRat :=
  if b.num > 0 then { num := a.num * b.den, den := a.den * b.num }
  else if b.num < 0 then { num := -a.num * b.den, den := a.den * (-b.num) }
  else { num := 0, den := 1 }
def qEq (a b : QRat) : Bool := decide (a.den > 0 ∧ b.den > 0 ∧ a.num * b.den = b.num * a.den)
def qLt (a b : QRat) : Bool := decide (a.den > 0 ∧ b.den > 0 ∧ a.num * b.den < b.num * a.den)
def qLe (a b : QRat) : Bool := decide (a.den > 0 ∧ b.den > 0 ∧ a.num * b.den ≤ b.num * a.den)
def qMax (a b : QRat) : QRat := if qLe a b then b else a
def qPos (a : QRat) : QRat := qMax (qInt 0) a

def checkTwoCutoffCert
    (A nu t c s l2 l1s Bmin epsJ slopeCap nuCap
     p1 w2_1 th1 lf1 D1 w2_2 th2 lf2 D2 : QRat)
    (grid : List QRat) : Bool :=
  let q0 := qInt 0
  let q1 := qInt 1
  let q2 := qInt 2
  let q3 := qInt 3
  let q4 := qInt 4
  let p2 := qSub q1 p1
  let w1_1 := qSub (qSub q1 w2_1) th1
  let w1_2 := qSub (qSub q1 w2_2) th2
  let threeMinusC := qSub q3 c
  let cMinusOne := qSub c q1
  let mu := qDiv (qSub q2 c) threeMinusC
  let aPar := qDiv t threeMinusC
  let B0 := qDiv (qSub (qMul c A) t) cMinusOne
  let xi := qAdd A s
  let hi := qAdd A (qDiv s q2)
  let alpV := qDiv s A
  let cret := qSub q3 (qMul q2 alpV)
  let a0 := qSub q1 (qMul (qMul q2 alpV) (qSub q1 mu))
  let b0 := qMul (qSub (qMul q2 aPar) A) alpV
  let l2Cap := qDiv (qMul q2 (qSub s nu)) t
  let l2Old := qDiv (qMul q2 (qSub s nu)) (qAdd t (qMul cMinusOne nu))
  let twoS := qMul q2 s
  let l1AtBmin := qDiv twoS Bmin
  let d1 := qSub (qAdd (qMul w2_1 l2) (qMul th1 (qSub q2 a0))) (qMul q2 mu)
  let d2 := qSub (qAdd (qMul w2_2 l2) (qMul th2 (qSub q2 a0))) (qMul q2 mu)
  let c0_1 := qSub (qSub (qSub q1 (qMul w1_1 l1s)) (qMul w2_1 l2)) (qMul q2 th1)
  let c0_2 := qSub (qSub (qSub q1 (qMul w1_2 l1s)) (qMul w2_2 l2)) (qMul q2 th2)
  let ceff1 := qAdd (qMul (qMul w2_1 c) l2) (qMul th1 cret)
  let ceff2 := qAdd (qMul (qMul w2_2 c) l2) (qMul th2 cret)
  let H1 := qAdd (qMul q2 aPar) (qMul th1 b0)
  let H2 := qAdd (qMul q2 aPar) (qMul th2 b0)
  let Hbar := qAdd (qMul p1 H1) (qMul p2 H2)
  let thBar := qAdd (qMul p1 th1) (qMul p2 th2)
  let oneMTh := qSub q1 thBar
  let openOk :=
    qLt q0 p1 && qLt p1 q1 &&
    qLt q0 w1_1 && qLe q0 w2_1 && qLe q0 th1 &&
    qLt q0 w1_2 && qLe q0 w2_2 && qLe q0 th2 &&
    qLt q1 A && qLe A q2 &&
    qLt q1 c && qLe c q2 &&
    qLt (qSub q1 (qDiv A q2)) nu &&
    qLt (qAdd q1 nu) t &&
    qLt (qSub q3 t) c &&
    qLt Bmin B0 && qLt A Bmin && qLt t A && qLe q1 t &&
    qLt (qDiv cMinusOne c) slopeCap &&
    qLt nu nuCap &&
    qLt (qMul q2 nuCap) (qSub Bmin t) &&
    qLt nuCap (qDiv (qSub Bmin t) c) &&
    qLt (qAdd s nu) q1 &&
    qLt (qAdd (qDiv xi q2) nu) A &&
    qLt twoS A &&
    qLt (qMul q2 nu) epsJ && qLt epsJ (qSub Bmin t) &&
    qLt (qAdd (qAdd t (qMul q2 epsJ)) nu) xi &&
    qLt q0 l2 && qLt l2 q1 && qLt l2 l2Cap && qLt l2Old l2 &&
    qLt (qMul l2 c) q2 &&
    qLt l1AtBmin l1s && qLt l1s q1 &&
    qLt q0 lf1 && qLt lf1 l1AtBmin && qLt q0 D1 &&
    qLt q0 lf2 && qLt lf2 l1AtBmin && qLt q0 D2 &&
    qLt (qAdd (qMul (qMul w2_1 cMinusOne) l2) (qMul th1 (qSub cret q2))) (qMul w1_1 lf1) &&
    qLt (qAdd (qMul (qMul w2_2 cMinusOne) l2) (qMul th2 (qSub cret q2))) (qMul w1_2 lf2) &&
    qLt q0 (qAdd (qMul w1_1 lf1) d1) &&
    qLt q0 (qAdd (qMul w1_2 lf2) d2) &&
    qLt q0 c0_1 && qLt q0 c0_2
  let evalPsi (u : QRat) (closed : Bool) : QRat :=
    let term (pr c0r ceffr Dr : QRat) : QRat :=
      let base := qMul c0r (qAdd xi u)
      let act := if closed then qLe u Dr else qLt u Dr
      let val := if act then qSub (qAdd base hi) (qMul (qAdd c0r ceffr) u) else base
      qMul pr val
    qAdd (term p1 c0_1 ceff1 D1) (term p2 c0_2 ceff2 D2)
  let psiOk :=
    qLt Hbar hi &&
    qLt Hbar (evalPsi D1 true) && qLt Hbar (evalPsi D1 false) &&
    qLt Hbar (evalPsi D2 true) && qLt Hbar (evalPsi D2 false)
  let Cgap (B : QRat) : QRat := qAdd nuCap (qMul slopeCap (qSub B Bmin))
  let alpBar (B : QRat) : QRat :=
    qAdd (qMul p1 (qAdd (qMul w1_1 (qMax lf1 (qDiv twoS B))) d1))
         (qMul p2 (qAdd (qMul w1_2 (qMax lf2 (qDiv twoS B))) d2))
  let tauBar (B : QRat) : QRat :=
    qAdd (qMul (qMul p1 w1_1) (qPos (qSub (qMul lf1 B) twoS)))
         (qMul (qMul p2 w1_2) (qPos (qSub (qMul lf2 B) twoS)))
  let denomRt := qSub q2 (qMul q3 slopeCap)
  let B_r0 := qDiv (qMul q3 A) q2
  let B_rt := qDiv (qSub (qAdd (qMul q3 A) (qMul q3 nuCap)) (qMul (qMul q3 slopeCap) Bmin)) denomRt
  let sameSide (lf L R : QRat) : Bool :=
    (qLe (qMul lf L) twoS && qLe (qMul lf R) twoS) ||
    (qLe twoS (qMul lf L) && qLe twoS (qMul lf R))
  let checkTile (L R : QRat) : Bool :=
    let aLo := alpBar R
    let evalPt (Bp gp : QRat) : Bool :=
      let cov := qPos (qSub (qAdd (qMul q3 A) (qMul q3 gp)) (qMul q2 Bp))
      let val := qAdd (qSub (qSub (qSub Bp s) (qMul oneMTh gp)) (tauBar Bp)) (qMul aLo cov)
      qLt Hbar val
    let gL := qDiv (qSub (qMul q2 L) (qMul q3 A)) q3
    let gR := qDiv (qSub (qMul q2 R) (qMul q3 A)) q3
    let rL := if qLe q0 gL && qLe gL (Cgap L) then evalPt L gL else true
    let rR := if qLe q0 gR && qLe gR (Cgap R) then evalPt R gR else true
    let r0 := if qLe L B_r0 && qLe B_r0 R then evalPt B_r0 q0 else true
    let rt := if qLe L B_rt && qLe B_rt R then evalPt B_rt (Cgap B_rt) else true
    qLt L R && sameSide lf1 L R && sameSide lf2 L R &&
    qLt q0 aLo &&
    evalPt L q0 && evalPt L (Cgap L) &&
    evalPt R q0 && evalPt R (Cgap R) &&
    rL && rR && r0 && rt
  let rec checkGrid : List QRat -> Bool
    | [] => false
    | [x] => qEq x q4
    | L :: R :: rest => checkTile L R && checkGrid (R :: rest)
  let gridStartsOk := match grid with | x :: _ => qEq x Bmin | [] => false
  let tailSlope :=
    qSub (qSub q1 (qMul oneMTh slopeCap))
         (qAdd (qMul (qMul p1 w1_1) lf1) (qMul (qMul p2 w1_2) lf2))
  let Gtail := qSub (qSub (qSub q4 s) (qMul oneMTh (Cgap q4))) (tauBar q4)
  openOk && psiOk &&
    (decide (denomRt.num ≠ 0)) &&
    gridStartsOk && checkGrid grid &&
    qLt q0 tailSlope && qLt Hbar Gtail

/-- Full kernel-decidable exact rational certificate (zero axioms!) for the main
    unconditional physical list-price bound at `A_0 = 1.7338` (`< 1/3.7338`):
    checks every open sampling and replica-permutation constraint (including the
    strict jump past the single-row Gibbs-proxy ceiling), every exact skipping
    breakpoint of `Psi_bar`, every clipped-trapezoid vertex across all 7 tiles
    covering `[B_min, 4]`, and the positive-slope tail on `[4, infinity)`. -/
theorem exact_A17338_full_margins :
    checkTwoCutoffCert
      (qRat 17338 10000) (qRat 133101 1000000) (qRat 1133103 1000000)
      (qRat 1866899 1000000) (qRat 5371 10000) (qRat 71308 100000)
      (qRat 44266 100000) (qRat 242670 100000) (qRat 30 100)
      (qRat 4644 10000) (qRat 13311 100000)
      (qRat 5458 10000) (qRat 37688 100000) (qRat 520 10000)
      (qRat 44260 100000) (qRat 200246 100000)
      (qRat 2385 10000) (qInt 0) (qRat 194 1000) (qRat 2471 1000)
      [qRat 24267 10000, qRat 9707 4000, qRat 5371 2213, qRat 12149 5000,
       qRat 48851 20000, qRat 250367 100000, qRat 17937 6250, qInt 4]
    = true := by
  decide

/-- Full kernel-decidable exact rational certificate (zero axioms!) for the
    companion high-margin literal-contact showcase at `A_0 = 1.7339` (`< 1/3.7339`),
    across all open bounds, `Psi_bar` breakpoints, 5 tiles covering `[B_min, 4]`,
    and the tail on `[4, infinity)`. -/
theorem exact_A17339_full_margins :
    checkTwoCutoffCert
      (qRat 17339 10000) (qRat 13306 100000) (qRat 113308 100000)
      (qRat 186695 100000) (qRat 5371 10000) (qRat 7131 10000)
      (qRat 4427 10000) (qRat 24268 10000) (qRat 30 100)
      (qRat 465 1000) (qRat 1331 10000)
      (qRat 546 1000) (qRat 3768 10000) (qRat 520 10000)
      (qRat 4425 10000) (qRat 20028 10000)
      (qRat 238 1000) (qInt 0) (qRat 194 1000) (qRat 2473 1000)
      [qRat 6067 2500, qRat 10742 4425, qRat 30437 12500,
       qRat 4939 2000, qRat 8286 3125, qInt 4]
    = true := by
  decide

def checkThm3Universal : Bool :=
  let q0 := qInt 0
  let q1 := qInt 1
  let q2 := qInt 2
  let q3 := qInt 3
  let A := qRat 12 7
  let nu := qRat 1 7
  let s := qRat 4 7
  let t0 := qRat 36 35
  let c := qRat 69 35
  let mu := qDiv (qSub q2 c) (qSub q3 c)
  let B0 := qDiv (qSub (qMul c A) t0) (qSub c q1)
  let xi := qAdd A s
  let hi := qAdd A (qDiv s q2)
  let l2 := qRat 833 1000
  let l1s := qRat 473 1000
  let epsJ := qRat 2 5
  let p1 := qRat 7 10
  let p2 := qRat 3 10
  let w2_1 := qRat 351 1000
  let w1_1 := qSub q1 w2_1
  let lf1 := qRat 439 1000
  let D1 := qRat 2047 1000
  let w2_2 := qRat 14 100
  let w1_2 := qSub q1 w2_2
  let lf2 := qRat 133 1000
  let D2 := qRat 2831 1000
  let tPert := qAdd t0 (qRat 1 10000)
  let B0Pert := qDiv (qSub (qMul c A) tPert) (qSub c q1)
  let twoS := qMul q2 s
  let c0_1 := qSub (qSub q1 (qMul w1_1 l1s)) (qMul w2_1 l2)
  let c0_2 := qSub (qSub q1 (qMul w1_2 l1s)) (qMul w2_2 l2)
  let ceff1 := qMul (qMul w2_1 c) l2
  let ceff2 := qMul (qMul w2_2 c) l2
  let evalPsi (u : QRat) (closed : Bool) : QRat :=
    let term (pr c0r ceffr Dr : QRat) : QRat :=
      let base := qMul c0r (qAdd xi u)
      let act := if closed then qLe u Dr else qLt u Dr
      let val := if act then qSub (qAdd base hi) (qMul (qAdd c0r ceffr) u) else base
      qMul pr val
    qAdd (term p1 c0_1 ceff1 D1) (term p2 c0_2 ceff2 D2)
  let alpAt (B : QRat) : QRat :=
    qAdd (qMul p1 (qSub (qAdd (qMul w1_1 (qMax lf1 (qDiv twoS B))) (qMul w2_1 l2)) (qMul q2 mu)))
         (qMul p2 (qSub (qAdd (qMul w1_2 (qMax lf2 (qDiv twoS B))) (qMul w2_2 l2)) (qMul q2 mu)))
  let alpMin :=
    qAdd (qMul p1 (qSub (qAdd (qMul w1_1 lf1) (qMul w2_1 l2)) (qMul q2 mu)))
         (qMul p2 (qSub (qAdd (qMul w1_2 lf2) (qMul w2_2 l2)) (qMul q2 mu)))
  let Lbar := qAdd (qMul (qMul p1 w1_1) lf1) (qMul (qMul p2 w1_2) lf2)
  let tSh := qAdd t0 (qRat 1 20000)
  let vMax := qAdd q1 (qMul (qRat 1 5) nu)
  qEq t0 vMax &&
  qEq c (qSub q3 t0) &&
  qEq mu (qRat 1 36) &&
  qEq B0 (qRat 288 119) &&
  qEq xi (qRat 16 7) &&
  qEq hi q2 &&
  qLt q2 B0Pert &&
  qLt q0 l2 && qLt l2 (qDiv (qMul q2 (qSub s nu)) tPert) &&
  qLt (qDiv twoS B0Pert) l1s && qLt l1s q1 &&
  qLt q0 lf1 && qLt lf1 l1s && qLt q0 lf2 && qLt lf2 l1s &&
  qLt (qMul lf1 (qRat 18 7)) twoS && qLt (qMul lf2 (qRat 18 7)) twoS &&
  qLt (qMul (qMul w2_1 (qSub c q1)) l2) (qMul w1_1 lf1) &&
  qLt (qMul (qMul w2_2 (qSub c q1)) l2) (qMul w1_2 lf2) &&
  qLt q0 (qSub (qAdd (qMul w1_1 lf1) (qMul w2_1 l2)) (qMul q2 mu)) &&
  qLt q0 (qSub (qAdd (qMul w1_2 lf2) (qMul w2_2 l2)) (qMul q2 mu)) &&
  qLt q0 c0_1 && qLt q0 c0_2 &&
  qLt (qDiv (qSub c q1) c) (qRat 493 1000) &&
  qLt nu (qRat 143 1000) &&
  qLt (qMul q2 (qRat 143 1000)) (qSub B0Pert tPert) &&
  qLt (qRat 143 1000) (qDiv (qSub B0Pert tPert) c) &&
  qLt (qAdd s nu) q1 && qLt (qAdd (qDiv xi q2) nu) A && qLt twoS A &&
  qLt (qMul q2 nu) epsJ && qLt epsJ (qSub B0Pert tPert) &&
  qLt (qAdd (qAdd tPert (qMul q2 epsJ)) nu) xi &&
  let psiTarget := qAdd q2 (qRat 7 10000)
  qLt psiTarget (evalPsi D1 true) && qLt psiTarget (evalPsi D1 false) &&
  qLt psiTarget (evalPsi D2 true) && qLt psiTarget (evalPsi D2 false) &&
  qLt (qRat 1 2) (alpAt (qRat 18 7)) &&
  qLt (qRat 1253 1000) (qMul q3 alpMin) &&
  qLt q0 (qSub (qRat 1 3) Lbar) &&
  qLt (qRat 1149 1000) (qMul (qRat 3 2) (qSub q1 Lbar)) &&
  qLt vMax tSh &&
  qLt (qSub q3 vMax) (qSub q3 (qDiv (qMul t0 vMax) tSh))

/-- Full kernel-decidable exact rational certificate (zero axioms!) for all
    universal boundary inequalities of the exact `12/7` physical list-price
    theorem up to `u <= 36/35` (`c = 69/35`, all `rho in [0, 1/5]`). -/
theorem exact_12_7_universal_u36_35 :
    checkThm3Universal = true := by
  decide

end ReplicaPermutation

#print axioms ReplicaPermutation.partition_entropy_cancellation
#print axioms ReplicaPermutation.third_bound_redundant
#print axioms ReplicaPermutation.replica_permutation_elimination
#print axioms ReplicaPermutation.low_word_return_combine
#print axioms ReplicaPermutation.margin_monotone_in_B0
#print axioms ReplicaPermutation.exact_A17338_full_margins
#print axioms ReplicaPermutation.exact_A17339_full_margins
#print axioms ReplicaPermutation.exact_12_7_universal_u36_35
