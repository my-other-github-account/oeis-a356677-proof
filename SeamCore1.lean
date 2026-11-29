import Mathlib
set_option linter.unusedSimpArgs false

-- Bit-parallel finite verification: mark every start with a mismatch within
-- a window of length p by a logarithmic sequence of shifts and unions.
private def spread37 (x : ℕ) : ℕ → ℕ → ℕ
  | 0, n => if n=0 then 0 else x
  | d+1, n => let z := spread37 x d (n/2); (z ||| (z >>> (n/2))) ||| (if n%2=1 then x >>> (n-1) else 0)
private theorem spread_sound {x : ℕ} (d n i : ℕ) (h : ∀ t, t<n → x.testBit (i+t) = false) :
    (spread37 x d n).testBit i = false := by
  induction d generalizing n i with
  | zero => by_cases e : n=0
            · simp [spread37,e]
            · simpa [spread37,e] using h 0 (by omega)
  | succ d ih =>
    simp only [spread37,Nat.testBit_or,Nat.testBit_shiftRight]
    rw [ih (n/2) i (by intro t ht;apply h;omega), ih (n/2) (n/2+i) (by
      intro t ht;rw [show n/2+i+t=i+(n/2+t) by omega];apply h;omega)]
    by_cases e : n%2=1
    · simp only [e,if_true,Nat.testBit_shiftRight,Bool.false_or];rw [Nat.add_comm];apply h;omega
    · simp [e]
#print axioms spread_sound
private def plane (k : ℕ) : List ℕ → ℕ
 | [] => 0
 | x::xs => 2*plane k xs + (if x.testBit k then 1 else 0)
private theorem plane_bit (k : ℕ) (w : List ℕ) (i : ℕ) :
 (plane k w).testBit i = (w[i]?.getD 0).testBit k := by
 induction w generalizing i with
 | nil => simp [plane]
 | cons x xs ih =>
   cases i with
   | zero => simp only [plane,Nat.testBit_zero,List.getElem?_cons_zero,Option.getD_some]; cases e : x.testBit k <;> simp [e]
   | succ i => simp only [plane,Nat.testBit_succ,List.getElem?_cons_succ]; rw [← ih]; congr 1; split <;> omega
private def diff37 (x p : ℕ) := x ^^^ (x >>> p)
private def mask37 (x y z p : ℕ) := diff37 x p ||| diff37 y p ||| diff37 z p
private def check37 (x y z len p : ℕ) : Bool :=
 let m := 2^(len-2*p+1)-1
 decide ((spread37 (mask37 x y z p) 12 p &&& m) = m)
private theorem finite_sound (w : List ℕ) (hc : ∀ p, 0 < p → 2*p ≤ w.length → check37 (plane 0 w) (plane 1 w) (plane 2 w) w.length p) :
 ∀ a p : ℕ, 0 < p → a+2*p ≤ w.length → (∀ i, a ≤ i → i < a+p → w[i]?=w[i+p]?) → False := by
 intro a p hp hb he
 have hm := of_decide_eq_true (hc p hp (by omega))
 have eq := congrArg (fun x : ℕ => x.testBit a) hm
 simp only [Nat.testBit_and,Nat.testBit_two_pow_sub_one,decide_eq_true (show a<w.length-2*p+1 by omega),Bool.and_true] at eq
 have h := spread_sound (x:=mask37 (plane 0 w) (plane 1 w) (plane 2 w) p) 12 p a (by
   intro t ht
   have hd (k : ℕ) : (diff37 (plane k w) p).testBit (a+t) = false := by
     simp only [diff37,Nat.testBit_xor,Nat.testBit_shiftRight,plane_bit,Nat.add_comm p (a+t),he (a+t) (by omega) (by omega),Bool.xor_self]
   simp [mask37,hd])
 simp [h] at eq
#print axioms finite_sound

set_option maxRecDepth 20000
set_option exponentiation.threshold 20000
set_option maxHeartbeats 4000000
private theorem plane_cat (k : ℕ) (u v : List ℕ) : plane k (u++v) = plane k u + 2^u.length*plane k v := by
 induction u with
 | nil => simp [plane]
 | cons a u ih => simp only [List.cons_append,plane,ih,List.length_cons,pow_succ];ring
private def t0x : List ℕ := [0, 1, 0, 2, 0, 3, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2]
private theorem t0xl : t0x.length = 26 := by decide
private theorem t0x0 : plane 0 t0x = 0x9444a2 := by decide
private theorem t0x1 : plane 1 t0x = 0x2229128 := by decide
private theorem t0x2 : plane 2 t0x = 0x0 := by decide
private def t1x : List ℕ := [0, 1, 2, 0, 2, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0]
private theorem t1xl : t1x.length = 25 := by decide
private theorem t1x0 : plane 0 t1x = 0x88a8a2 := by decide
private theorem t1x1 : plane 1 t1x = 0x522234 := by decide
private theorem t1x2 : plane 2 t1x = 0x0 := by decide
private def t2x : List ℕ := t0x ++ t1x
private theorem t2xl : t2x.length = 51 := by simp only [t2x,plane_cat,List.length_append,t0xl,t1xl,t0x0,t0x1,t0x2,t1x0,t1x1,t1x2] <;> decide
private theorem t2x0 : plane 0 t2x = 0x222a2889444a2 := by simp only [t2x,plane_cat,List.length_append,t0xl,t1xl,t0x0,t0x1,t0x2,t1x0,t1x1,t1x2] <;> decide
private theorem t2x1 : plane 1 t2x = 0x14888d2229128 := by simp only [t2x,plane_cat,List.length_append,t0xl,t1xl,t0x0,t0x1,t0x2,t1x0,t1x1,t1x2] <;> decide
private theorem t2x2 : plane 2 t2x = 0x0 := by simp only [t2x,plane_cat,List.length_append,t0xl,t1xl,t0x0,t0x1,t0x2,t1x0,t1x1,t1x2] <;> decide
private def t3x : List ℕ := [1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1]
private theorem t3xl : t3x.length = 25 := by decide
private theorem t3x0 : plane 0 t3x = 0x1516889 := by decide
private theorem t3x1 : plane 1 t3x = 0x444522 := by decide
private theorem t3x2 : plane 2 t3x = 0x0 := by decide
private def t4x : List ℕ := [0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1]
private theorem t4xl : t4x.length = 25 := by decide
private theorem t4x0 : plane 0 t4x = 0x1111288 := by decide
private theorem t4x1 : plane 1 t4x = 0x4a4452 := by decide
private theorem t4x2 : plane 2 t4x = 0x0 := by decide
private def t5x : List ℕ := t3x ++ t4x
private theorem t5xl : t5x.length = 50 := by simp only [t5x,plane_cat,List.length_append,t3xl,t4xl,t3x0,t3x1,t3x2,t4x0,t4x1,t4x2] <;> decide
private theorem t5x0 : plane 0 t5x = 0x2222511516889 := by simp only [t5x,plane_cat,List.length_append,t3xl,t4xl,t3x0,t3x1,t3x2,t4x0,t4x1,t4x2] <;> decide
private theorem t5x1 : plane 1 t5x = 0x9488a4444522 := by simp only [t5x,plane_cat,List.length_append,t3xl,t4xl,t3x0,t3x1,t3x2,t4x0,t4x1,t4x2] <;> decide
private theorem t5x2 : plane 2 t5x = 0x0 := by simp only [t5x,plane_cat,List.length_append,t3xl,t4xl,t3x0,t3x1,t3x2,t4x0,t4x1,t4x2] <;> decide
private def t6x : List ℕ := t2x ++ t5x
private theorem t6xl : t6x.length = 101 := by simp only [t6x,plane_cat,List.length_append,t2xl,t5xl,t2x0,t2x1,t2x2,t5x0,t5x1,t5x2] <;> decide
private theorem t6x0 : plane 0 t6x = 0x1111288a8b444a22a2889444a2 := by simp only [t6x,plane_cat,List.length_append,t2xl,t5xl,t2x0,t2x1,t2x2,t5x0,t5x1,t5x2] <;> decide
private theorem t6x1 : plane 1 t6x = 0x4a445222229114888d2229128 := by simp only [t6x,plane_cat,List.length_append,t2xl,t5xl,t2x0,t2x1,t2x2,t5x0,t5x1,t5x2] <;> decide
private theorem t6x2 : plane 2 t6x = 0x0 := by simp only [t6x,plane_cat,List.length_append,t2xl,t5xl,t2x0,t2x1,t2x2,t5x0,t5x1,t5x2] <;> decide
private def t7x : List ℕ := [0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 3]
private theorem t7xl : t7x.length = 26 := by decide
private theorem t7x0 : plane 0 t7x = 0x3128894 := by decide
private theorem t7x1 : plane 1 t7x = 0x2445222 := by decide
private theorem t7x2 : plane 2 t7x = 0x0 := by decide
private def t8x : List ℕ := [0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2]
private theorem t8xl : t8x.length = 25 := by decide
private theorem t8x0 : plane 0 t8x = 0x4a22a2 := by decide
private theorem t8x1 : plane 1 t8x = 0x1114888 := by decide
private theorem t8x2 : plane 2 t8x = 0x0 := by decide
private def t9x : List ℕ := t7x ++ t8x
private theorem t9xl : t9x.length = 51 := by simp only [t9x,plane_cat,List.length_append,t7xl,t8xl,t7x0,t7x1,t7x2,t8x0,t8x1,t8x2] <;> decide
private theorem t9x0 : plane 0 t9x = 0x1288a8b128894 := by simp only [t9x,plane_cat,List.length_append,t7xl,t8xl,t7x0,t7x1,t7x2,t8x0,t8x1,t8x2] <;> decide
private theorem t9x1 : plane 1 t9x = 0x4452222445222 := by simp only [t9x,plane_cat,List.length_append,t7xl,t8xl,t7x0,t7x1,t7x2,t8x0,t8x1,t8x2] <;> decide
private theorem t9x2 : plane 2 t9x = 0x0 := by simp only [t9x,plane_cat,List.length_append,t7xl,t8xl,t7x0,t7x1,t7x2,t8x0,t8x1,t8x2] <;> decide
private def t10x : List ℕ := [0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0]
private theorem t10xl : t10x.length = 25 := by decide
private theorem t10x0 : plane 0 t10x = 0x4545a2 := by decide
private theorem t10x1 : plane 1 t10x = 0x911114 := by decide
private theorem t10x2 : plane 2 t10x = 0x0 := by decide
private def t11x : List ℕ := [2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1]
private theorem t11xl : t11x.length = 25 := by decide
private theorem t11x0 : plane 0 t11x = 0x151444a := by decide
private theorem t11x1 : plane 1 t11x = 0x446911 := by decide
private theorem t11x2 : plane 2 t11x = 0x0 := by decide
private def t12x : List ℕ := t10x ++ t11x
private theorem t12xl : t12x.length = 50 := by simp only [t12x,plane_cat,List.length_append,t10xl,t11xl,t10x0,t10x1,t10x2,t11x0,t11x1,t11x2] <;> decide
private theorem t12x0 : plane 0 t12x = 0x2a288944545a2 := by simp only [t12x,plane_cat,List.length_append,t10xl,t11xl,t10x0,t10x1,t10x2,t11x0,t11x1,t11x2] <;> decide
private theorem t12x1 : plane 1 t12x = 0x88d222911114 := by simp only [t12x,plane_cat,List.length_append,t10xl,t11xl,t10x0,t10x1,t10x2,t11x0,t11x1,t11x2] <;> decide
private theorem t12x2 : plane 2 t12x = 0x0 := by simp only [t12x,plane_cat,List.length_append,t10xl,t11xl,t10x0,t10x1,t10x2,t11x0,t11x1,t11x2] <;> decide
private def t13x : List ℕ := t9x ++ t12x
private theorem t13xl : t13x.length = 101 := by simp only [t13x,plane_cat,List.length_append,t9xl,t12xl,t9x0,t9x1,t9x2,t12x0,t12x1,t12x2] <;> decide
private theorem t13x0 : plane 0 t13x = 0x151444a22a2d11288a8b128894 := by simp only [t13x,plane_cat,List.length_append,t9xl,t12xl,t9x0,t9x1,t9x2,t12x0,t12x1,t12x2] <;> decide
private theorem t13x1 : plane 1 t13x = 0x44691148888a4452222445222 := by simp only [t13x,plane_cat,List.length_append,t9xl,t12xl,t9x0,t9x1,t9x2,t12x0,t12x1,t12x2] <;> decide
private theorem t13x2 : plane 2 t13x = 0x0 := by simp only [t13x,plane_cat,List.length_append,t9xl,t12xl,t9x0,t9x1,t9x2,t12x0,t12x1,t12x2] <;> decide
private def t14x : List ℕ := t6x ++ t13x
private theorem t14xl : t14x.length = 202 := by simp only [t14x,plane_cat,List.length_append,t6xl,t13xl,t6x0,t6x1,t6x2,t13x0,t13x1,t13x2] <;> decide
private theorem t14x0 : plane 0 t14x = 0x2a288944545a22511516251129111288a8b444a22a2889444a2 := by simp only [t14x,plane_cat,List.length_append,t6xl,t13xl,t6x0,t6x1,t6x2,t13x0,t13x1,t13x2] <;> decide
private theorem t14x1 : plane 1 t14x = 0x88d22291111488a444488a4444a445222229114888d2229128 := by simp only [t14x,plane_cat,List.length_append,t6xl,t13xl,t6x0,t6x1,t6x2,t13x0,t13x1,t13x2] <;> decide
private theorem t14x2 : plane 2 t14x = 0x0 := by simp only [t14x,plane_cat,List.length_append,t6xl,t13xl,t6x0,t6x1,t6x2,t13x0,t13x1,t13x2] <;> decide
private def t15x : List ℕ := [0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 3, 0, 1, 0, 2, 0, 1]
private theorem t15xl : t15x.length = 26 := by decide
private theorem t15x0 : plane 0 t15x = 0x2291288 := by decide
private theorem t15x1 : plane 1 t15x = 0x8a4452 := by decide
private theorem t15x2 : plane 2 t15x = 0x0 := by decide
private def t16x : List ℕ := [0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0]
private theorem t16xl : t16x.length = 25 := by decide
private theorem t16x0 : plane 0 t16x = 0x288a8a := by decide
private theorem t16x1 : plane 1 t16x = 0x8a28a2 := by decide
private theorem t16x2 : plane 2 t16x = 0x0 := by decide
private def t17x : List ℕ := t15x ++ t16x
private theorem t17xl : t17x.length = 51 := by simp only [t17x,plane_cat,List.length_append,t15xl,t16xl,t15x0,t15x1,t15x2,t16x0,t16x1,t16x2] <;> decide
private theorem t17x0 : plane 0 t17x = 0xa22a2a291288 := by simp only [t17x,plane_cat,List.length_append,t15xl,t16xl,t15x0,t15x1,t15x2,t16x0,t16x1,t16x2] <;> decide
private theorem t17x1 : plane 1 t17x = 0x228a2888a4452 := by simp only [t17x,plane_cat,List.length_append,t15xl,t16xl,t15x0,t15x1,t15x2,t16x0,t16x1,t16x2] <;> decide
private theorem t17x2 : plane 2 t17x = 0x0 := by simp only [t17x,plane_cat,List.length_append,t15xl,t16xl,t15x0,t15x1,t15x2,t16x0,t16x1,t16x2] <;> decide
private def t18x : List ℕ := [1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0]
private theorem t18xl : t18x.length = 25 := by decide
private theorem t18x0 : plane 0 t18x = 0x511515 := by decide
private theorem t18x1 : plane 1 t18x = 0x8a5144 := by decide
private theorem t18x2 : plane 2 t18x = 0x0 := by decide
private def t19x : List ℕ := [1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 2, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1]
private theorem t19xl : t19x.length = 25 := by decide
private theorem t19x0 : plane 0 t19x = 0x1514511 := by decide
private theorem t19x1 : plane 1 t19x = 0x4468a4 := by decide
private theorem t19x2 : plane 2 t19x = 0x0 := by decide
private def t20x : List ℕ := t18x ++ t19x
private theorem t20xl : t20x.length = 50 := by simp only [t20x,plane_cat,List.length_append,t18xl,t19xl,t18x0,t18x1,t18x2,t19x0,t19x1,t19x2] <;> decide
private theorem t20x0 : plane 0 t20x = 0x2a28a22511515 := by simp only [t20x,plane_cat,List.length_append,t18xl,t19xl,t18x0,t18x1,t18x2,t19x0,t19x1,t19x2] <;> decide
private theorem t20x1 : plane 1 t20x = 0x88d1488a5144 := by simp only [t20x,plane_cat,List.length_append,t18xl,t19xl,t18x0,t18x1,t18x2,t19x0,t19x1,t19x2] <;> decide
private theorem t20x2 : plane 2 t20x = 0x0 := by simp only [t20x,plane_cat,List.length_append,t18xl,t19xl,t18x0,t18x1,t18x2,t19x0,t19x1,t19x2] <;> decide
private def t21x : List ℕ := t17x ++ t20x
private theorem t21xl : t21x.length = 101 := by simp only [t21x,plane_cat,List.length_append,t17xl,t20xl,t17x0,t17x1,t17x2,t20x0,t20x1,t20x2] <;> decide
private theorem t21x0 : plane 0 t21x = 0x1514511288a8a8a22a2a291288 := by simp only [t21x,plane_cat,List.length_append,t17xl,t20xl,t17x0,t17x1,t17x2,t20x0,t20x1,t20x2] <;> decide
private theorem t21x1 : plane 1 t21x = 0x4468a44528a2228a2888a4452 := by simp only [t21x,plane_cat,List.length_append,t17xl,t20xl,t17x0,t17x1,t17x2,t20x0,t20x1,t20x2] <;> decide
private theorem t21x2 : plane 2 t21x = 0x0 := by simp only [t21x,plane_cat,List.length_append,t17xl,t20xl,t17x0,t17x1,t17x2,t20x0,t20x1,t20x2] <;> decide
private def t22x : List ℕ := [0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1]
private theorem t22xl : t22x.length = 26 := by decide
private theorem t22x0 : plane 0 t22x = 0x2d11288 := by decide
private theorem t22x1 : plane 1 t22x = 0x8a4452 := by decide
private theorem t22x2 : plane 2 t22x = 0x0 := by decide
private def t23x : List ℕ := [0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1]
private theorem t23xl : t23x.length = 25 := by decide
private theorem t23x0 : plane 0 t23x = 0x11288a8 := by decide
private theorem t23x1 : plane 1 t23x = 0x445222 := by decide
private theorem t23x2 : plane 2 t23x = 0x0 := by decide
private def t24x : List ℕ := t22x ++ t23x
private theorem t24xl : t24x.length = 51 := by simp only [t24x,plane_cat,List.length_append,t22xl,t23xl,t22x0,t22x1,t22x2,t23x0,t23x1,t23x2] <;> decide
private theorem t24x0 : plane 0 t24x = 0x44a22a2d11288 := by simp only [t24x,plane_cat,List.length_append,t22xl,t23xl,t22x0,t22x1,t22x2,t23x0,t23x1,t23x2] <;> decide
private theorem t24x1 : plane 1 t24x = 0x11148888a4452 := by simp only [t24x,plane_cat,List.length_append,t22xl,t23xl,t22x0,t22x1,t22x2,t23x0,t23x1,t23x2] <;> decide
private theorem t24x2 : plane 2 t24x = 0x0 := by simp only [t24x,plane_cat,List.length_append,t22xl,t23xl,t22x0,t22x1,t22x2,t23x0,t23x1,t23x2] <;> decide
private def t25x : List ℕ := [2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0]
private theorem t25xl : t25x.length = 25 := by decide
private theorem t25x0 : plane 0 t25x = 0x889488 := by decide
private theorem t25x1 : plane 1 t25x = 0x522225 := by decide
private theorem t25x2 : plane 2 t25x = 0x0 := by decide
private def t26x : List ℕ := [1, 2, 0, 1, 0, 2, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0]
private theorem t26xl : t26x.length = 25 := by decide
private theorem t26x0 : plane 0 t26x = 0x454589 := by decide
private theorem t26x1 : plane 1 t26x = 0x911122 := by decide
private theorem t26x2 : plane 2 t26x = 0x0 := by decide
private def t27x : List ℕ := t25x ++ t26x
private theorem t27xl : t27x.length = 50 := by simp only [t27x,plane_cat,List.length_append,t25xl,t26xl,t25x0,t25x1,t25x2,t26x0,t26x1,t26x2] <;> decide
private theorem t27x0 : plane 0 t27x = 0x8a8b12889488 := by simp only [t27x,plane_cat,List.length_append,t25xl,t26xl,t25x0,t25x1,t25x2,t26x0,t26x1,t26x2] <;> decide
private theorem t27x1 : plane 1 t27x = 0x1222244522225 := by simp only [t27x,plane_cat,List.length_append,t25xl,t26xl,t25x0,t25x1,t25x2,t26x0,t26x1,t26x2] <;> decide
private theorem t27x2 : plane 2 t27x = 0x0 := by simp only [t27x,plane_cat,List.length_append,t25xl,t26xl,t25x0,t25x1,t25x2,t26x0,t26x1,t26x2] <;> decide
private def t28x : List ℕ := t24x ++ t27x
private theorem t28xl : t28x.length = 101 := by simp only [t28x,plane_cat,List.length_append,t24xl,t27xl,t24x0,t24x1,t24x2,t27x0,t27x1,t27x2] <;> decide
private theorem t28x0 : plane 0 t28x = 0x454589444a4444a22a2d11288 := by simp only [t28x,plane_cat,List.length_append,t24xl,t27xl,t24x0,t24x1,t24x2,t27x0,t27x1,t27x2] <;> decide
private theorem t28x1 : plane 1 t28x = 0x91112229111291148888a4452 := by simp only [t28x,plane_cat,List.length_append,t24xl,t27xl,t24x0,t24x1,t24x2,t27x0,t27x1,t27x2] <;> decide
private theorem t28x2 : plane 2 t28x = 0x0 := by simp only [t28x,plane_cat,List.length_append,t24xl,t27xl,t24x0,t24x1,t24x2,t27x0,t27x1,t27x2] <;> decide
private def t29x : List ℕ := t21x ++ t28x
private theorem t29xl : t29x.length = 202 := by simp only [t29x,plane_cat,List.length_append,t21xl,t28xl,t21x0,t21x1,t21x2,t28x0,t28x1,t28x2] <;> decide
private theorem t29x0 : plane 0 t29x = 0x8a8b128894888944545a22511514511288a8a8a22a2a291288 := by simp only [t29x,plane_cat,List.length_append,t21xl,t28xl,t21x0,t21x1,t21x2,t28x0,t28x1,t28x2] <;> decide
private theorem t29x1 : plane 1 t29x = 0x122224452222522291111488a44468a44528a2228a2888a4452 := by simp only [t29x,plane_cat,List.length_append,t21xl,t28xl,t21x0,t21x1,t21x2,t28x0,t28x1,t28x2] <;> decide
private theorem t29x2 : plane 2 t29x = 0x0 := by simp only [t29x,plane_cat,List.length_append,t21xl,t28xl,t21x0,t21x1,t21x2,t28x0,t28x1,t28x2] <;> decide
private def t30x : List ℕ := t14x ++ t29x
private theorem t30xl : t30x.length = 404 := by simp only [t30x,plane_cat,List.length_append,t14xl,t29xl,t14x0,t14x1,t14x2,t29x0,t29x1,t29x2] <;> decide
private theorem t30x0 : plane 0 t30x = 0x22a2c4a2252222511516889445451444a22a2a288a8a8a44a22a288944545a22511516251129111288a8b444a22a2889444a2 := by simp only [t30x,plane_cat,List.length_append,t14xl,t29xl,t14x0,t14x1,t14x2,t29x0,t29x1,t29x2] <;> decide
private theorem t30x1 : plane 1 t30x = 0x488891148889488a444452229111a29114a2888a28a2229114888d22291111488a444488a4444a445222229114888d2229128 := by simp only [t30x,plane_cat,List.length_append,t14xl,t29xl,t14x0,t14x1,t14x2,t29x0,t29x1,t29x2] <;> decide
private theorem t30x2 : plane 2 t30x = 0x0 := by simp only [t30x,plane_cat,List.length_append,t14xl,t29xl,t14x0,t14x1,t14x2,t29x0,t29x1,t29x2] <;> decide
private def t31x : List ℕ := [2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3]
private theorem t31xl : t31x.length = 26 := by decide
private theorem t31x0 : plane 0 t31x = 0x28b444a := by decide
private theorem t31x1 : plane 1 t31x = 0x2222911 := by decide
private theorem t31x2 : plane 2 t31x = 0x0 := by decide
private def t32x : List ℕ := [0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 3, 0, 1]
private theorem t32xl : t32x.length = 25 := by decide
private theorem t32x0 : plane 0 t32x = 0x1444a22 := by decide
private theorem t32x1 : plane 1 t32x = 0x691148 := by decide
private theorem t32x2 : plane 2 t32x = 0x0 := by decide
private def t33x : List ℕ := t31x ++ t32x
private theorem t33xl : t33x.length = 51 := by simp only [t33x,plane_cat,List.length_append,t31xl,t32xl,t31x0,t31x1,t31x2,t32x0,t32x1,t32x2] <;> decide
private theorem t33x0 : plane 0 t33x = 0x511288a8b444a := by simp only [t33x,plane_cat,List.length_append,t31xl,t32xl,t31x0,t31x1,t31x2,t32x0,t32x1,t32x2] <;> decide
private theorem t33x1 : plane 1 t33x = 0x1a44522222911 := by simp only [t33x,plane_cat,List.length_append,t31xl,t32xl,t31x0,t31x1,t31x2,t32x0,t32x1,t32x2] <;> decide
private theorem t33x2 : plane 2 t33x = 0x0 := by simp only [t33x,plane_cat,List.length_append,t31xl,t32xl,t31x0,t31x1,t31x2,t32x0,t32x1,t32x2] <;> decide
private def t34x : List ℕ := [2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1]
private theorem t34xl : t34x.length = 25 := by decide
private theorem t34x0 : plane 0 t34x = 0x1151514 := by decide
private theorem t34x1 : plane 1 t34x = 0x514445 := by decide
private theorem t34x2 : plane 2 t34x = 0x0 := by decide
private def t35x : List ℕ := t23x ++ t34x
private theorem t35xl : t35x.length = 50 := by simp only [t35x,plane_cat,List.length_append,t23xl,t34xl,t23x0,t23x1,t23x2,t34x0,t34x1,t34x2] <;> decide
private theorem t35x0 : plane 0 t35x = 0x22a2a291288a8 := by simp only [t35x,plane_cat,List.length_append,t23xl,t34xl,t23x0,t23x1,t23x2,t34x0,t34x1,t34x2] <;> decide
private theorem t35x1 : plane 1 t35x = 0xa2888a445222 := by simp only [t35x,plane_cat,List.length_append,t23xl,t34xl,t23x0,t23x1,t23x2,t34x0,t34x1,t34x2] <;> decide
private theorem t35x2 : plane 2 t35x = 0x0 := by simp only [t35x,plane_cat,List.length_append,t23xl,t34xl,t23x0,t23x1,t23x2,t34x0,t34x1,t34x2] <;> decide
private def t36x : List ℕ := t33x ++ t35x
private theorem t36xl : t36x.length = 101 := by simp only [t36x,plane_cat,List.length_append,t33xl,t35xl,t33x0,t33x1,t33x2,t35x0,t35x1,t35x2] <;> decide
private theorem t36x0 : plane 0 t36x = 0x1151514894454511288a8b444a := by simp only [t36x,plane_cat,List.length_append,t33xl,t35xl,t33x0,t33x1,t33x2,t35x0,t35x1,t35x2] <;> decide
private theorem t36x1 : plane 1 t36x = 0x5144452229111a44522222911 := by simp only [t36x,plane_cat,List.length_append,t33xl,t35xl,t33x0,t33x1,t33x2,t35x0,t35x1,t35x2] <;> decide
private theorem t36x2 : plane 2 t36x = 0x0 := by simp only [t36x,plane_cat,List.length_append,t33xl,t35xl,t33x0,t33x1,t33x2,t35x0,t35x1,t35x2] <;> decide
private def t37x : List ℕ := [0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1]
private theorem t37xl : t37x.length = 26 := by decide
private theorem t37x0 : plane 0 t37x = 0x22a2a28 := by decide
private theorem t37x1 : plane 1 t37x = 0xa2888a := by decide
private theorem t37x2 : plane 2 t37x = 0x0 := by decide
private def t38x : List ℕ := [2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 3, 0, 1, 0, 2, 0, 1, 0, 3]
private theorem t38xl : t38x.length = 25 := by decide
private theorem t38x0 : plane 0 t38x = 0x1451128 := by decide
private theorem t38x1 : plane 1 t38x = 0x111a445 := by decide
private theorem t38x2 : plane 2 t38x = 0x0 := by decide
private def t39x : List ℕ := t37x ++ t38x
private theorem t39xl : t39x.length = 51 := by simp only [t39x,plane_cat,List.length_append,t37xl,t38xl,t37x0,t37x1,t37x2,t38x0,t38x1,t38x2] <;> decide
private theorem t39x0 : plane 0 t39x = 0x51444a22a2a28 := by simp only [t39x,plane_cat,List.length_append,t37xl,t38xl,t37x0,t37x1,t37x2,t38x0,t38x1,t38x2] <;> decide
private theorem t39x1 : plane 1 t39x = 0x4469114a2888a := by simp only [t39x,plane_cat,List.length_append,t37xl,t38xl,t37x0,t37x1,t37x2,t38x0,t38x1,t38x2] <;> decide
private theorem t39x2 : plane 2 t39x = 0x0 := by simp only [t39x,plane_cat,List.length_append,t37xl,t38xl,t37x0,t37x1,t37x2,t38x0,t38x1,t38x2] <;> decide
private def t40x : List ℕ := [0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1]
private theorem t40xl : t40x.length = 25 := by decide
private theorem t40x0 : plane 0 t40x = 0x1444a22 := by decide
private theorem t40x1 : plane 1 t40x = 0x291148 := by decide
private theorem t40x2 : plane 2 t40x = 0x0 := by decide
private def t41x : List ℕ := [3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0]
private theorem t41xl : t41x.length = 25 := by decide
private theorem t41x0 : plane 0 t41x = 0x944545 := by decide
private theorem t41x1 : plane 1 t41x = 0x229111 := by decide
private theorem t41x2 : plane 2 t41x = 0x0 := by decide
private def t42x : List ℕ := t40x ++ t41x
private theorem t42xl : t42x.length = 50 := by simp only [t42x,plane_cat,List.length_append,t40xl,t41xl,t40x0,t40x1,t40x2,t41x0,t41x1,t41x2] <;> decide
private theorem t42x0 : plane 0 t42x = 0x1288a8b444a22 := by simp only [t42x,plane_cat,List.length_append,t40xl,t41xl,t40x0,t40x1,t40x2,t41x0,t41x1,t41x2] <;> decide
private theorem t42x1 : plane 1 t42x = 0x452222291148 := by simp only [t42x,plane_cat,List.length_append,t40xl,t41xl,t40x0,t40x1,t40x2,t41x0,t41x1,t41x2] <;> decide
private theorem t42x2 : plane 2 t42x = 0x0 := by simp only [t42x,plane_cat,List.length_append,t40xl,t41xl,t40x0,t40x1,t40x2,t41x0,t41x1,t41x2] <;> decide
private def t43x : List ℕ := t39x ++ t42x
private theorem t43xl : t43x.length = 101 := by simp only [t43x,plane_cat,List.length_append,t39xl,t42xl,t39x0,t39x1,t39x2,t42x0,t42x1,t42x2] <;> decide
private theorem t43x0 : plane 0 t43x = 0x944545a2251151444a22a2a28 := by simp only [t43x,plane_cat,List.length_append,t39xl,t42xl,t39x0,t39x1,t39x2,t42x0,t42x1,t42x2] <;> decide
private theorem t43x1 : plane 1 t43x = 0x2291111488a44469114a2888a := by simp only [t43x,plane_cat,List.length_append,t39xl,t42xl,t39x0,t39x1,t39x2,t42x0,t42x1,t42x2] <;> decide
private theorem t43x2 : plane 2 t43x = 0x0 := by simp only [t43x,plane_cat,List.length_append,t39xl,t42xl,t39x0,t39x1,t39x2,t42x0,t42x1,t42x2] <;> decide
private def t44x : List ℕ := t36x ++ t43x
private theorem t44xl : t44x.length = 202 := by simp only [t44x,plane_cat,List.length_append,t36xl,t43xl,t36x0,t36x1,t36x2,t43x0,t43x1,t43x2] <;> decide
private theorem t44x0 : plane 0 t44x = 0x1288a8b444a22a288944545451151514894454511288a8b444a := by simp only [t44x,plane_cat,List.length_append,t36xl,t43xl,t36x0,t36x1,t36x2,t43x0,t43x1,t43x2] <;> decide
private theorem t44x1 : plane 1 t44x = 0x45222229114888d22294511145144452229111a44522222911 := by simp only [t44x,plane_cat,List.length_append,t36xl,t43xl,t36x0,t36x1,t36x2,t43x0,t43x1,t43x2] <;> decide
private theorem t44x2 : plane 2 t44x = 0x0 := by simp only [t44x,plane_cat,List.length_append,t36xl,t43xl,t36x0,t36x1,t36x2,t43x0,t43x1,t43x2] <;> decide
private def t45x : List ℕ := [2, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2]
private theorem t45xl : t45x.length = 26 := by decide
private theorem t45x0 : plane 0 t45x = 0x44a444 := by decide
private theorem t45x1 : plane 1 t45x = 0x2911129 := by decide
private theorem t45x2 : plane 2 t45x = 0x0 := by decide
private def t46x : List ℕ := [1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1]
private theorem t46xl : t46x.length = 25 := by decide
private theorem t46x0 : plane 0 t46x = 0x1151625 := by decide
private theorem t46x1 : plane 1 t46x = 0x444488 := by decide
private theorem t46x2 : plane 2 t46x = 0x0 := by decide
private def t47x : List ℕ := t45x ++ t46x
private theorem t47xl : t47x.length = 51 := by simp only [t47x,plane_cat,List.length_append,t45xl,t46xl,t45x0,t45x1,t45x2,t46x0,t46x1,t46x2] <;> decide
private theorem t47x0 : plane 0 t47x = 0x454589444a444 := by simp only [t47x,plane_cat,List.length_append,t45xl,t46xl,t45x0,t45x1,t45x2,t46x0,t46x1,t46x2] <;> decide
private theorem t47x1 : plane 1 t47x = 0x1111222911129 := by simp only [t47x,plane_cat,List.length_append,t45xl,t46xl,t45x0,t45x1,t45x2,t46x0,t46x1,t46x2] <;> decide
private theorem t47x2 : plane 2 t47x = 0x0 := by simp only [t47x,plane_cat,List.length_append,t45xl,t46xl,t45x0,t45x1,t45x2,t46x0,t46x1,t46x2] <;> decide
private def t48x : List ℕ := [2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0, 2, 0]
private theorem t48xl : t48x.length = 25 := by decide
private theorem t48x0 : plane 0 t48x = 0x2d1128 := by decide
private theorem t48x1 : plane 1 t48x = 0x88a445 := by decide
private theorem t48x2 : plane 2 t48x = 0x0 := by decide
private def t49x : List ℕ := [1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2]
private theorem t49xl : t49x.length = 25 := by decide
private theorem t49x0 : plane 0 t49x = 0x225115 := by decide
private theorem t49x1 : plane 1 t49x = 0x1488a44 := by decide
private theorem t49x2 : plane 2 t49x = 0x0 := by decide
private def t50x : List ℕ := t48x ++ t49x
private theorem t50xl : t50x.length = 50 := by simp only [t50x,plane_cat,List.length_append,t48xl,t49xl,t48x0,t48x1,t48x2,t49x0,t49x1,t49x2] <;> decide
private theorem t50x0 : plane 0 t50x = 0x44a22a2d1128 := by simp only [t50x,plane_cat,List.length_append,t48xl,t49xl,t48x0,t48x1,t48x2,t49x0,t49x1,t49x2] <;> decide
private theorem t50x1 : plane 1 t50x = 0x291148888a445 := by simp only [t50x,plane_cat,List.length_append,t48xl,t49xl,t48x0,t48x1,t48x2,t49x0,t49x1,t49x2] <;> decide
private theorem t50x2 : plane 2 t50x = 0x0 := by simp only [t50x,plane_cat,List.length_append,t48xl,t49xl,t48x0,t48x1,t48x2,t49x0,t49x1,t49x2] <;> decide
private def t51x : List ℕ := t47x ++ t50x
private theorem t51xl : t51x.length = 101 := by simp only [t51x,plane_cat,List.length_append,t47xl,t50xl,t47x0,t47x1,t47x2,t50x0,t50x1,t50x2] <;> decide
private theorem t51x0 : plane 0 t51x = 0x225115168894454589444a444 := by simp only [t51x,plane_cat,List.length_append,t47xl,t50xl,t47x0,t47x1,t47x2,t50x0,t50x1,t50x2] <;> decide
private theorem t51x1 : plane 1 t51x = 0x1488a444452229111222911129 := by simp only [t51x,plane_cat,List.length_append,t47xl,t50xl,t47x0,t47x1,t47x2,t50x0,t50x1,t50x2] <;> decide
private theorem t51x2 : plane 2 t51x = 0x0 := by simp only [t51x,plane_cat,List.length_append,t47xl,t50xl,t47x0,t47x1,t47x2,t50x0,t50x1,t50x2] <;> decide
private def t52x : List ℕ := [2, 0, 1, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0]
private theorem t52xl : t52x.length = 25 := by decide
private theorem t52x0 : plane 0 t52x = 0xa8a8a4 := by decide
private theorem t52x1 : plane 1 t52x = 0x8a2229 := by decide
private theorem t52x2 : plane 2 t52x = 0x0 := by decide
private def t53x : List ℕ := t41x ++ t52x
private theorem t53xl : t53x.length = 50 := by simp only [t53x,plane_cat,List.length_append,t41xl,t52xl,t41x0,t41x1,t41x2,t52x0,t52x1,t52x2] <;> decide
private theorem t53x0 : plane 0 t53x = 0x1515148944545 := by simp only [t53x,plane_cat,List.length_append,t41xl,t52xl,t41x0,t41x1,t41x2,t52x0,t52x1,t52x2] <;> decide
private theorem t53x1 : plane 1 t53x = 0x1144452229111 := by simp only [t53x,plane_cat,List.length_append,t41xl,t52xl,t41x0,t41x1,t41x2,t52x0,t52x1,t52x2] <;> decide
private theorem t53x2 : plane 2 t53x = 0x0 := by simp only [t53x,plane_cat,List.length_append,t41xl,t52xl,t41x0,t41x1,t41x2,t52x0,t52x1,t52x2] <;> decide
private def t54x : List ℕ := [2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3]
private theorem t54xl : t54x.length = 25 := by decide
private theorem t54x0 : plane 0 t54x = 0x1515144 := by decide
private theorem t54x1 : plane 1 t54x = 0x1144451 := by decide
private theorem t54x2 : plane 2 t54x = 0x0 := by decide
private def t55x : List ℕ := [0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1]
private theorem t55xl : t55x.length = 25 := by decide
private theorem t55x0 : plane 0 t55x = 0x1515288 := by decide
private theorem t55x1 : plane 1 t55x = 0x444452 := by decide
private theorem t55x2 : plane 2 t55x = 0x0 := by decide
private def t56x : List ℕ := t54x ++ t55x
private theorem t56xl : t56x.length = 50 := by simp only [t56x,plane_cat,List.length_append,t54xl,t55xl,t54x0,t54x1,t54x2,t55x0,t55x1,t55x2] <;> decide
private theorem t56x0 : plane 0 t56x = 0x2a2a511515144 := by simp only [t56x,plane_cat,List.length_append,t54xl,t55xl,t54x0,t54x1,t54x2,t55x0,t55x1,t55x2] <;> decide
private theorem t56x1 : plane 1 t56x = 0x8888a5144451 := by simp only [t56x,plane_cat,List.length_append,t54xl,t55xl,t54x0,t54x1,t54x2,t55x0,t55x1,t55x2] <;> decide
private theorem t56x2 : plane 2 t56x = 0x0 := by simp only [t56x,plane_cat,List.length_append,t54xl,t55xl,t54x0,t54x1,t54x2,t55x0,t55x1,t55x2] <;> decide
private def t57x : List ℕ := t53x ++ t56x
private theorem t57xl : t57x.length = 100 := by simp only [t57x,plane_cat,List.length_append,t53xl,t56xl,t53x0,t53x1,t53x2,t56x0,t56x1,t56x2] <;> decide
private theorem t57x0 : plane 0 t57x = 0xa8a9445454511515148944545 := by simp only [t57x,plane_cat,List.length_append,t53xl,t56xl,t53x0,t53x1,t53x2,t56x0,t56x1,t56x2] <;> decide
private theorem t57x1 : plane 1 t57x = 0x2222294511145144452229111 := by simp only [t57x,plane_cat,List.length_append,t53xl,t56xl,t53x0,t53x1,t53x2,t56x0,t56x1,t56x2] <;> decide
private theorem t57x2 : plane 2 t57x = 0x0 := by simp only [t57x,plane_cat,List.length_append,t53xl,t56xl,t53x0,t53x1,t53x2,t56x0,t56x1,t56x2] <;> decide
private def t58x : List ℕ := t51x ++ t57x
private theorem t58xl : t58x.length = 201 := by simp only [t58x,plane_cat,List.length_append,t51xl,t57xl,t51x0,t51x1,t51x2,t57x0,t57x1,t57x2] <;> decide
private theorem t58x0 : plane 0 t58x = 0x1515288a8a8a22a2a291288a8a225115168894454589444a444 := by simp only [t58x,plane_cat,List.length_append,t51xl,t57xl,t51x0,t51x1,t51x2,t57x0,t57x1,t57x2] <;> decide
private theorem t58x1 : plane 1 t58x = 0x4444528a2228a2888a4452223488a444452229111222911129 := by simp only [t58x,plane_cat,List.length_append,t51xl,t57xl,t51x0,t51x1,t51x2,t57x0,t57x1,t57x2] <;> decide
private theorem t58x2 : plane 2 t58x = 0x0 := by simp only [t58x,plane_cat,List.length_append,t51xl,t57xl,t51x0,t51x1,t51x2,t57x0,t57x1,t57x2] <;> decide
private def t59x : List ℕ := t44x ++ t58x
private theorem t59xl : t59x.length = 403 := by simp only [t59x,plane_cat,List.length_append,t44xl,t58xl,t44x0,t44x1,t44x2,t58x0,t58x1,t58x2] <;> decide
private theorem t59x0 : plane 0 t59x = 0x5454a22a2a288a8a8a44a22a288944545a22511516251129111288a8b444a22a288944545451151514894454511288a8b444a := by simp only [t59x,plane_cat,List.length_append,t44xl,t58xl,t44x0,t44x1,t44x2,t58x0,t58x1,t58x2] <;> decide
private theorem t59x1 : plane 1 t59x = 0x111114a2888a28a2229114888d22291111488a444488a4444a445222229114888d22294511145144452229111a44522222911 := by simp only [t59x,plane_cat,List.length_append,t44xl,t58xl,t44x0,t44x1,t44x2,t58x0,t58x1,t58x2] <;> decide
private theorem t59x2 : plane 2 t59x = 0x0 := by simp only [t59x,plane_cat,List.length_append,t44xl,t58xl,t44x0,t44x1,t44x2,t58x0,t58x1,t58x2] <;> decide
private def t60x : List ℕ := t30x ++ t59x
private theorem t60xl : t60x.length = 807 := by simp only [t60x,plane_cat,List.length_append,t30xl,t59xl,t30x0,t30x1,t30x2,t59x0,t59x1,t59x2] <;> decide
private theorem t60x0 : plane 0 t60x = 0x5454a22a2a288a8a8a44a22a288944545a22511516251129111288a8b444a22a288944545451151514894454511288a8b444a22a2c4a2252222511516889445451444a22a2a288a8a8a44a22a288944545a22511516251129111288a8b444a22a2889444a2 := by simp only [t60x,plane_cat,List.length_append,t30xl,t59xl,t30x0,t30x1,t30x2,t59x0,t59x1,t59x2] <;> decide
private theorem t60x1 : plane 1 t60x = 0x111114a2888a28a2229114888d22291111488a444488a4444a445222229114888d22294511145144452229111a44522222911488891148889488a444452229111a29114a2888a28a2229114888d22291111488a444488a4444a445222229114888d2229128 := by simp only [t60x,plane_cat,List.length_append,t30xl,t59xl,t30x0,t30x1,t30x2,t59x0,t59x1,t59x2] <;> decide
private theorem t60x2 : plane 2 t60x = 0x0 := by simp only [t60x,plane_cat,List.length_append,t30xl,t59xl,t30x0,t30x1,t30x2,t59x0,t59x1,t59x2] <;> decide
private def t61x : List ℕ := [2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 3, 0, 1]
private theorem t61xl : t61x.length = 26 := by decide
private theorem t61x0 : plane 0 t61x = 0x2889444 := by decide
private theorem t61x1 : plane 1 t61x = 0xd22291 := by decide
private theorem t61x2 : plane 2 t61x = 0x0 := by decide
private def t62x : List ℕ := t61x ++ t23x
private theorem t62xl : t62x.length = 51 := by simp only [t62x,plane_cat,List.length_append,t61xl,t23xl,t61x0,t61x1,t61x2,t23x0,t23x1,t23x2] <;> decide
private theorem t62x0 : plane 0 t62x = 0x44a22a2889444 := by simp only [t62x,plane_cat,List.length_append,t61xl,t23xl,t61x0,t61x1,t61x2,t23x0,t23x1,t23x2] <;> decide
private theorem t62x1 : plane 1 t62x = 0x1114888d22291 := by simp only [t62x,plane_cat,List.length_append,t61xl,t23xl,t61x0,t61x1,t61x2,t23x0,t23x1,t23x2] <;> decide
private theorem t62x2 : plane 2 t62x = 0x0 := by simp only [t62x,plane_cat,List.length_append,t61xl,t23xl,t61x0,t61x1,t61x2,t23x0,t23x1,t23x2] <;> decide
private def t63x : List ℕ := [2, 0, 2, 1, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1]
private theorem t63xl : t63x.length = 25 := by decide
private theorem t63x0 : plane 0 t63x = 0x1115168 := by decide
private theorem t63x1 : plane 1 t63x = 0xa44445 := by decide
private theorem t63x2 : plane 2 t63x = 0x0 := by decide
private def t64x : List ℕ := [0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 1]
private theorem t64xl : t64x.length = 25 := by decide
private theorem t64x0 : plane 0 t64x = 0x1291112 := by decide
private theorem t64x1 : plane 1 t64x = 0x444a44 := by decide
private theorem t64x2 : plane 2 t64x = 0x0 := by decide
private def t65x : List ℕ := t63x ++ t64x
private theorem t65xl : t65x.length = 50 := by simp only [t65x,plane_cat,List.length_append,t63xl,t64xl,t63x0,t63x1,t63x2,t64x0,t64x1,t64x2] <;> decide
private theorem t65x0 : plane 0 t65x = 0x2522225115168 := by simp only [t65x,plane_cat,List.length_append,t63xl,t64xl,t63x0,t63x1,t63x2,t64x0,t64x1,t64x2] <;> decide
private theorem t65x1 : plane 1 t65x = 0x889488a44445 := by simp only [t65x,plane_cat,List.length_append,t63xl,t64xl,t63x0,t63x1,t63x2,t64x0,t64x1,t64x2] <;> decide
private theorem t65x2 : plane 2 t65x = 0x0 := by simp only [t65x,plane_cat,List.length_append,t63xl,t64xl,t63x0,t63x1,t63x2,t64x0,t64x1,t64x2] <;> decide
private def t66x : List ℕ := t62x ++ t65x
private theorem t66xl : t66x.length = 101 := by simp only [t66x,plane_cat,List.length_append,t62xl,t65xl,t62x0,t62x1,t62x2,t65x0,t65x1,t65x2] <;> decide
private theorem t66x0 : plane 0 t66x = 0x129111288a8b444a22a2889444 := by simp only [t66x,plane_cat,List.length_append,t62xl,t65xl,t62x0,t62x1,t62x2,t65x0,t65x1,t65x2] <;> decide
private theorem t66x1 : plane 1 t66x = 0x444a445222229114888d22291 := by simp only [t66x,plane_cat,List.length_append,t62xl,t65xl,t62x0,t62x1,t62x2,t65x0,t65x1,t65x2] <;> decide
private theorem t66x2 : plane 2 t66x = 0x0 := by simp only [t66x,plane_cat,List.length_append,t62xl,t65xl,t62x0,t62x1,t62x2,t65x0,t65x1,t65x2] <;> decide
private def t67x : List ℕ := [0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3]
private theorem t67xl : t67x.length = 26 := by decide
private theorem t67x0 : plane 0 t67x = 0x28b1288 := by decide
private theorem t67x1 : plane 1 t67x = 0x2224452 := by decide
private theorem t67x2 : plane 2 t67x = 0x0 := by decide
private def t68x : List ℕ := t67x ++ t40x
private theorem t68xl : t68x.length = 51 := by simp only [t68x,plane_cat,List.length_append,t67xl,t40xl,t67x0,t67x1,t67x2,t40x0,t40x1,t40x2] <;> decide
private theorem t68x0 : plane 0 t68x = 0x511288a8b1288 := by simp only [t68x,plane_cat,List.length_append,t67xl,t40xl,t67x0,t67x1,t67x2,t40x0,t40x1,t40x2] <;> decide
private theorem t68x1 : plane 1 t68x = 0xa44522224452 := by simp only [t68x,plane_cat,List.length_append,t67xl,t40xl,t67x0,t67x1,t67x2,t40x0,t40x1,t40x2] <;> decide
private theorem t68x2 : plane 2 t68x = 0x0 := by simp only [t68x,plane_cat,List.length_append,t67xl,t40xl,t67x0,t67x1,t67x2,t40x0,t40x1,t40x2] <;> decide
private def t69x : List ℕ := [2, 0, 1, 2, 0, 2, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1]
private theorem t69xl : t69x.length = 25 := by decide
private theorem t69x0 : plane 0 t69x = 0x1115144 := by decide
private theorem t69x1 : plane 1 t69x = 0xa44469 := by decide
private theorem t69x2 : plane 2 t69x = 0x0 := by decide
private def t70x : List ℕ := t41x ++ t69x
private theorem t70xl : t70x.length = 50 := by simp only [t70x,plane_cat,List.length_append,t41xl,t69xl,t41x0,t41x1,t41x2,t69x0,t69x1,t69x2] <;> decide
private theorem t70x0 : plane 0 t70x = 0x222a288944545 := by simp only [t70x,plane_cat,List.length_append,t41xl,t69xl,t41x0,t41x1,t41x2,t69x0,t69x1,t69x2] <;> decide
private theorem t70x1 : plane 1 t70x = 0x14888d2229111 := by simp only [t70x,plane_cat,List.length_append,t41xl,t69xl,t41x0,t41x1,t41x2,t69x0,t69x1,t69x2] <;> decide
private theorem t70x2 : plane 2 t70x = 0x0 := by simp only [t70x,plane_cat,List.length_append,t41xl,t69xl,t41x0,t41x1,t41x2,t69x0,t69x1,t69x2] <;> decide
private def t71x : List ℕ := t68x ++ t70x
private theorem t71xl : t71x.length = 101 := by simp only [t71x,plane_cat,List.length_append,t68xl,t70xl,t68x0,t68x1,t68x2,t70x0,t70x1,t70x2] <;> decide
private theorem t71x0 : plane 0 t71x = 0x11151444a22a2d11288a8b1288 := by simp only [t71x,plane_cat,List.length_append,t68xl,t70xl,t68x0,t68x1,t68x2,t70x0,t70x1,t70x2] <;> decide
private theorem t71x1 : plane 1 t71x = 0xa444691148888a44522224452 := by simp only [t71x,plane_cat,List.length_append,t68xl,t70xl,t68x0,t68x1,t68x2,t70x0,t70x1,t70x2] <;> decide
private theorem t71x2 : plane 2 t71x = 0x0 := by simp only [t71x,plane_cat,List.length_append,t68xl,t70xl,t68x0,t68x1,t68x2,t70x0,t70x1,t70x2] <;> decide
private def t72x : List ℕ := t66x ++ t71x
private theorem t72xl : t72x.length = 202 := by simp only [t72x,plane_cat,List.length_append,t66xl,t71xl,t66x0,t66x1,t66x2,t71x0,t71x1,t71x2] <;> decide
private theorem t72x0 : plane 0 t72x = 0x222a288944545a22511516251129111288a8b444a22a2889444 := by simp only [t72x,plane_cat,List.length_append,t66xl,t71xl,t66x0,t66x1,t66x2,t71x0,t71x1,t71x2] <;> decide
private theorem t72x1 : plane 1 t72x = 0x14888d22291111488a444488a4444a445222229114888d22291 := by simp only [t72x,plane_cat,List.length_append,t66xl,t71xl,t66x0,t66x1,t66x2,t71x0,t71x1,t71x2] <;> decide
private theorem t72x2 : plane 2 t72x = 0x0 := by simp only [t72x,plane_cat,List.length_append,t66xl,t71xl,t66x0,t66x1,t66x2,t71x0,t71x1,t71x2] <;> decide
private def t73x : List ℕ := [0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3]
private theorem t73xl : t73x.length = 26 := by decide
private theorem t73x0 : plane 0 t73x = 0x22a2912 := by decide
private theorem t73x1 : plane 1 t73x = 0x2888a44 := by decide
private theorem t73x2 : plane 2 t73x = 0x0 := by decide
private def t74x : List ℕ := [0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0]
private theorem t74xl : t74x.length = 25 := by decide
private theorem t74x0 : plane 0 t74x = 0x2a288a := by decide
private theorem t74x1 : plane 1 t74x = 0x888a28 := by decide
private theorem t74x2 : plane 2 t74x = 0x0 := by decide
private def t75x : List ℕ := t73x ++ t74x
private theorem t75xl : t75x.length = 51 := by simp only [t75x,plane_cat,List.length_append,t73xl,t74xl,t73x0,t73x1,t73x2,t74x0,t74x1,t74x2] <;> decide
private theorem t75x0 : plane 0 t75x = 0xa8a22a2a2912 := by simp only [t75x,plane_cat,List.length_append,t73xl,t74xl,t73x0,t73x1,t73x2,t74x0,t74x1,t74x2] <;> decide
private theorem t75x1 : plane 1 t75x = 0x22228a2888a44 := by simp only [t75x,plane_cat,List.length_append,t73xl,t74xl,t73x0,t73x1,t73x2,t74x0,t74x1,t74x2] <;> decide
private theorem t75x2 : plane 2 t75x = 0x0 := by simp only [t75x,plane_cat,List.length_append,t73xl,t74xl,t73x0,t73x1,t73x2,t74x0,t74x1,t74x2] <;> decide
private def t76x : List ℕ := [3, 0, 1, 0, 3, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2]
private theorem t76xl : t76x.length = 25 := by decide
private theorem t76x0 : plane 0 t76x = 0x225115 := by decide
private theorem t76x1 : plane 1 t76x = 0x1488a51 := by decide
private theorem t76x2 : plane 2 t76x = 0x0 := by decide
private def t77x : List ℕ := [1, 0, 1, 2, 0, 2, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1]
private theorem t77xl : t77x.length = 25 := by decide
private theorem t77x0 : plane 0 t77x = 0x1115145 := by decide
private theorem t77x1 : plane 1 t77x = 0xa44468 := by decide
private theorem t77x2 : plane 2 t77x = 0x0 := by decide
private def t78x : List ℕ := t76x ++ t77x
private theorem t78xl : t78x.length = 50 := by simp only [t78x,plane_cat,List.length_append,t76xl,t77xl,t76x0,t76x1,t76x2,t77x0,t77x1,t77x2] <;> decide
private theorem t78x0 : plane 0 t78x = 0x222a28a225115 := by simp only [t78x,plane_cat,List.length_append,t76xl,t77xl,t76x0,t76x1,t76x2,t77x0,t77x1,t77x2] <;> decide
private theorem t78x1 : plane 1 t78x = 0x14888d1488a51 := by simp only [t78x,plane_cat,List.length_append,t76xl,t77xl,t76x0,t76x1,t76x2,t77x0,t77x1,t77x2] <;> decide
private theorem t78x2 : plane 2 t78x = 0x0 := by simp only [t78x,plane_cat,List.length_append,t76xl,t77xl,t76x0,t76x1,t76x2,t77x0,t77x1,t77x2] <;> decide
private def t79x : List ℕ := t75x ++ t78x
private theorem t79xl : t79x.length = 101 := by simp only [t79x,plane_cat,List.length_append,t75xl,t78xl,t75x0,t75x1,t75x2,t78x0,t78x1,t78x2] <;> decide
private theorem t79x0 : plane 0 t79x = 0x111514511288a8a8a22a2a2912 := by simp only [t79x,plane_cat,List.length_append,t75xl,t78xl,t75x0,t75x1,t75x2,t78x0,t78x1,t78x2] <;> decide
private theorem t79x1 : plane 1 t79x = 0xa44468a44528a2228a2888a44 := by simp only [t79x,plane_cat,List.length_append,t75xl,t78xl,t75x0,t75x1,t75x2,t78x0,t78x1,t78x2] <;> decide
private theorem t79x2 : plane 2 t79x = 0x0 := by simp only [t79x,plane_cat,List.length_append,t75xl,t78xl,t75x0,t75x1,t75x2,t78x0,t78x1,t78x2] <;> decide
private def t80x : List ℕ := [0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0]
private theorem t80xl : t80x.length = 25 := by decide
private theorem t80x0 : plane 0 t80x = 0xa2d112 := by decide
private theorem t80x1 : plane 1 t80x = 0x888a44 := by decide
private theorem t80x2 : plane 2 t80x = 0x0 := by decide
private def t81x : List ℕ := [1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 2, 0]
private theorem t81xl : t81x.length = 25 := by decide
private theorem t81x0 : plane 0 t81x = 0x222511 := by decide
private theorem t81x1 : plane 1 t81x = 0x9488a4 := by decide
private theorem t81x2 : plane 2 t81x = 0x0 := by decide
private def t82x : List ℕ := t80x ++ t81x
private theorem t82xl : t82x.length = 50 := by simp only [t82x,plane_cat,List.length_append,t80xl,t81xl,t80x0,t80x1,t80x2,t81x0,t81x1,t81x2] <;> decide
private theorem t82x0 : plane 0 t82x = 0x444a22a2d112 := by simp only [t82x,plane_cat,List.length_append,t80xl,t81xl,t80x0,t80x1,t80x2,t81x0,t81x1,t81x2] <;> decide
private theorem t82x1 : plane 1 t82x = 0x1291148888a44 := by simp only [t82x,plane_cat,List.length_append,t80xl,t81xl,t80x0,t80x1,t80x2,t81x0,t81x1,t81x2] <;> decide
private theorem t82x2 : plane 2 t82x = 0x0 := by simp only [t82x,plane_cat,List.length_append,t80xl,t81xl,t80x0,t80x1,t80x2,t81x0,t81x1,t81x2] <;> decide
private def t83x : List ℕ := [1, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0]
private theorem t83xl : t83x.length = 25 := by decide
private theorem t83x0 : plane 0 t83x = 0x251129 := by decide
private theorem t83x1 : plane 1 t83x = 0x88a444 := by decide
private theorem t83x2 : plane 2 t83x = 0x0 := by decide
private def t84x : List ℕ := [1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1]
private theorem t84xl : t84x.length = 25 := by decide
private theorem t84x0 : plane 0 t84x = 0x1288a8b := by decide
private theorem t84x1 : plane 1 t84x = 0x452222 := by decide
private theorem t84x2 : plane 2 t84x = 0x0 := by decide
private def t85x : List ℕ := t83x ++ t84x
private theorem t85xl : t85x.length = 50 := by simp only [t85x,plane_cat,List.length_append,t83xl,t84xl,t83x0,t83x1,t83x2,t84x0,t84x1,t84x2] <;> decide
private theorem t85x0 : plane 0 t85x = 0x2511516251129 := by simp only [t85x,plane_cat,List.length_append,t83xl,t84xl,t83x0,t83x1,t83x2,t84x0,t84x1,t84x2] <;> decide
private theorem t85x1 : plane 1 t85x = 0x8a444488a444 := by simp only [t85x,plane_cat,List.length_append,t83xl,t84xl,t83x0,t83x1,t83x2,t84x0,t84x1,t84x2] <;> decide
private theorem t85x2 : plane 2 t85x = 0x0 := by simp only [t85x,plane_cat,List.length_append,t83xl,t84xl,t83x0,t83x1,t83x2,t84x0,t84x1,t84x2] <;> decide
private def t86x : List ℕ := t82x ++ t85x
private theorem t86xl : t86x.length = 100 := by simp only [t86x,plane_cat,List.length_append,t82xl,t85xl,t82x0,t82x1,t82x2,t85x0,t85x1,t85x2] <;> decide
private theorem t86x0 : plane 0 t86x = 0x94454589444a4444a22a2d112 := by simp only [t86x,plane_cat,List.length_append,t82xl,t85xl,t82x0,t82x1,t82x2,t85x0,t85x1,t85x2] <;> decide
private theorem t86x1 : plane 1 t86x = 0x2291112229111291148888a44 := by simp only [t86x,plane_cat,List.length_append,t82xl,t85xl,t82x0,t82x1,t82x2,t85x0,t85x1,t85x2] <;> decide
private theorem t86x2 : plane 2 t86x = 0x0 := by simp only [t86x,plane_cat,List.length_append,t82xl,t85xl,t82x0,t82x1,t82x2,t85x0,t85x1,t85x2] <;> decide
private def t87x : List ℕ := t79x ++ t86x
private theorem t87xl : t87x.length = 201 := by simp only [t87x,plane_cat,List.length_append,t79xl,t86xl,t79x0,t79x1,t79x2,t86x0,t86x1,t86x2] <;> decide
private theorem t87x0 : plane 0 t87x = 0x1288a8b128894888944545a22511514511288a8a8a22a2a2912 := by simp only [t87x,plane_cat,List.length_append,t79xl,t86xl,t79x0,t79x1,t79x2,t86x0,t86x1,t86x2] <;> decide
private theorem t87x1 : plane 1 t87x = 0x4522224452222522291111488a44468a44528a2228a2888a44 := by simp only [t87x,plane_cat,List.length_append,t79xl,t86xl,t79x0,t79x1,t79x2,t86x0,t86x1,t86x2] <;> decide
private theorem t87x2 : plane 2 t87x = 0x0 := by simp only [t87x,plane_cat,List.length_append,t79xl,t86xl,t79x0,t79x1,t79x2,t86x0,t86x1,t86x2] <;> decide
private def t88x : List ℕ := t72x ++ t87x
private theorem t88xl : t88x.length = 403 := by simp only [t88x,plane_cat,List.length_append,t72xl,t87xl,t72x0,t72x1,t72x2,t87x0,t87x1,t87x2] <;> decide
private theorem t88x0 : plane 0 t88x = 0x4a22a2c4a2252222511516889445451444a22a2a288a8a8a44a22a288944545a22511516251129111288a8b444a22a2889444 := by simp only [t88x,plane_cat,List.length_append,t72xl,t87xl,t72x0,t72x1,t72x2,t87x0,t87x1,t87x2] <;> decide
private theorem t88x1 : plane 1 t88x = 0x11488891148889488a444452229111a29114a2888a28a2229114888d22291111488a444488a4444a445222229114888d22291 := by simp only [t88x,plane_cat,List.length_append,t72xl,t87xl,t72x0,t72x1,t72x2,t87x0,t87x1,t87x2] <;> decide
private theorem t88x2 : plane 2 t88x = 0x0 := by simp only [t88x,plane_cat,List.length_append,t72xl,t87xl,t72x0,t72x1,t72x2,t87x0,t87x1,t87x2] <;> decide
private def t89x : List ℕ := [0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2]
private theorem t89xl : t89x.length = 26 := by decide
private theorem t89x0 : plane 0 t89x = 0x1151688 := by decide
private theorem t89x1 : plane 1 t89x = 0x2444452 := by decide
private theorem t89x2 : plane 2 t89x = 0x0 := by decide
private def t90x : List ℕ := [0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0]
private theorem t90xl : t90x.length = 25 := by decide
private theorem t90x0 : plane 0 t90x = 0xa28894 := by decide
private theorem t90x1 : plane 1 t90x = 0x88d222 := by decide
private theorem t90x2 : plane 2 t90x = 0x0 := by decide
private def t91x : List ℕ := t89x ++ t90x
private theorem t91xl : t91x.length = 51 := by simp only [t91x,plane_cat,List.length_append,t89xl,t90xl,t89x0,t89x1,t89x2,t90x0,t90x1,t90x2] <;> decide
private theorem t91x0 : plane 0 t91x = 0x28a2251151688 := by simp only [t91x,plane_cat,List.length_append,t89xl,t90xl,t89x0,t89x1,t89x2,t90x0,t90x1,t90x2] <;> decide
private theorem t91x1 : plane 1 t91x = 0x223488a444452 := by simp only [t91x,plane_cat,List.length_append,t89xl,t90xl,t89x0,t89x1,t89x2,t90x0,t90x1,t90x2] <;> decide
private theorem t91x2 : plane 2 t91x = 0x0 := by simp only [t91x,plane_cat,List.length_append,t89xl,t90xl,t89x0,t89x1,t89x2,t90x0,t90x1,t90x2] <;> decide
private def t92x : List ℕ := [1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 3, 0, 1, 0, 2]
private theorem t92xl : t92x.length = 25 := by decide
private theorem t92x0 : plane 0 t92x = 0x522511 := by decide
private theorem t92x1 : plane 1 t92x = 0x11488a4 := by decide
private theorem t92x2 : plane 2 t92x = 0x0 := by decide
private def t93x : List ℕ := [0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0]
private theorem t93xl : t93x.length = 25 := by decide
private theorem t93x0 : plane 0 t93x = 0xa22a2a := by decide
private theorem t93x1 : plane 1 t93x = 0x28a288 := by decide
private theorem t93x2 : plane 2 t93x = 0x0 := by decide
private def t94x : List ℕ := t92x ++ t93x
private theorem t94xl : t94x.length = 50 := by simp only [t94x,plane_cat,List.length_append,t92xl,t93xl,t92x0,t92x1,t92x2,t93x0,t93x1,t93x2] <;> decide
private theorem t94x0 : plane 0 t94x = 0x1445454522511 := by simp only [t94x,plane_cat,List.length_append,t92xl,t93xl,t92x0,t92x1,t92x2,t93x0,t93x1,t93x2] <;> decide
private theorem t94x1 : plane 1 t94x = 0x5145111488a4 := by simp only [t94x,plane_cat,List.length_append,t92xl,t93xl,t92x0,t92x1,t92x2,t93x0,t93x1,t93x2] <;> decide
private theorem t94x2 : plane 2 t94x = 0x0 := by simp only [t94x,plane_cat,List.length_append,t92xl,t93xl,t92x0,t92x1,t92x2,t93x0,t93x1,t93x2] <;> decide
private def t95x : List ℕ := t91x ++ t94x
private theorem t95xl : t95x.length = 101 := by simp only [t95x,plane_cat,List.length_append,t91xl,t94xl,t91x0,t91x1,t91x2,t94x0,t94x1,t94x2] <;> decide
private theorem t95x0 : plane 0 t95x = 0xa22a2a291288a8a2251151688 := by simp only [t95x,plane_cat,List.length_append,t91xl,t94xl,t91x0,t91x1,t91x2,t94x0,t94x1,t94x2] <;> decide
private theorem t95x1 : plane 1 t95x = 0x28a2888a4452223488a444452 := by simp only [t95x,plane_cat,List.length_append,t91xl,t94xl,t91x0,t91x1,t91x2,t94x0,t94x1,t94x2] <;> decide
private theorem t95x2 : plane 2 t95x = 0x0 := by simp only [t95x,plane_cat,List.length_append,t91xl,t94xl,t91x0,t91x1,t91x2,t94x0,t94x1,t94x2] <;> decide
private def t96x : List ℕ := [2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2]
private theorem t96xl : t96x.length = 26 := by decide
private theorem t96x0 : plane 0 t96x = 0x1445454 := by decide
private theorem t96x1 : plane 1 t96x = 0x2294511 := by decide
private theorem t96x2 : plane 2 t96x = 0x0 := by decide
private def t97x : List ℕ := [0, 1, 0, 2, 0, 1, 2, 0, 2, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2]
private theorem t97xl : t97x.length = 25 := by decide
private theorem t97x0 : plane 0 t97x = 0x8a8a22 := by decide
private theorem t97x1 : plane 1 t97x = 0x1222348 := by decide
private theorem t97x2 : plane 2 t97x = 0x0 := by decide
private def t98x : List ℕ := t96x ++ t97x
private theorem t98xl : t98x.length = 51 := by simp only [t98x,plane_cat,List.length_append,t96xl,t97xl,t96x0,t96x1,t96x2,t97x0,t97x1,t97x2] <;> decide
private theorem t98x0 : plane 0 t98x = 0x22a2889445454 := by simp only [t98x,plane_cat,List.length_append,t96xl,t97xl,t96x0,t96x1,t96x2,t97x0,t97x1,t97x2] <;> decide
private theorem t98x1 : plane 1 t98x = 0x4888d22294511 := by simp only [t98x,plane_cat,List.length_append,t96xl,t97xl,t96x0,t96x1,t96x2,t97x0,t97x1,t97x2] <;> decide
private theorem t98x2 : plane 2 t98x = 0x0 := by simp only [t98x,plane_cat,List.length_append,t96xl,t97xl,t96x0,t96x1,t96x2,t97x0,t97x1,t97x2] <;> decide
private def t99x : List ℕ := [0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0, 2, 0, 1]
private theorem t99xl : t99x.length = 25 := by decide
private theorem t99x0 : plane 0 t99x = 0x1168894 := by decide
private theorem t99x1 : plane 1 t99x = 0x445222 := by decide
private theorem t99x2 : plane 2 t99x = 0x0 := by decide
private def t100x : List ℕ := [0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1]
private theorem t100xl : t100x.length = 25 := by decide
private theorem t100x0 : plane 0 t100x = 0x111288a := by decide
private theorem t100x1 : plane 1 t100x = 0xa44522 := by decide
private theorem t100x2 : plane 2 t100x = 0x0 := by decide
private def t101x : List ℕ := t99x ++ t100x
private theorem t101xl : t101x.length = 50 := by simp only [t101x,plane_cat,List.length_append,t99xl,t100xl,t99x0,t99x1,t99x2,t100x0,t100x1,t100x2] <;> decide
private theorem t101x0 : plane 0 t101x = 0x2225115168894 := by simp only [t101x,plane_cat,List.length_append,t99xl,t100xl,t99x0,t99x1,t99x2,t100x0,t100x1,t100x2] <;> decide
private theorem t101x1 : plane 1 t101x = 0x1488a44445222 := by simp only [t101x,plane_cat,List.length_append,t99xl,t100xl,t99x0,t99x1,t99x2,t100x0,t100x1,t100x2] <;> decide
private theorem t101x2 : plane 2 t101x = 0x0 := by simp only [t101x,plane_cat,List.length_append,t99xl,t100xl,t99x0,t99x1,t99x2,t100x0,t100x1,t100x2] <;> decide
private def t102x : List ℕ := t98x ++ t101x
private theorem t102xl : t102x.length = 101 := by simp only [t102x,plane_cat,List.length_append,t98xl,t101xl,t98x0,t98x1,t98x2,t101x0,t101x1,t101x2] <;> decide
private theorem t102x0 : plane 0 t102x = 0x111288a8b444a22a2889445454 := by simp only [t102x,plane_cat,List.length_append,t98xl,t101xl,t98x0,t98x1,t98x2,t101x0,t101x1,t101x2] <;> decide
private theorem t102x1 : plane 1 t102x = 0xa445222229114888d22294511 := by simp only [t102x,plane_cat,List.length_append,t98xl,t101xl,t98x0,t98x1,t98x2,t101x0,t101x1,t101x2] <;> decide
private theorem t102x2 : plane 2 t102x = 0x0 := by simp only [t102x,plane_cat,List.length_append,t98xl,t101xl,t98x0,t98x1,t98x2,t101x0,t101x1,t101x2] <;> decide
private def t103x : List ℕ := t95x ++ t102x
private theorem t103xl : t103x.length = 202 := by simp only [t103x,plane_cat,List.length_append,t95xl,t102xl,t95x0,t95x1,t95x2,t102x0,t102x1,t102x2] <;> decide
private theorem t103x0 : plane 0 t103x = 0x2225115168894454511288a8a8a22a2a291288a8a2251151688 := by simp only [t103x,plane_cat,List.length_append,t95xl,t102xl,t95x0,t95x1,t95x2,t102x0,t102x1,t102x2] <;> decide
private theorem t103x1 : plane 1 t103x = 0x1488a444452229111a44528a2228a2888a4452223488a444452 := by simp only [t103x,plane_cat,List.length_append,t95xl,t102xl,t95x0,t95x1,t95x2,t102x0,t102x1,t102x2] <;> decide
private theorem t103x2 : plane 2 t103x = 0x0 := by simp only [t103x,plane_cat,List.length_append,t95xl,t102xl,t95x0,t95x1,t95x2,t102x0,t102x1,t102x2] <;> decide
private def t104x : List ℕ := [0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0]
private theorem t104xl : t104x.length = 26 := by decide
private theorem t104x0 : plane 0 t104x = 0x1288948 := by decide
private theorem t104x1 : plane 1 t104x = 0x452222 := by decide
private theorem t104x2 : plane 2 t104x = 0x0 := by decide
private def t105x : List ℕ := [2, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2]
private theorem t105xl : t105x.length = 25 := by decide
private theorem t105x0 : plane 0 t105x = 0xa22a2c := by decide
private theorem t105x1 : plane 1 t105x = 0x1148889 := by decide
private theorem t105x2 : plane 2 t105x = 0x0 := by decide
private def t106x : List ℕ := t104x ++ t105x
private theorem t106xl : t106x.length = 51 := by simp only [t106x,plane_cat,List.length_append,t104xl,t105xl,t104x0,t104x1,t104x2,t105x0,t105x1,t105x2] <;> decide
private theorem t106x0 : plane 0 t106x = 0x288a8b1288948 := by simp only [t106x,plane_cat,List.length_append,t104xl,t105xl,t104x0,t104x1,t104x2,t105x0,t105x1,t105x2] <;> decide
private theorem t106x1 : plane 1 t106x = 0x4522224452222 := by simp only [t106x,plane_cat,List.length_append,t104xl,t105xl,t104x0,t104x1,t104x2,t105x0,t105x1,t105x2] <;> decide
private theorem t106x2 : plane 2 t106x = 0x0 := by simp only [t106x,plane_cat,List.length_append,t104xl,t105xl,t104x0,t104x1,t104x2,t105x0,t105x1,t105x2] <;> decide
private def t107x : List ℕ := [0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2]
private theorem t107xl : t107x.length = 25 := by decide
private theorem t107x0 : plane 0 t107x = 0x545a22 := by decide
private theorem t107x1 : plane 1 t107x = 0x1111148 := by decide
private theorem t107x2 : plane 2 t107x = 0x0 := by decide
private def t108x : List ℕ := [0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 3, 0, 1, 0, 2, 0, 1]
private theorem t108xl : t108x.length = 25 := by decide
private theorem t108x0 : plane 0 t108x = 0x11444a2 := by decide
private theorem t108x1 : plane 1 t108x = 0x469114 := by decide
private theorem t108x2 : plane 2 t108x = 0x0 := by decide
private def t109x : List ℕ := t107x ++ t108x
private theorem t109xl : t109x.length = 50 := by simp only [t109x,plane_cat,List.length_append,t107xl,t108xl,t107x0,t107x1,t107x2,t108x0,t108x1,t108x2] <;> decide
private theorem t109x0 : plane 0 t109x = 0x2288944545a22 := by simp only [t109x,plane_cat,List.length_append,t107xl,t108xl,t107x0,t107x1,t107x2,t108x0,t108x1,t108x2] <;> decide
private theorem t109x1 : plane 1 t109x = 0x8d2229111148 := by simp only [t109x,plane_cat,List.length_append,t107xl,t108xl,t107x0,t107x1,t107x2,t108x0,t108x1,t108x2] <;> decide
private theorem t109x2 : plane 2 t109x = 0x0 := by simp only [t109x,plane_cat,List.length_append,t107xl,t108xl,t107x0,t107x1,t107x2,t108x0,t108x1,t108x2] <;> decide
private def t110x : List ℕ := t106x ++ t109x
private theorem t110xl : t110x.length = 101 := by simp only [t110x,plane_cat,List.length_append,t106xl,t109xl,t106x0,t106x1,t106x2,t109x0,t109x1,t109x2] <;> decide
private theorem t110x0 : plane 0 t110x = 0x11444a22a2d11288a8b1288948 := by simp only [t110x,plane_cat,List.length_append,t106xl,t109xl,t106x0,t106x1,t106x2,t109x0,t109x1,t109x2] <;> decide
private theorem t110x1 : plane 1 t110x = 0x4691148888a44522224452222 := by simp only [t110x,plane_cat,List.length_append,t106xl,t109xl,t106x0,t106x1,t106x2,t109x0,t109x1,t109x2] <;> decide
private theorem t110x2 : plane 2 t110x = 0x0 := by simp only [t110x,plane_cat,List.length_append,t106xl,t109xl,t106x0,t106x1,t106x2,t109x0,t109x1,t109x2] <;> decide
private def t111x : List ℕ := [0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 3, 0]
private theorem t111xl : t111x.length = 25 := by decide
private theorem t111x0 : plane 0 t111x = 0x91288a := by decide
private theorem t111x1 : plane 1 t111x = 0xa44522 := by decide
private theorem t111x2 : plane 2 t111x = 0x0 := by decide
private def t112x : List ℕ := [1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3]
private theorem t112xl : t112x.length = 25 := by decide
private theorem t112x0 : plane 0 t112x = 0x1115151 := by decide
private theorem t112x1 : plane 1 t112x = 0x1451444 := by decide
private theorem t112x2 : plane 2 t112x = 0x0 := by decide
private def t113x : List ℕ := t111x ++ t112x
private theorem t113xl : t113x.length = 50 := by simp only [t113x,plane_cat,List.length_append,t111xl,t112xl,t111x0,t111x1,t111x2,t112x0,t112x1,t112x2] <;> decide
private theorem t113x0 : plane 0 t113x = 0x222a2a291288a := by simp only [t113x,plane_cat,List.length_append,t111xl,t112xl,t111x0,t111x1,t111x2,t112x0,t112x1,t112x2] <;> decide
private theorem t113x1 : plane 1 t113x = 0x28a2888a44522 := by simp only [t113x,plane_cat,List.length_append,t111xl,t112xl,t111x0,t111x1,t111x2,t112x0,t112x1,t112x2] <;> decide
private theorem t113x2 : plane 2 t113x = 0x0 := by simp only [t113x,plane_cat,List.length_append,t111xl,t112xl,t111x0,t111x1,t111x2,t112x0,t112x1,t112x2] <;> decide
private def t114x : List ℕ := [0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 2, 0, 2]
private theorem t114xl : t114x.length = 25 := by decide
private theorem t114x0 : plane 0 t114x = 0x22a2a2 := by decide
private theorem t114x1 : plane 1 t114x = 0x14a2888 := by decide
private theorem t114x2 : plane 2 t114x = 0x0 := by decide
private def t115x : List ℕ := [1, 0, 1, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0]
private theorem t115xl : t115x.length = 25 := by decide
private theorem t115x0 : plane 0 t115x = 0x22a2a5 := by decide
private theorem t115x1 : plane 1 t115x = 0x8a2888 := by decide
private theorem t115x2 : plane 2 t115x = 0x0 := by decide
private def t116x : List ℕ := t114x ++ t115x
private theorem t116xl : t116x.length = 50 := by simp only [t116x,plane_cat,List.length_append,t114xl,t115xl,t114x0,t114x1,t114x2,t115x0,t115x1,t115x2] <;> decide
private theorem t116x0 : plane 0 t116x = 0x45454a22a2a2 := by simp only [t116x,plane_cat,List.length_append,t114xl,t115xl,t114x0,t114x1,t114x2,t115x0,t115x1,t115x2] <;> decide
private theorem t116x1 : plane 1 t116x = 0x11451114a2888 := by simp only [t116x,plane_cat,List.length_append,t114xl,t115xl,t114x0,t114x1,t114x2,t115x0,t115x1,t115x2] <;> decide
private theorem t116x2 : plane 2 t116x = 0x0 := by simp only [t116x,plane_cat,List.length_append,t114xl,t115xl,t114x0,t114x1,t114x2,t115x0,t115x1,t115x2] <;> decide
private def t117x : List ℕ := t113x ++ t116x
private theorem t117xl : t117x.length = 100 := by simp only [t117x,plane_cat,List.length_append,t113xl,t116xl,t113x0,t113x1,t113x2,t116x0,t116x1,t116x2] <;> decide
private theorem t117x0 : plane 0 t117x = 0x11515288a8a8a22a2a291288a := by simp only [t117x,plane_cat,List.length_append,t113xl,t116xl,t113x0,t113x1,t113x2,t116x0,t116x1,t116x2] <;> decide
private theorem t117x1 : plane 1 t117x = 0x451444528a2228a2888a44522 := by simp only [t117x,plane_cat,List.length_append,t113xl,t116xl,t113x0,t113x1,t113x2,t116x0,t116x1,t116x2] <;> decide
private theorem t117x2 : plane 2 t117x = 0x0 := by simp only [t117x,plane_cat,List.length_append,t113xl,t116xl,t113x0,t113x1,t113x2,t116x0,t116x1,t116x2] <;> decide
private def t118x : List ℕ := t110x ++ t117x
private theorem t118xl : t118x.length = 201 := by simp only [t118x,plane_cat,List.length_append,t110xl,t117xl,t110x0,t110x1,t110x2,t117x0,t117x1,t117x2] <;> decide
private theorem t118x0 : plane 0 t118x = 0x22a2a511515144545452251151444a22a2d11288a8b1288948 := by simp only [t118x,plane_cat,List.length_append,t110xl,t117xl,t110x0,t110x1,t110x2,t117x0,t117x1,t117x2] <;> decide
private theorem t118x1 : plane 1 t118x = 0x8a2888a514445145111488a444691148888a44522224452222 := by simp only [t118x,plane_cat,List.length_append,t110xl,t117xl,t110x0,t110x1,t110x2,t117x0,t117x1,t117x2] <;> decide
private theorem t118x2 : plane 2 t118x = 0x0 := by simp only [t118x,plane_cat,List.length_append,t110xl,t117xl,t110x0,t110x1,t110x2,t117x0,t117x1,t117x2] <;> decide
private def t119x : List ℕ := t103x ++ t118x
private theorem t119xl : t119x.length = 403 := by simp only [t119x,plane_cat,List.length_append,t103xl,t118xl,t103x0,t103x1,t103x2,t118x0,t118x1,t118x2] <;> decide
private theorem t119x0 : plane 0 t119x = 0x8a8a944545451151514894454511288a8b444a22a2c4a22522225115168894454511288a8a8a22a2a291288a8a2251151688 := by simp only [t119x,plane_cat,List.length_append,t103xl,t118xl,t103x0,t103x1,t103x2,t118x0,t118x1,t118x2] <;> decide
private theorem t119x1 : plane 1 t119x = 0x228a22294511145144452229111a44522222911488891148889488a444452229111a44528a2228a2888a4452223488a444452 := by simp only [t119x,plane_cat,List.length_append,t103xl,t118xl,t103x0,t103x1,t103x2,t118x0,t118x1,t118x2] <;> decide
private theorem t119x2 : plane 2 t119x = 0x0 := by simp only [t119x,plane_cat,List.length_append,t103xl,t118xl,t103x0,t103x1,t103x2,t118x0,t118x1,t118x2] <;> decide
private def t120x : List ℕ := t88x ++ t119x
private theorem t120xl : t120x.length = 806 := by simp only [t120x,plane_cat,List.length_append,t88xl,t119xl,t88x0,t88x1,t88x2,t119x0,t119x1,t119x2] <;> decide
private theorem t120x0 : plane 0 t120x = 0x45454a22a2a288a8a8a44a22a288944545a22511516251129111288a8b444a22a288944545451151514894454511288a8b444a22a2c4a2252222511516889445451444a22a2a288a8a8a44a22a288944545a22511516251129111288a8b444a22a2889444 := by simp only [t120x,plane_cat,List.length_append,t88xl,t119xl,t88x0,t88x1,t88x2,t119x0,t119x1,t119x2] <;> decide
private theorem t120x1 : plane 1 t120x = 0x11451114a2888a28a2229114888d22291111488a444488a4444a445222229114888d22294511145144452229111a44522222911488891148889488a444452229111a29114a2888a28a2229114888d22291111488a444488a4444a445222229114888d22291 := by simp only [t120x,plane_cat,List.length_append,t88xl,t119xl,t88x0,t88x1,t88x2,t119x0,t119x1,t119x2] <;> decide
private theorem t120x2 : plane 2 t120x = 0x0 := by simp only [t120x,plane_cat,List.length_append,t88xl,t119xl,t88x0,t88x1,t88x2,t119x0,t119x1,t119x2] <;> decide
private def t121x : List ℕ := t60x ++ t120x
private theorem t121xl : t121x.length = 1613 := by simp only [t121x,plane_cat,List.length_append,t60xl,t120xl,t60x0,t60x1,t60x2,t120x0,t120x1,t120x2] <;> decide
private theorem t121x0 : plane 0 t121x = 0x22a2a511515144545452251151444a22a2d11288a8b128894888944545a2251151444a22a2a288a8a8a44a22a288944545a22511516251129111288a8b444a22a28a22511515144545452251151444a22a2d11288a8b128894888944545a2251151444a225454a22a2a288a8a8a44a22a288944545a22511516251129111288a8b444a22a288944545451151514894454511288a8b444a22a2c4a2252222511516889445451444a22a2a288a8a8a44a22a288944545a22511516251129111288a8b444a22a2889444a2 := by simp only [t121x,plane_cat,List.length_append,t60xl,t120xl,t60x0,t60x1,t60x2,t120x0,t120x1,t120x2] <;> decide
private theorem t121x1 : plane 1 t121x = 0x8a2888a514445145111488a444691148888a44522224452222522291111488a44469114a2888a28a2229114888d22291111488a444488a4444a445222229114888d1488a514445145111488a444691148888a44522224452222522291111488a444691148911114a2888a28a2229114888d22291111488a444488a4444a445222229114888d22294511145144452229111a44522222911488891148889488a444452229111a29114a2888a28a2229114888d22291111488a444488a4444a445222229114888d2229128 := by simp only [t121x,plane_cat,List.length_append,t60xl,t120xl,t60x0,t60x1,t60x2,t120x0,t120x1,t120x2] <;> decide
private theorem t121x2 : plane 2 t121x = 0x0 := by simp only [t121x,plane_cat,List.length_append,t60xl,t120xl,t60x0,t60x1,t60x2,t120x0,t120x1,t120x2] <;> decide
private def t122x : List ℕ := [3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0]
private theorem t122xl : t122x.length = 26 := by decide
private theorem t122x0 : plane 0 t122x = 0x454545 := by decide
private theorem t122x1 : plane 1 t122x = 0x1145111 := by decide
private theorem t122x2 : plane 2 t122x = 0x0 := by decide
private def t123x : List ℕ := [3, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0]
private theorem t123xl : t123x.length = 25 := by decide
private theorem t123x0 : plane 0 t123x = 0x44a225 := by decide
private theorem t123x1 : plane 1 t123x = 0x911489 := by decide
private theorem t123x2 : plane 2 t123x = 0x0 := by decide
private def t124x : List ℕ := t122x ++ t123x
private theorem t124xl : t124x.length = 51 := by simp only [t124x,plane_cat,List.length_append,t122xl,t123xl,t122x0,t122x1,t122x2,t123x0,t123x1,t123x2] <;> decide
private theorem t124x0 : plane 0 t124x = 0x1128894454545 := by simp only [t124x,plane_cat,List.length_append,t122xl,t123xl,t122x0,t122x1,t122x2,t123x0,t123x1,t123x2] <;> decide
private theorem t124x1 : plane 1 t124x = 0x2445225145111 := by simp only [t124x,plane_cat,List.length_append,t122xl,t123xl,t122x0,t122x1,t122x2,t123x0,t123x1,t123x2] <;> decide
private theorem t124x2 : plane 2 t124x = 0x0 := by simp only [t124x,plane_cat,List.length_append,t122xl,t123xl,t122x0,t122x1,t122x2,t123x0,t123x1,t123x2] <;> decide
private def t125x : List ℕ := [2, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1]
private theorem t125xl : t125x.length = 25 := by decide
private theorem t125x0 : plane 0 t125x = 0x1288a8a := by decide
private theorem t125x1 : plane 1 t125x = 0x452223 := by decide
private theorem t125x2 : plane 2 t125x = 0x0 := by decide
private def t126x : List ℕ := [0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1]
private theorem t126xl : t126x.length = 25 := by decide
private theorem t126x0 : plane 0 t126x = 0x1151688 := by decide
private theorem t126x1 : plane 1 t126x = 0x444452 := by decide
private theorem t126x2 : plane 2 t126x = 0x0 := by decide
private def t127x : List ℕ := t125x ++ t126x
private theorem t127xl : t127x.length = 50 := by simp only [t127x,plane_cat,List.length_append,t125xl,t126xl,t125x0,t125x1,t125x2,t126x0,t126x1,t126x2] <;> decide
private theorem t127x0 : plane 0 t127x = 0x22a2d11288a8a := by simp only [t127x,plane_cat,List.length_append,t125xl,t126xl,t125x0,t125x1,t125x2,t126x0,t126x1,t126x2] <;> decide
private theorem t127x1 : plane 1 t127x = 0x8888a4452223 := by simp only [t127x,plane_cat,List.length_append,t125xl,t126xl,t125x0,t125x1,t125x2,t126x0,t126x1,t126x2] <;> decide
private theorem t127x2 : plane 2 t127x = 0x0 := by simp only [t127x,plane_cat,List.length_append,t125xl,t126xl,t125x0,t125x1,t125x2,t126x0,t126x1,t126x2] <;> decide
private def t128x : List ℕ := t124x ++ t127x
private theorem t128xl : t128x.length = 101 := by simp only [t128x,plane_cat,List.length_append,t124xl,t127xl,t124x0,t124x1,t124x2,t127x0,t127x1,t127x2] <;> decide
private theorem t128x0 : plane 0 t128x = 0x11516889445451128894454545 := by simp only [t128x,plane_cat,List.length_append,t124xl,t127xl,t124x0,t124x1,t124x2,t127x0,t127x1,t127x2] <;> decide
private theorem t128x1 : plane 1 t128x = 0x444452229111a445225145111 := by simp only [t128x,plane_cat,List.length_append,t124xl,t127xl,t124x0,t124x1,t124x2,t127x0,t127x1,t127x2] <;> decide
private theorem t128x2 : plane 2 t128x = 0x0 := by simp only [t128x,plane_cat,List.length_append,t124xl,t127xl,t124x0,t124x1,t124x2,t127x0,t127x1,t127x2] <;> decide
private def t129x : List ℕ := [2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1]
private theorem t129xl : t129x.length = 26 := by decide
private theorem t129x0 : plane 0 t129x = 0x2911128 := by decide
private theorem t129x1 : plane 1 t129x = 0x44a445 := by decide
private theorem t129x2 : plane 2 t129x = 0x0 := by decide
private def t130x : List ℕ := [2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 3, 0, 1, 0, 2]
private theorem t130xl : t130x.length = 25 := by decide
private theorem t130x0 : plane 0 t130x = 0x589444 := by decide
private theorem t130x1 : plane 1 t130x = 0x1122291 := by decide
private theorem t130x2 : plane 2 t130x = 0x0 := by decide
private def t131x : List ℕ := t129x ++ t130x
private theorem t131xl : t131x.length = 51 := by simp only [t131x,plane_cat,List.length_append,t129xl,t130xl,t129x0,t129x1,t129x2,t130x0,t130x1,t130x2] <;> decide
private theorem t131x0 : plane 0 t131x = 0x1625112911128 := by simp only [t131x,plane_cat,List.length_append,t129xl,t130xl,t129x0,t129x1,t129x2,t130x0,t130x1,t130x2] <;> decide
private theorem t131x1 : plane 1 t131x = 0x4488a4444a445 := by simp only [t131x,plane_cat,List.length_append,t129xl,t130xl,t129x0,t129x1,t129x2,t130x0,t130x1,t130x2] <;> decide
private theorem t131x2 : plane 2 t131x = 0x0 := by simp only [t131x,plane_cat,List.length_append,t129xl,t130xl,t129x0,t129x1,t129x2,t130x0,t130x1,t130x2] <;> decide
private def t132x : List ℕ := [0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0]
private theorem t132xl : t132x.length = 25 := by decide
private theorem t132x0 : plane 0 t132x = 0x44a22a := by decide
private theorem t132x1 : plane 1 t132x = 0x911488 := by decide
private theorem t132x2 : plane 2 t132x = 0x0 := by decide
private def t133x : List ℕ := [2, 1, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1]
private theorem t133xl : t133x.length = 25 := by decide
private theorem t133x0 : plane 0 t133x = 0x144545a := by decide
private theorem t133x1 : plane 1 t133x = 0x291111 := by decide
private theorem t133x2 : plane 2 t133x = 0x0 := by decide
private def t134x : List ℕ := t132x ++ t133x
private theorem t134xl : t134x.length = 50 := by simp only [t134x,plane_cat,List.length_append,t132xl,t133xl,t132x0,t132x1,t132x2,t133x0,t133x1,t133x2] <;> decide
private theorem t134x0 : plane 0 t134x = 0x288a8b444a22a := by simp only [t134x,plane_cat,List.length_append,t132xl,t133xl,t132x0,t132x1,t132x2,t133x0,t133x1,t133x2] <;> decide
private theorem t134x1 : plane 1 t134x = 0x522222911488 := by simp only [t134x,plane_cat,List.length_append,t132xl,t133xl,t132x0,t132x1,t132x2,t133x0,t133x1,t133x2] <;> decide
private theorem t134x2 : plane 2 t134x = 0x0 := by simp only [t134x,plane_cat,List.length_append,t132xl,t133xl,t132x0,t132x1,t132x2,t133x0,t133x1,t133x2] <;> decide
private def t135x : List ℕ := t131x ++ t134x
private theorem t135xl : t135x.length = 101 := by simp only [t135x,plane_cat,List.length_append,t131xl,t134xl,t131x0,t131x1,t131x2,t134x0,t134x1,t134x2] <;> decide
private theorem t135x0 : plane 0 t135x = 0x144545a2251151625112911128 := by simp only [t135x,plane_cat,List.length_append,t131xl,t134xl,t131x0,t131x1,t131x2,t134x0,t134x1,t134x2] <;> decide
private theorem t135x1 : plane 1 t135x = 0x291111488a444488a4444a445 := by simp only [t135x,plane_cat,List.length_append,t131xl,t134xl,t131x0,t131x1,t131x2,t134x0,t134x1,t134x2] <;> decide
private theorem t135x2 : plane 2 t135x = 0x0 := by simp only [t135x,plane_cat,List.length_append,t131xl,t134xl,t131x0,t131x1,t131x2,t134x0,t134x1,t134x2] <;> decide
private def t136x : List ℕ := t128x ++ t135x
private theorem t136xl : t136x.length = 202 := by simp only [t136x,plane_cat,List.length_append,t128xl,t135xl,t128x0,t128x1,t128x2,t135x0,t135x1,t135x2] <;> decide
private theorem t136x0 : plane 0 t136x = 0x288a8b444a22a2c4a2252222511516889445451128894454545 := by simp only [t136x,plane_cat,List.length_append,t128xl,t135xl,t128x0,t128x1,t128x2,t135x0,t135x1,t135x2] <;> decide
private theorem t136x1 : plane 1 t136x = 0x522222911488891148889488a444452229111a445225145111 := by simp only [t136x,plane_cat,List.length_append,t128xl,t135xl,t128x0,t128x1,t128x2,t135x0,t135x1,t135x2] <;> decide
private theorem t136x2 : plane 2 t136x = 0x0 := by simp only [t136x,plane_cat,List.length_append,t128xl,t135xl,t128x0,t128x1,t128x2,t135x0,t135x1,t135x2] <;> decide
private def t137x : List ℕ := [2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2]
private theorem t137xl : t137x.length = 26 := by decide
private theorem t137x0 : plane 0 t137x = 0x1151444 := by decide
private theorem t137x1 : plane 1 t137x = 0x2444691 := by decide
private theorem t137x2 : plane 2 t137x = 0x0 := by decide
private def t138x : List ℕ := [0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1]
private theorem t138xl : t138x.length = 25 := by decide
private theorem t138x0 : plane 0 t138x = 0x1514894 := by decide
private theorem t138x1 : plane 1 t138x = 0x445222 := by decide
private theorem t138x2 : plane 2 t138x = 0x0 := by decide
private def t139x : List ℕ := t137x ++ t138x
private theorem t139xl : t139x.length = 51 := by simp only [t139x,plane_cat,List.length_append,t137xl,t138xl,t137x0,t137x1,t137x2,t138x0,t138x1,t138x2] <;> decide
private theorem t139x0 : plane 0 t139x = 0x5452251151444 := by simp only [t139x,plane_cat,List.length_append,t137xl,t138xl,t137x0,t137x1,t137x2,t138x0,t138x1,t138x2] <;> decide
private theorem t139x1 : plane 1 t139x = 0x111488a444691 := by simp only [t139x,plane_cat,List.length_append,t137xl,t138xl,t137x0,t137x1,t137x2,t138x0,t138x1,t138x2] <;> decide
private theorem t139x2 : plane 2 t139x = 0x0 := by simp only [t139x,plane_cat,List.length_append,t137xl,t138xl,t137x0,t137x1,t137x2,t138x0,t138x1,t138x2] <;> decide
private def t140x : List ℕ := [0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0]
private theorem t140xl : t140x.length = 25 := by decide
private theorem t140x0 : plane 0 t140x = 0xa288a8 := by decide
private theorem t140x1 : plane 1 t140x = 0x88a28a := by decide
private theorem t140x2 : plane 2 t140x = 0x0 := by decide
private def t141x : List ℕ := [1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0]
private theorem t141xl : t141x.length = 25 := by decide
private theorem t141x0 : plane 0 t141x = 0x251151 := by decide
private theorem t141x1 : plane 1 t141x = 0x88a514 := by decide
private theorem t141x2 : plane 2 t141x = 0x0 := by decide
private def t142x : List ℕ := t140x ++ t141x
private theorem t142xl : t142x.length = 50 := by simp only [t142x,plane_cat,List.length_append,t140xl,t141xl,t140x0,t140x1,t140x2,t141x0,t141x1,t141x2] <;> decide
private theorem t142x0 : plane 0 t142x = 0x4a22a2a288a8 := by simp only [t142x,plane_cat,List.length_append,t140xl,t141xl,t140x0,t140x1,t140x2,t141x0,t141x1,t141x2] <;> decide
private theorem t142x1 : plane 1 t142x = 0x1114a2888a28a := by simp only [t142x,plane_cat,List.length_append,t140xl,t141xl,t140x0,t140x1,t140x2,t141x0,t141x1,t141x2] <;> decide
private theorem t142x2 : plane 2 t142x = 0x0 := by simp only [t142x,plane_cat,List.length_append,t140xl,t141xl,t140x0,t140x1,t140x2,t141x0,t141x1,t141x2] <;> decide
private def t143x : List ℕ := t139x ++ t142x
private theorem t143xl : t143x.length = 101 := by simp only [t143x,plane_cat,List.length_append,t139xl,t142xl,t139x0,t139x1,t139x2,t142x0,t142x1,t142x2] <;> decide
private theorem t143x0 : plane 0 t143x = 0x2511515144545452251151444 := by simp only [t143x,plane_cat,List.length_append,t139xl,t142xl,t139x0,t139x1,t139x2,t142x0,t142x1,t142x2] <;> decide
private theorem t143x1 : plane 1 t143x = 0x88a514445145111488a444691 := by simp only [t143x,plane_cat,List.length_append,t139xl,t142xl,t139x0,t139x1,t139x2,t142x0,t142x1,t142x2] <;> decide
private theorem t143x2 : plane 2 t143x = 0x0 := by simp only [t143x,plane_cat,List.length_append,t139xl,t142xl,t139x0,t139x1,t139x2,t142x0,t142x1,t142x2] <;> decide
private def t144x : List ℕ := [1, 2, 0, 2, 1, 0, 1, 2, 0, 2, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2]
private theorem t144xl : t144x.length = 26 := by decide
private theorem t144x0 : plane 0 t144x = 0x1151451 := by decide
private theorem t144x1 : plane 1 t144x = 0x244468a := by decide
private theorem t144x2 : plane 2 t144x = 0x0 := by decide
private def t145x : List ℕ := t144x ++ t99x
private theorem t145xl : t145x.length = 51 := by simp only [t145x,plane_cat,List.length_append,t144xl,t99xl,t144x0,t144x1,t144x2,t99x0,t99x1,t99x2] <;> decide
private theorem t145x0 : plane 0 t145x = 0x45a2251151451 := by simp only [t145x,plane_cat,List.length_append,t144xl,t99xl,t144x0,t144x1,t144x2,t99x0,t99x1,t99x2] <;> decide
private theorem t145x1 : plane 1 t145x = 0x111488a44468a := by simp only [t145x,plane_cat,List.length_append,t144xl,t99xl,t144x0,t144x1,t144x2,t99x0,t99x1,t99x2] <;> decide
private theorem t145x2 : plane 2 t145x = 0x0 := by simp only [t145x,plane_cat,List.length_append,t144xl,t99xl,t144x0,t144x1,t144x2,t99x0,t99x1,t99x2] <;> decide
private def t146x : List ℕ := [0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1]
private theorem t146xl : t146x.length = 25 := by decide
private theorem t146x0 : plane 0 t146x = 0x1288948 := by decide
private theorem t146x1 : plane 1 t146x = 0x452222 := by decide
private theorem t146x2 : plane 2 t146x = 0x0 := by decide
private def t147x : List ℕ := t100x ++ t146x
private theorem t147xl : t147x.length = 50 := by simp only [t147x,plane_cat,List.length_append,t100xl,t146xl,t100x0,t100x1,t100x2,t146x0,t146x1,t146x2] <;> decide
private theorem t147x0 : plane 0 t147x = 0x251129111288a := by simp only [t147x,plane_cat,List.length_append,t100xl,t146xl,t100x0,t100x1,t100x2,t146x0,t146x1,t146x2] <;> decide
private theorem t147x1 : plane 1 t147x = 0x8a4444a44522 := by simp only [t147x,plane_cat,List.length_append,t100xl,t146xl,t100x0,t100x1,t100x2,t146x0,t146x1,t146x2] <;> decide
private theorem t147x2 : plane 2 t147x = 0x0 := by simp only [t147x,plane_cat,List.length_append,t100xl,t146xl,t100x0,t100x1,t100x2,t146x0,t146x1,t146x2] <;> decide
private def t148x : List ℕ := t145x ++ t147x
private theorem t148xl : t148x.length = 101 := by simp only [t148x,plane_cat,List.length_append,t145xl,t147xl,t145x0,t145x1,t145x2,t147x0,t147x1,t147x2] <;> decide
private theorem t148x0 : plane 0 t148x = 0x128894888944545a2251151451 := by simp only [t148x,plane_cat,List.length_append,t145xl,t147xl,t145x0,t145x1,t145x2,t147x0,t147x1,t147x2] <;> decide
private theorem t148x1 : plane 1 t148x = 0x452222522291111488a44468a := by simp only [t148x,plane_cat,List.length_append,t145xl,t147xl,t145x0,t145x1,t145x2,t147x0,t147x1,t147x2] <;> decide
private theorem t148x2 : plane 2 t148x = 0x0 := by simp only [t148x,plane_cat,List.length_append,t145xl,t147xl,t145x0,t145x1,t145x2,t147x0,t147x1,t147x2] <;> decide
private def t149x : List ℕ := t143x ++ t148x
private theorem t149xl : t149x.length = 202 := by simp only [t149x,plane_cat,List.length_append,t143xl,t148xl,t143x0,t143x1,t143x2,t148x0,t148x1,t148x2] <;> decide
private theorem t149x0 : plane 0 t149x = 0x251129111288a8b444a22a28a22511515144545452251151444 := by simp only [t149x,plane_cat,List.length_append,t143xl,t148xl,t143x0,t143x1,t143x2,t148x0,t148x1,t148x2] <;> decide
private theorem t149x1 : plane 1 t149x = 0x8a4444a445222229114888d1488a514445145111488a444691 := by simp only [t149x,plane_cat,List.length_append,t143xl,t148xl,t143x0,t143x1,t143x2,t148x0,t148x1,t148x2] <;> decide
private theorem t149x2 : plane 2 t149x = 0x0 := by simp only [t149x,plane_cat,List.length_append,t143xl,t148xl,t143x0,t143x1,t143x2,t148x0,t148x1,t148x2] <;> decide
private def t150x : List ℕ := t136x ++ t149x
private theorem t150xl : t150x.length = 404 := by simp only [t150x,plane_cat,List.length_append,t136xl,t149xl,t136x0,t136x1,t136x2,t149x0,t149x1,t149x2] <;> decide
private theorem t150x0 : plane 0 t150x = 0x9444a4444a22a2d11288a8a288944545451151514894454511288a8b444a22a2c4a2252222511516889445451128894454545 := by simp only [t150x,plane_cat,List.length_append,t136xl,t149xl,t136x0,t136x1,t136x2,t149x0,t149x1,t149x2] <;> decide
private theorem t150x1 : plane 1 t150x = 0x229111291148888a44522234522294511145144452229111a44522222911488891148889488a444452229111a445225145111 := by simp only [t150x,plane_cat,List.length_append,t136xl,t149xl,t136x0,t136x1,t136x2,t149x0,t149x1,t149x2] <;> decide
private theorem t150x2 : plane 2 t150x = 0x0 := by simp only [t150x,plane_cat,List.length_append,t136xl,t149xl,t136x0,t136x1,t136x2,t149x0,t149x1,t149x2] <;> decide
private def t151x : List ℕ := [0, 2, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2]
private theorem t151xl : t151x.length = 26 := by decide
private theorem t151x0 : plane 0 t151x = 0x1445458 := by decide
private theorem t151x1 : plane 1 t151x = 0x2291112 := by decide
private theorem t151x2 : plane 2 t151x = 0x0 := by decide
private def t152x : List ℕ := t151x ++ t107x
private theorem t152xl : t152x.length = 51 := by simp only [t152x,plane_cat,List.length_append,t151xl,t107xl,t151x0,t151x1,t151x2,t107x0,t107x1,t107x2] <;> decide
private theorem t152x0 : plane 0 t152x = 0x1516889445458 := by simp only [t152x,plane_cat,List.length_append,t151xl,t107xl,t151x0,t151x1,t151x2,t107x0,t107x1,t107x2] <;> decide
private theorem t152x1 : plane 1 t152x = 0x4444522291112 := by simp only [t152x,plane_cat,List.length_append,t151xl,t107xl,t151x0,t151x1,t151x2,t107x0,t107x1,t107x2] <;> decide
private theorem t152x2 : plane 2 t152x = 0x0 := by simp only [t152x,plane_cat,List.length_append,t151xl,t107xl,t151x0,t151x1,t151x2,t107x0,t107x1,t107x2] <;> decide
private def t153x : List ℕ := t108x ++ t111x
private theorem t153xl : t153x.length = 50 := by simp only [t153x,plane_cat,List.length_append,t108xl,t111xl,t108x0,t108x1,t108x2,t111x0,t111x1,t111x2] <;> decide
private theorem t153x0 : plane 0 t153x = 0x12251151444a2 := by simp only [t153x,plane_cat,List.length_append,t108xl,t111xl,t108x0,t108x1,t108x2,t111x0,t111x1,t111x2] <;> decide
private theorem t153x1 : plane 1 t153x = 0x1488a44469114 := by simp only [t153x,plane_cat,List.length_append,t108xl,t111xl,t108x0,t108x1,t108x2,t111x0,t111x1,t111x2] <;> decide
private theorem t153x2 : plane 2 t153x = 0x0 := by simp only [t153x,plane_cat,List.length_append,t108xl,t111xl,t108x0,t108x1,t108x2,t111x0,t111x1,t111x2] <;> decide
private def t154x : List ℕ := t152x ++ t153x
private theorem t154xl : t154x.length = 101 := by simp only [t154x,plane_cat,List.length_append,t152xl,t153xl,t152x0,t152x1,t152x2,t153x0,t153x1,t153x2] <;> decide
private theorem t154x0 : plane 0 t154x = 0x91288a8a22511516889445458 := by simp only [t154x,plane_cat,List.length_append,t152xl,t153xl,t152x0,t152x1,t152x2,t153x0,t153x1,t153x2] <;> decide
private theorem t154x1 : plane 1 t154x = 0xa4452223488a4444522291112 := by simp only [t154x,plane_cat,List.length_append,t152xl,t153xl,t152x0,t152x1,t152x2,t153x0,t153x1,t153x2] <;> decide
private theorem t154x2 : plane 2 t154x = 0x0 := by simp only [t154x,plane_cat,List.length_append,t152xl,t153xl,t152x0,t152x1,t152x2,t153x0,t153x1,t153x2] <;> decide
private def t155x : List ℕ := [1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0]
private theorem t155xl : t155x.length = 26 := by decide
private theorem t155x0 : plane 0 t155x = 0x1115151 := by decide
private theorem t155x1 : plane 1 t155x = 0x1451444 := by decide
private theorem t155x2 : plane 2 t155x = 0x0 := by decide
private def t156x : List ℕ := [1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 2, 0, 2, 1]
private theorem t156xl : t156x.length = 25 := by decide
private theorem t156x0 : plane 0 t156x = 0x1115151 := by decide
private theorem t156x1 : plane 1 t156x = 0xa51444 := by decide
private theorem t156x2 : plane 2 t156x = 0x0 := by decide
private def t157x : List ℕ := t155x ++ t156x
private theorem t157xl : t157x.length = 51 := by simp only [t157x,plane_cat,List.length_append,t155xl,t156xl,t155x0,t155x1,t155x2,t156x0,t156x1,t156x2] <;> decide
private theorem t157x0 : plane 0 t157x = 0x4454545115151 := by simp only [t157x,plane_cat,List.length_append,t155xl,t156xl,t155x0,t155x1,t155x2,t156x0,t156x1,t156x2] <;> decide
private theorem t157x1 : plane 1 t157x = 0x2945111451444 := by simp only [t157x,plane_cat,List.length_append,t155xl,t156xl,t155x0,t155x1,t155x2,t156x0,t156x1,t156x2] <;> decide
private theorem t157x2 : plane 2 t157x = 0x0 := by simp only [t157x,plane_cat,List.length_append,t155xl,t156xl,t155x0,t155x1,t155x2,t156x0,t156x1,t156x2] <;> decide
private def t158x : List ℕ := [0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2]
private theorem t158xl : t158x.length = 25 := by decide
private theorem t158x0 : plane 0 t158x = 0x545112 := by decide
private theorem t158x1 : plane 1 t158x = 0x1111a44 := by decide
private theorem t158x2 : plane 2 t158x = 0x0 := by decide
private def t159x : List ℕ := [0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0]
private theorem t159xl : t159x.length = 25 := by decide
private theorem t159x0 : plane 0 t159x = 0xb444a2 := by decide
private theorem t159x1 : plane 1 t159x = 0x229114 := by decide
private theorem t159x2 : plane 2 t159x = 0x0 := by decide
private def t160x : List ℕ := t158x ++ t159x
private theorem t160xl : t160x.length = 50 := by simp only [t160x,plane_cat,List.length_append,t158xl,t159xl,t158x0,t158x1,t158x2,t159x0,t159x1,t159x2] <;> decide
private theorem t160x0 : plane 0 t160x = 0x1688944545112 := by simp only [t160x,plane_cat,List.length_append,t158xl,t159xl,t158x0,t158x1,t158x2,t159x0,t159x1,t159x2] <;> decide
private theorem t160x1 : plane 1 t160x = 0x452229111a44 := by simp only [t160x,plane_cat,List.length_append,t158xl,t159xl,t158x0,t158x1,t158x2,t159x0,t159x1,t159x2] <;> decide
private theorem t160x2 : plane 2 t160x = 0x0 := by simp only [t160x,plane_cat,List.length_append,t158xl,t159xl,t158x0,t158x1,t158x2,t159x0,t159x1,t159x2] <;> decide
private def t161x : List ℕ := t157x ++ t160x
private theorem t161xl : t161x.length = 101 := by simp only [t161x,plane_cat,List.length_append,t157xl,t160xl,t157x0,t157x1,t157x2,t160x0,t160x1,t160x2] <;> decide
private theorem t161x0 : plane 0 t161x = 0xb444a22a28894454545115151 := by simp only [t161x,plane_cat,List.length_append,t157xl,t160xl,t157x0,t157x1,t157x2,t160x0,t160x1,t160x2] <;> decide
private theorem t161x1 : plane 1 t161x = 0x229114888d222945111451444 := by simp only [t161x,plane_cat,List.length_append,t157xl,t160xl,t157x0,t157x1,t157x2,t160x0,t160x1,t160x2] <;> decide
private theorem t161x2 : plane 2 t161x = 0x0 := by simp only [t161x,plane_cat,List.length_append,t157xl,t160xl,t157x0,t157x1,t157x2,t160x0,t160x1,t160x2] <;> decide
private def t162x : List ℕ := t154x ++ t161x
private theorem t162xl : t162x.length = 202 := by simp only [t162x,plane_cat,List.length_append,t154xl,t161xl,t154x0,t154x1,t154x2,t161x0,t161x1,t161x2] <;> decide
private theorem t162x0 : plane 0 t162x = 0x168894454511288a8a8a22a2a291288a8a22511516889445458 := by simp only [t162x,plane_cat,List.length_append,t154xl,t161xl,t154x0,t154x1,t154x2,t161x0,t161x1,t161x2] <;> decide
private theorem t162x1 : plane 1 t162x = 0x452229111a44528a2228a2888a4452223488a4444522291112 := by simp only [t162x,plane_cat,List.length_append,t154xl,t161xl,t154x0,t154x1,t154x2,t161x0,t161x1,t161x2] <;> decide
private theorem t162x2 : plane 2 t162x = 0x0 := by simp only [t162x,plane_cat,List.length_append,t154xl,t161xl,t154x0,t154x1,t154x2,t161x0,t161x1,t161x2] <;> decide
private def t163x : List ℕ := [2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0]
private theorem t163xl : t163x.length = 26 := by decide
private theorem t163x0 : plane 0 t163x = 0x894454 := by decide
private theorem t163x1 : plane 1 t163x = 0x1222911 := by decide
private theorem t163x2 : plane 2 t163x = 0x0 := by decide
private def t164x : List ℕ := [2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2]
private theorem t164xl : t164x.length = 25 := by decide
private theorem t164x0 : plane 0 t164x = 0xa22522 := by decide
private theorem t164x1 : plane 1 t164x = 0x1148889 := by decide
private theorem t164x2 : plane 2 t164x = 0x0 := by decide
private def t165x : List ℕ := t163x ++ t164x
private theorem t165xl : t165x.length = 51 := by simp only [t165x,plane_cat,List.length_append,t163xl,t164xl,t163x0,t163x1,t163x2,t164x0,t164x1,t164x2] <;> decide
private theorem t165x0 : plane 0 t165x = 0x2889488894454 := by simp only [t165x,plane_cat,List.length_append,t163xl,t164xl,t163x0,t163x1,t163x2,t164x0,t164x1,t164x2] <;> decide
private theorem t165x1 : plane 1 t165x = 0x4522225222911 := by simp only [t165x,plane_cat,List.length_append,t163xl,t164xl,t163x0,t163x1,t163x2,t164x0,t164x1,t164x2] <;> decide
private theorem t165x2 : plane 2 t165x = 0x0 := by simp only [t165x,plane_cat,List.length_append,t163xl,t164xl,t163x0,t163x1,t163x2,t164x0,t164x1,t164x2] <;> decide
private def t166x : List ℕ := [0, 1, 0, 2, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1]
private theorem t166xl : t166x.length = 25 := by decide
private theorem t166x0 : plane 0 t166x = 0x1115162 := by decide
private theorem t166x1 : plane 1 t166x = 0xa44448 := by decide
private theorem t166x2 : plane 2 t166x = 0x0 := by decide
private def t167x : List ℕ := t166x ++ t80x
private theorem t167xl : t167x.length = 50 := by simp only [t167x,plane_cat,List.length_append,t166xl,t80xl,t166x0,t166x1,t166x2,t80x0,t80x1,t80x2] <;> decide
private theorem t167x0 : plane 0 t167x = 0x145a225115162 := by simp only [t167x,plane_cat,List.length_append,t166xl,t80xl,t166x0,t166x1,t166x2,t80x0,t80x1,t80x2] <;> decide
private theorem t167x1 : plane 1 t167x = 0x1111488a44448 := by simp only [t167x,plane_cat,List.length_append,t166xl,t80xl,t166x0,t166x1,t166x2,t80x0,t80x1,t80x2] <;> decide
private theorem t167x2 : plane 2 t167x = 0x0 := by simp only [t167x,plane_cat,List.length_append,t166xl,t80xl,t166x0,t166x1,t166x2,t80x0,t80x1,t80x2] <;> decide
private def t168x : List ℕ := t165x ++ t167x
private theorem t168xl : t168x.length = 101 := by simp only [t168x,plane_cat,List.length_append,t165xl,t167xl,t165x0,t165x1,t165x2,t167x0,t167x1,t167x2] <;> decide
private theorem t168x0 : plane 0 t168x = 0xa2d11288a8b12889488894454 := by simp only [t168x,plane_cat,List.length_append,t165xl,t167xl,t165x0,t165x1,t165x2,t167x0,t167x1,t167x2] <;> decide
private theorem t168x1 : plane 1 t168x = 0x888a445222244522225222911 := by simp only [t168x,plane_cat,List.length_append,t165xl,t167xl,t165x0,t165x1,t165x2,t167x0,t167x1,t167x2] <;> decide
private theorem t168x2 : plane 2 t168x = 0x0 := by simp only [t168x,plane_cat,List.length_append,t165xl,t167xl,t165x0,t165x1,t165x2,t167x0,t167x1,t167x2] <;> decide
private def t169x : List ℕ := [1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 3, 0, 1, 0]
private theorem t169xl : t169x.length = 25 := by decide
private theorem t169x0 : plane 0 t169x = 0xa22511 := by decide
private theorem t169x1 : plane 1 t169x = 0x3488a4 := by decide
private theorem t169x2 : plane 2 t169x = 0x0 := by decide
private def t170x : List ℕ := [2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2]
private theorem t170xl : t170x.length = 25 := by decide
private theorem t170x0 : plane 0 t170x = 0x894454 := by decide
private theorem t170x1 : plane 1 t170x = 0x1222911 := by decide
private theorem t170x2 : plane 2 t170x = 0x0 := by decide
private def t171x : List ℕ := t169x ++ t170x
private theorem t171xl : t171x.length = 50 := by simp only [t171x,plane_cat,List.length_append,t169xl,t170xl,t169x0,t169x1,t169x2,t170x0,t170x1,t170x2] <;> decide
private theorem t171x0 : plane 0 t171x = 0x11288a8a22511 := by simp only [t171x,plane_cat,List.length_append,t169xl,t170xl,t169x0,t169x1,t169x2,t170x0,t170x1,t170x2] <;> decide
private theorem t171x1 : plane 1 t171x = 0x24452223488a4 := by simp only [t171x,plane_cat,List.length_append,t169xl,t170xl,t169x0,t169x1,t169x2,t170x0,t170x1,t170x2] <;> decide
private theorem t171x2 : plane 2 t171x = 0x0 := by simp only [t171x,plane_cat,List.length_append,t169xl,t170xl,t169x0,t169x1,t169x2,t170x0,t170x1,t170x2] <;> decide
private def t172x : List ℕ := [0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0]
private theorem t172xl : t172x.length = 25 := by decide
private theorem t172x0 : plane 0 t172x = 0x8a8a8a := by decide
private theorem t172x1 : plane 1 t172x = 0x28a222 := by decide
private theorem t172x2 : plane 2 t172x = 0x0 := by decide
private def t173x : List ℕ := t172x ++ t34x
private theorem t173xl : t173x.length = 50 := by simp only [t173x,plane_cat,List.length_append,t172xl,t34xl,t172x0,t172x1,t172x2,t34x0,t34x1,t34x2] <;> decide
private theorem t173x0 : plane 0 t173x = 0x22a2a288a8a8a := by simp only [t173x,plane_cat,List.length_append,t172xl,t34xl,t172x0,t172x1,t172x2,t34x0,t34x1,t34x2] <;> decide
private theorem t173x1 : plane 1 t173x = 0xa2888a28a222 := by simp only [t173x,plane_cat,List.length_append,t172xl,t34xl,t172x0,t172x1,t172x2,t34x0,t34x1,t34x2] <;> decide
private theorem t173x2 : plane 2 t173x = 0x0 := by simp only [t173x,plane_cat,List.length_append,t172xl,t34xl,t172x0,t172x1,t172x2,t34x0,t34x1,t34x2] <;> decide
private def t174x : List ℕ := t171x ++ t173x
private theorem t174xl : t174x.length = 100 := by simp only [t174x,plane_cat,List.length_append,t171xl,t173xl,t171x0,t171x1,t171x2,t173x0,t173x1,t173x2] <;> decide
private theorem t174x0 : plane 0 t174x = 0x8a8a8a22a2a291288a8a22511 := by simp only [t174x,plane_cat,List.length_append,t171xl,t173xl,t171x0,t171x1,t171x2,t173x0,t173x1,t173x2] <;> decide
private theorem t174x1 : plane 1 t174x = 0x28a2228a2888a4452223488a4 := by simp only [t174x,plane_cat,List.length_append,t171xl,t173xl,t171x0,t171x1,t171x2,t173x0,t173x1,t173x2] <;> decide
private theorem t174x2 : plane 2 t174x = 0x0 := by simp only [t174x,plane_cat,List.length_append,t171xl,t173xl,t171x0,t171x1,t171x2,t173x0,t173x1,t173x2] <;> decide
private def t175x : List ℕ := t168x ++ t174x
private theorem t175xl : t175x.length = 201 := by simp only [t175x,plane_cat,List.length_append,t168xl,t174xl,t168x0,t168x1,t168x2,t174x0,t174x1,t174x2] <;> decide
private theorem t175x0 : plane 0 t175x = 0x11515144545452251151444a22a2d11288a8b12889488894454 := by simp only [t175x,plane_cat,List.length_append,t168xl,t174xl,t168x0,t168x1,t168x2,t174x0,t174x1,t174x2] <;> decide
private theorem t175x1 : plane 1 t175x = 0x514445145111488a444691148888a445222244522225222911 := by simp only [t175x,plane_cat,List.length_append,t168xl,t174xl,t168x0,t168x1,t168x2,t174x0,t174x1,t174x2] <;> decide
private theorem t175x2 : plane 2 t175x = 0x0 := by simp only [t175x,plane_cat,List.length_append,t168xl,t174xl,t168x0,t168x1,t168x2,t174x0,t174x1,t174x2] <;> decide
private def t176x : List ℕ := t162x ++ t175x
private theorem t176xl : t176x.length = 403 := by simp only [t176x,plane_cat,List.length_append,t162xl,t175xl,t162x0,t162x1,t162x2,t175x0,t175x1,t175x2] <;> decide
private theorem t176x0 : plane 0 t176x = 0x4545451151514894454511288a8b444a22a2c4a22522225115168894454511288a8a8a22a2a291288a8a22511516889445458 := by simp only [t176x,plane_cat,List.length_append,t162xl,t175xl,t162x0,t162x1,t162x2,t175x0,t175x1,t175x2] <;> decide
private theorem t176x1 : plane 1 t176x = 0x14511145144452229111a44522222911488891148889488a444452229111a44528a2228a2888a4452223488a4444522291112 := by simp only [t176x,plane_cat,List.length_append,t162xl,t175xl,t162x0,t162x1,t162x2,t175x0,t175x1,t175x2] <;> decide
private theorem t176x2 : plane 2 t176x = 0x0 := by simp only [t176x,plane_cat,List.length_append,t162xl,t175xl,t162x0,t162x1,t162x2,t175x0,t175x1,t175x2] <;> decide
private def t177x : List ℕ := t150x ++ t176x
private theorem t177xl : t177x.length = 807 := by simp only [t177x,plane_cat,List.length_append,t150xl,t176xl,t150x0,t150x1,t150x2,t176x0,t176x1,t176x2] <;> decide
private theorem t177x0 : plane 0 t177x = 0x4545451151514894454511288a8b444a22a2c4a22522225115168894454511288a8a8a22a2a291288a8a225115168894454589444a4444a22a2d11288a8a288944545451151514894454511288a8b444a22a2c4a2252222511516889445451128894454545 := by simp only [t177x,plane_cat,List.length_append,t150xl,t176xl,t150x0,t150x1,t150x2,t176x0,t176x1,t176x2] <;> decide
private theorem t177x1 : plane 1 t177x = 0x14511145144452229111a44522222911488891148889488a444452229111a44528a2228a2888a4452223488a4444522291112229111291148888a44522234522294511145144452229111a44522222911488891148889488a444452229111a445225145111 := by simp only [t177x,plane_cat,List.length_append,t150xl,t176xl,t150x0,t150x1,t150x2,t176x0,t176x1,t176x2] <;> decide
private theorem t177x2 : plane 2 t177x = 0x0 := by simp only [t177x,plane_cat,List.length_append,t150xl,t176xl,t150x0,t150x1,t150x2,t176x0,t176x1,t176x2] <;> decide
private def t178x : List ℕ := [2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 2, 0, 1, 0, 2]
private theorem t178xl : t178x.length = 26 := by decide
private theorem t178x0 : plane 0 t178x = 0x951528 := by decide
private theorem t178x1 : plane 1 t178x = 0x2244445 := by decide
private theorem t178x2 : plane 2 t178x = 0x0 := by decide
private def t179x : List ℕ := t178x ++ t108x
private theorem t179xl : t179x.length = 51 := by simp only [t179x,plane_cat,List.length_append,t178xl,t108xl,t178x0,t178x1,t178x2,t108x0,t108x1,t108x2] <;> decide
private theorem t179x0 : plane 0 t179x = 0x4511288951528 := by simp only [t179x,plane_cat,List.length_append,t178xl,t108xl,t178x0,t178x1,t178x2,t108x0,t108x1,t108x2] <;> decide
private theorem t179x1 : plane 1 t179x = 0x11a4452244445 := by simp only [t179x,plane_cat,List.length_append,t178xl,t108xl,t178x0,t178x1,t178x2,t108x0,t108x1,t108x2] <;> decide
private theorem t179x2 : plane 2 t179x = 0x0 := by simp only [t179x,plane_cat,List.length_append,t178xl,t108xl,t178x0,t178x1,t178x2,t108x0,t108x1,t108x2] <;> decide
private def t180x : List ℕ := [0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0]
private theorem t180xl : t180x.length = 25 := by decide
private theorem t180x0 : plane 0 t180x = 0x511516 := by decide
private theorem t180x1 : plane 1 t180x = 0x8a4444 := by decide
private theorem t180x2 : plane 2 t180x = 0x0 := by decide
private def t181x : List ℕ := t100x ++ t180x
private theorem t181xl : t181x.length = 50 := by simp only [t181x,plane_cat,List.length_append,t100xl,t180xl,t100x0,t100x1,t100x2,t180x0,t180x1,t180x2] <;> decide
private theorem t181x0 : plane 0 t181x = 0xa22a2d11288a := by simp only [t181x,plane_cat,List.length_append,t100xl,t180xl,t100x0,t100x1,t100x2,t180x0,t180x1,t180x2] <;> decide
private theorem t181x1 : plane 1 t181x = 0x1148888a44522 := by simp only [t181x,plane_cat,List.length_append,t100xl,t180xl,t100x0,t100x1,t100x2,t180x0,t180x1,t180x2] <;> decide
private theorem t181x2 : plane 2 t181x = 0x0 := by simp only [t181x,plane_cat,List.length_append,t100xl,t180xl,t100x0,t100x1,t100x2,t180x0,t180x1,t180x2] <;> decide
private def t182x : List ℕ := t179x ++ t181x
private theorem t182xl : t182x.length = 101 := by simp only [t182x,plane_cat,List.length_append,t179xl,t181xl,t179x0,t179x1,t179x2,t181x0,t181x1,t181x2] <;> decide
private theorem t182x0 : plane 0 t182x = 0x5115168894454511288951528 := by simp only [t182x,plane_cat,List.length_append,t179xl,t181xl,t179x0,t179x1,t179x2,t181x0,t181x1,t181x2] <;> decide
private theorem t182x1 : plane 1 t182x = 0x8a444452229111a4452244445 := by simp only [t182x,plane_cat,List.length_append,t179xl,t181xl,t179x0,t179x1,t179x2,t181x0,t181x1,t181x2] <;> decide
private theorem t182x2 : plane 2 t182x = 0x0 := by simp only [t182x,plane_cat,List.length_append,t179xl,t181xl,t179x0,t179x1,t179x2,t181x0,t181x1,t181x2] <;> decide
private def t183x : List ℕ := [1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2]
private theorem t183xl : t183x.length = 26 := by decide
private theorem t183x0 : plane 0 t183x = 0x1129111 := by decide
private theorem t183x1 : plane 1 t183x = 0x24444a4 := by decide
private theorem t183x2 : plane 2 t183x = 0x0 := by decide
private def t184x : List ℕ := [0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2]
private theorem t184xl : t184x.length = 25 := by decide
private theorem t184x0 : plane 0 t184x = 0x545894 := by decide
private theorem t184x1 : plane 1 t184x = 0x1111222 := by decide
private theorem t184x2 : plane 2 t184x = 0x0 := by decide
private def t185x : List ℕ := t183x ++ t184x
private theorem t185xl : t185x.length = 51 := by simp only [t185x,plane_cat,List.length_append,t183xl,t184xl,t183x0,t183x1,t183x2,t184x0,t184x1,t184x2] <;> decide
private theorem t185x0 : plane 0 t185x = 0x1516251129111 := by simp only [t185x,plane_cat,List.length_append,t183xl,t184xl,t183x0,t183x1,t183x2,t184x0,t184x1,t184x2] <;> decide
private theorem t185x1 : plane 1 t185x = 0x444488a4444a4 := by simp only [t185x,plane_cat,List.length_append,t183xl,t184xl,t183x0,t183x1,t183x2,t184x0,t184x1,t184x2] <;> decide
private theorem t185x2 : plane 2 t185x = 0x0 := by simp only [t185x,plane_cat,List.length_append,t183xl,t184xl,t183x0,t183x1,t183x2,t184x0,t184x1,t184x2] <;> decide
private def t186x : List ℕ := t159x ++ t170x
private theorem t186xl : t186x.length = 50 := by simp only [t186x,plane_cat,List.length_append,t159xl,t170xl,t159x0,t159x1,t159x2,t170x0,t170x1,t170x2] <;> decide
private theorem t186x0 : plane 0 t186x = 0x11288a8b444a2 := by simp only [t186x,plane_cat,List.length_append,t159xl,t170xl,t159x0,t159x1,t159x2,t170x0,t170x1,t170x2] <;> decide
private theorem t186x1 : plane 1 t186x = 0x2445222229114 := by simp only [t186x,plane_cat,List.length_append,t159xl,t170xl,t159x0,t159x1,t159x2,t170x0,t170x1,t170x2] <;> decide
private theorem t186x2 : plane 2 t186x = 0x0 := by simp only [t186x,plane_cat,List.length_append,t159xl,t170xl,t159x0,t159x1,t159x2,t170x0,t170x1,t170x2] <;> decide
private def t187x : List ℕ := t185x ++ t186x
private theorem t187xl : t187x.length = 101 := by simp only [t187x,plane_cat,List.length_append,t185xl,t186xl,t185x0,t185x1,t185x2,t186x0,t186x1,t186x2] <;> decide
private theorem t187x0 : plane 0 t187x = 0x8944545a22511516251129111 := by simp only [t187x,plane_cat,List.length_append,t185xl,t186xl,t185x0,t185x1,t185x2,t186x0,t186x1,t186x2] <;> decide
private theorem t187x1 : plane 1 t187x = 0x122291111488a444488a4444a4 := by simp only [t187x,plane_cat,List.length_append,t185xl,t186xl,t185x0,t185x1,t185x2,t186x0,t186x1,t186x2] <;> decide
private theorem t187x2 : plane 2 t187x = 0x0 := by simp only [t187x,plane_cat,List.length_append,t185xl,t186xl,t185x0,t185x1,t185x2,t186x0,t186x1,t186x2] <;> decide
private def t188x : List ℕ := t182x ++ t187x
private theorem t188xl : t188x.length = 202 := by simp only [t188x,plane_cat,List.length_append,t182xl,t187xl,t182x0,t182x1,t182x2,t187x0,t187x1,t187x2] <;> decide
private theorem t188x0 : plane 0 t188x = 0x11288a8b444a22a2c4a22522225115168894454511288951528 := by simp only [t188x,plane_cat,List.length_append,t182xl,t187xl,t182x0,t182x1,t182x2,t187x0,t187x1,t187x2] <;> decide
private theorem t188x1 : plane 1 t188x = 0x244522222911488891148889488a444452229111a4452244445 := by simp only [t188x,plane_cat,List.length_append,t182xl,t187xl,t182x0,t182x1,t182x2,t187x0,t187x1,t187x2] <;> decide
private theorem t188x2 : plane 2 t188x = 0x0 := by simp only [t188x,plane_cat,List.length_append,t182xl,t187xl,t182x0,t182x1,t182x2,t187x0,t187x1,t187x2] <;> decide
private def t189x : List ℕ := [0, 2, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1]
private theorem t189xl : t189x.length = 26 := by decide
private theorem t189x0 : plane 0 t189x = 0x2511514 := by decide
private theorem t189x1 : plane 1 t189x = 0x8a4446 := by decide
private theorem t189x2 : plane 2 t189x = 0x0 := by decide
private def t190x : List ℕ := [0, 2, 0, 1, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3]
private theorem t190xl : t190x.length = 25 := by decide
private theorem t190x0 : plane 0 t190x = 0x1515148 := by decide
private theorem t190x1 : plane 1 t190x = 0x1144452 := by decide
private theorem t190x2 : plane 2 t190x = 0x0 := by decide
private def t191x : List ℕ := t189x ++ t190x
private theorem t191xl : t191x.length = 51 := by simp only [t191x,plane_cat,List.length_append,t189xl,t190xl,t189x0,t189x1,t189x2,t190x0,t190x1,t190x2] <;> decide
private theorem t191x0 : plane 0 t191x = 0x5454522511514 := by simp only [t191x,plane_cat,List.length_append,t189xl,t190xl,t189x0,t189x1,t189x2,t190x0,t190x1,t190x2] <;> decide
private theorem t191x1 : plane 1 t191x = 0x45111488a4446 := by simp only [t191x,plane_cat,List.length_append,t189xl,t190xl,t189x0,t189x1,t189x2,t190x0,t190x1,t190x2] <;> decide
private theorem t191x2 : plane 2 t191x = 0x0 := by simp only [t191x,plane_cat,List.length_append,t189xl,t190xl,t189x0,t189x1,t189x2,t190x0,t190x1,t190x2] <;> decide
private def t192x : List ℕ := [0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0]
private theorem t192xl : t192x.length = 25 := by decide
private theorem t192x0 : plane 0 t192x = 0xa2a288 := by decide
private theorem t192x1 : plane 1 t192x = 0x2888a2 := by decide
private theorem t192x2 : plane 2 t192x = 0x0 := by decide
private def t193x : List ℕ := [3, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2]
private theorem t193xl : t193x.length = 25 := by decide
private theorem t193x0 : plane 0 t193x = 0xa22511 := by decide
private theorem t193x1 : plane 1 t193x = 0x11488a5 := by decide
private theorem t193x2 : plane 2 t193x = 0x0 := by decide
private def t194x : List ℕ := t192x ++ t193x
private theorem t194xl : t194x.length = 50 := by simp only [t194x,plane_cat,List.length_append,t192xl,t193xl,t192x0,t192x1,t192x2,t193x0,t193x1,t193x2] <;> decide
private theorem t194x0 : plane 0 t194x = 0x1444a22a2a288 := by simp only [t194x,plane_cat,List.length_append,t192xl,t193xl,t192x0,t192x1,t192x2,t193x0,t193x1,t193x2] <;> decide
private theorem t194x1 : plane 1 t194x = 0x229114a2888a2 := by simp only [t194x,plane_cat,List.length_append,t192xl,t193xl,t192x0,t192x1,t192x2,t193x0,t193x1,t193x2] <;> decide
private theorem t194x2 : plane 2 t194x = 0x0 := by simp only [t194x,plane_cat,List.length_append,t192xl,t193xl,t192x0,t192x1,t192x2,t193x0,t193x1,t193x2] <;> decide
private def t195x : List ℕ := t191x ++ t194x
private theorem t195xl : t195x.length = 101 := by simp only [t195x,plane_cat,List.length_append,t191xl,t194xl,t191x0,t191x1,t191x2,t194x0,t194x1,t194x2] <;> decide
private theorem t195x0 : plane 0 t195x = 0xa225115151445454522511514 := by simp only [t195x,plane_cat,List.length_append,t191xl,t194xl,t191x0,t191x1,t191x2,t194x0,t194x1,t194x2] <;> decide
private theorem t195x1 : plane 1 t195x = 0x11488a514445145111488a4446 := by simp only [t195x,plane_cat,List.length_append,t191xl,t194xl,t191x0,t191x1,t191x2,t194x0,t194x1,t194x2] <;> decide
private theorem t195x2 : plane 2 t195x = 0x0 := by simp only [t195x,plane_cat,List.length_append,t191xl,t194xl,t191x0,t191x1,t191x2,t194x0,t194x1,t194x2] <;> decide
private def t196x : List ℕ := [0, 2, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0]
private theorem t196xl : t196x.length = 25 := by decide
private theorem t196x0 : plane 0 t196x = 0x511514 := by decide
private theorem t196x1 : plane 1 t196x = 0x8a4446 := by decide
private theorem t196x2 : plane 2 t196x = 0x0 := by decide
private def t197x : List ℕ := [1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0]
private theorem t197xl : t197x.length = 25 := by decide
private theorem t197x0 : plane 0 t197x = 0x2a2d11 := by decide
private theorem t197x1 : plane 1 t197x = 0x8888a4 := by decide
private theorem t197x2 : plane 2 t197x = 0x0 := by decide
private def t198x : List ℕ := t196x ++ t197x
private theorem t198xl : t198x.length = 50 := by simp only [t198x,plane_cat,List.length_append,t196xl,t197xl,t196x0,t196x1,t196x2,t197x0,t197x1,t197x2] <;> decide
private theorem t198x0 : plane 0 t198x = 0x545a22511514 := by simp only [t198x,plane_cat,List.length_append,t196xl,t197xl,t196x0,t196x1,t196x2,t197x0,t197x1,t197x2] <;> decide
private theorem t198x1 : plane 1 t198x = 0x11111488a4446 := by simp only [t198x,plane_cat,List.length_append,t196xl,t197xl,t196x0,t196x1,t196x2,t197x0,t197x1,t197x2] <;> decide
private theorem t198x2 : plane 2 t198x = 0x0 := by simp only [t198x,plane_cat,List.length_append,t196xl,t197xl,t196x0,t196x1,t196x2,t197x0,t197x1,t197x2] <;> decide
private def t199x : List ℕ := [1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1]
private theorem t199xl : t199x.length = 25 := by decide
private theorem t199x0 : plane 0 t199x = 0x1222251 := by decide
private theorem t199x1 : plane 1 t199x = 0x89488a := by decide
private theorem t199x2 : plane 2 t199x = 0x0 := by decide
private def t200x : List ℕ := [0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 3, 0, 1]
private theorem t200xl : t200x.length = 25 := by decide
private theorem t200x0 : plane 0 t200x = 0x1625112 := by decide
private theorem t200x1 : plane 1 t200x = 0x488a44 := by decide
private theorem t200x2 : plane 2 t200x = 0x0 := by decide
private def t201x : List ℕ := t199x ++ t200x
private theorem t201xl : t201x.length = 50 := by simp only [t201x,plane_cat,List.length_append,t199xl,t200xl,t199x0,t199x1,t199x2,t200x0,t200x1,t200x2] <;> decide
private theorem t201x0 : plane 0 t201x = 0x2c4a225222251 := by simp only [t201x,plane_cat,List.length_append,t199xl,t200xl,t199x0,t199x1,t199x2,t200x0,t200x1,t200x2] <;> decide
private theorem t201x1 : plane 1 t201x = 0x91148889488a := by simp only [t201x,plane_cat,List.length_append,t199xl,t200xl,t199x0,t199x1,t199x2,t200x0,t200x1,t200x2] <;> decide
private theorem t201x2 : plane 2 t201x = 0x0 := by simp only [t201x,plane_cat,List.length_append,t199xl,t200xl,t199x0,t199x1,t199x2,t200x0,t200x1,t200x2] <;> decide
private def t202x : List ℕ := t198x ++ t201x
private theorem t202xl : t202x.length = 100 := by simp only [t202x,plane_cat,List.length_append,t198xl,t201xl,t198x0,t198x1,t198x2,t201x0,t201x1,t201x2] <;> decide
private theorem t202x0 : plane 0 t202x = 0xb128894888944545a22511514 := by simp only [t202x,plane_cat,List.length_append,t198xl,t201xl,t198x0,t198x1,t198x2,t201x0,t201x1,t201x2] <;> decide
private theorem t202x1 : plane 1 t202x = 0x24452222522291111488a4446 := by simp only [t202x,plane_cat,List.length_append,t198xl,t201xl,t198x0,t198x1,t198x2,t201x0,t201x1,t201x2] <;> decide
private theorem t202x2 : plane 2 t202x = 0x0 := by simp only [t202x,plane_cat,List.length_append,t198xl,t201xl,t198x0,t198x1,t198x2,t201x0,t201x1,t201x2] <;> decide
private def t203x : List ℕ := t195x ++ t202x
private theorem t203xl : t203x.length = 201 := by simp only [t203x,plane_cat,List.length_append,t195xl,t202xl,t195x0,t195x1,t195x2,t202x0,t202x1,t202x2] <;> decide
private theorem t203x0 : plane 0 t203x = 0x16251129111288a8b444a22a28a225115151445454522511514 := by simp only [t203x,plane_cat,List.length_append,t195xl,t202xl,t195x0,t195x1,t195x2,t202x0,t202x1,t202x2] <;> decide
private theorem t203x1 : plane 1 t203x = 0x488a4444a445222229114888d1488a514445145111488a4446 := by simp only [t203x,plane_cat,List.length_append,t195xl,t202xl,t195x0,t195x1,t195x2,t202x0,t202x1,t202x2] <;> decide
private theorem t203x2 : plane 2 t203x = 0x0 := by simp only [t203x,plane_cat,List.length_append,t195xl,t202xl,t195x0,t195x1,t195x2,t202x0,t202x1,t202x2] <;> decide
private def t204x : List ℕ := t188x ++ t203x
private theorem t204xl : t204x.length = 403 := by simp only [t204x,plane_cat,List.length_append,t188xl,t203xl,t188x0,t188x1,t188x2,t203x0,t203x1,t203x2] <;> decide
private theorem t204x0 : plane 0 t204x = 0x589444a4444a22a2d11288a8a288944545451151514894454511288a8b444a22a2c4a22522225115168894454511288951528 := by simp only [t204x,plane_cat,List.length_append,t188xl,t203xl,t188x0,t188x1,t188x2,t203x0,t203x1,t203x2] <;> decide
private theorem t204x1 : plane 1 t204x = 0x12229111291148888a44522234522294511145144452229111a44522222911488891148889488a444452229111a4452244445 := by simp only [t204x,plane_cat,List.length_append,t188xl,t203xl,t188x0,t188x1,t188x2,t203x0,t203x1,t203x2] <;> decide
private theorem t204x2 : plane 2 t204x = 0x0 := by simp only [t204x,plane_cat,List.length_append,t188xl,t203xl,t188x0,t188x1,t188x2,t203x0,t203x1,t203x2] <;> decide
private def t205x : List ℕ := [0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2]
private theorem t205xl : t205x.length = 26 := by decide
private theorem t205x0 : plane 0 t205x = 0x11288a8 := by decide
private theorem t205x1 : plane 1 t205x = 0x2445222 := by decide
private theorem t205x2 : plane 2 t205x = 0x0 := by decide
private def t206x : List ℕ := [0, 2, 1, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0]
private theorem t206xl : t206x.length = 25 := by decide
private theorem t206x0 : plane 0 t206x = 0x88a8b4 := by decide
private theorem t206x1 : plane 1 t206x = 0x522222 := by decide
private theorem t206x2 : plane 2 t206x = 0x0 := by decide
private def t207x : List ℕ := t205x ++ t206x
private theorem t207xl : t207x.length = 51 := by simp only [t207x,plane_cat,List.length_append,t205xl,t206xl,t205x0,t205x1,t205x2,t206x0,t206x1,t206x2] <;> decide
private theorem t207x0 : plane 0 t207x = 0x222a2d11288a8 := by simp only [t207x,plane_cat,List.length_append,t205xl,t206xl,t205x0,t205x1,t205x2,t206x0,t206x1,t206x2] <;> decide
private theorem t207x1 : plane 1 t207x = 0x148888a445222 := by simp only [t207x,plane_cat,List.length_append,t205xl,t206xl,t205x0,t205x1,t205x2,t206x0,t206x1,t206x2] <;> decide
private theorem t207x2 : plane 2 t207x = 0x0 := by simp only [t207x,plane_cat,List.length_append,t205xl,t206xl,t205x0,t205x1,t205x2,t206x0,t206x1,t206x2] <;> decide
private def t208x : List ℕ := [1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0]
private theorem t208xl : t208x.length = 25 := by decide
private theorem t208x0 : plane 0 t208x = 0x2a2889 := by decide
private theorem t208x1 : plane 1 t208x = 0x888d22 := by decide
private theorem t208x2 : plane 2 t208x = 0x0 := by decide
private def t209x : List ℕ := [1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3]
private theorem t209xl : t209x.length = 25 := by decide
private theorem t209x0 : plane 0 t209x = 0x1452251 := by decide
private theorem t209x1 : plane 1 t209x = 0x111488a := by decide
private theorem t209x2 : plane 2 t209x = 0x0 := by decide
private def t210x : List ℕ := t208x ++ t209x
private theorem t210xl : t210x.length = 50 := by simp only [t210x,plane_cat,List.length_append,t208xl,t209xl,t208x0,t208x1,t208x2,t209x0,t209x1,t209x2] <;> decide
private theorem t210x0 : plane 0 t210x = 0x28a44a22a2889 := by simp only [t210x,plane_cat,List.length_append,t208xl,t209xl,t208x0,t208x1,t208x2,t209x0,t209x1,t209x2] <;> decide
private theorem t210x1 : plane 1 t210x = 0x2229114888d22 := by simp only [t210x,plane_cat,List.length_append,t208xl,t209xl,t208x0,t208x1,t208x2,t209x0,t209x1,t209x2] <;> decide
private theorem t210x2 : plane 2 t210x = 0x0 := by simp only [t210x,plane_cat,List.length_append,t208xl,t209xl,t208x0,t208x1,t208x2,t209x0,t209x1,t209x2] <;> decide
private def t211x : List ℕ := t207x ++ t210x
private theorem t211xl : t211x.length = 101 := by simp only [t211x,plane_cat,List.length_append,t207xl,t210xl,t207x0,t207x1,t207x2,t210x0,t210x1,t210x2] <;> decide
private theorem t211x0 : plane 0 t211x = 0x1452251151444a22a2d11288a8 := by simp only [t211x,plane_cat,List.length_append,t207xl,t210xl,t207x0,t207x1,t207x2,t210x0,t210x1,t210x2] <;> decide
private theorem t211x1 : plane 1 t211x = 0x111488a444691148888a445222 := by simp only [t211x,plane_cat,List.length_append,t207xl,t210xl,t207x0,t207x1,t207x2,t210x0,t210x1,t210x2] <;> decide
private theorem t211x2 : plane 2 t211x = 0x0 := by simp only [t211x,plane_cat,List.length_append,t207xl,t210xl,t207x0,t207x1,t207x2,t210x0,t210x1,t210x2] <;> decide
private def t212x : List ℕ := [0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3]
private theorem t212xl : t212x.length = 26 := by decide
private theorem t212x0 : plane 0 t212x = 0x28a22a2 := by decide
private theorem t212x1 : plane 1 t212x = 0x2228a28 := by decide
private theorem t212x2 : plane 2 t212x = 0x0 := by decide
private def t213x : List ℕ := [0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2]
private theorem t213xl : t213x.length = 25 := by decide
private theorem t213x0 : plane 0 t213x = 0x4a22a2 := by decide
private theorem t213x1 : plane 1 t213x = 0x1114a28 := by decide
private theorem t213x2 : plane 2 t213x = 0x0 := by decide
private def t214x : List ℕ := t212x ++ t213x
private theorem t214xl : t214x.length = 51 := by simp only [t214x,plane_cat,List.length_append,t212xl,t213xl,t212x0,t212x1,t212x2,t213x0,t213x1,t213x2] <;> decide
private theorem t214x0 : plane 0 t214x = 0x1288a8a8a22a2 := by simp only [t214x,plane_cat,List.length_append,t212xl,t213xl,t212x0,t212x1,t212x2,t213x0,t213x1,t213x2] <;> decide
private theorem t214x1 : plane 1 t214x = 0x44528a2228a28 := by simp only [t214x,plane_cat,List.length_append,t212xl,t213xl,t212x0,t212x1,t212x2,t213x0,t213x1,t213x2] <;> decide
private theorem t214x2 : plane 2 t214x = 0x0 := by simp only [t214x,plane_cat,List.length_append,t212xl,t213xl,t212x0,t212x1,t212x2,t213x0,t213x1,t213x2] <;> decide
private def t215x : List ℕ := t1x ++ t3x
private theorem t215xl : t215x.length = 50 := by simp only [t215x,plane_cat,List.length_append,t1xl,t3xl,t1x0,t1x1,t1x2,t3x0,t3x1,t3x2] <;> decide
private theorem t215x0 : plane 0 t215x = 0x2a2d11288a8a2 := by simp only [t215x,plane_cat,List.length_append,t1xl,t3xl,t1x0,t1x1,t1x2,t3x0,t3x1,t3x2] <;> decide
private theorem t215x1 : plane 1 t215x = 0x888a44522234 := by simp only [t215x,plane_cat,List.length_append,t1xl,t3xl,t1x0,t1x1,t1x2,t3x0,t3x1,t3x2] <;> decide
private theorem t215x2 : plane 2 t215x = 0x0 := by simp only [t215x,plane_cat,List.length_append,t1xl,t3xl,t1x0,t1x1,t1x2,t3x0,t3x1,t3x2] <;> decide
private def t216x : List ℕ := t214x ++ t215x
private theorem t216xl : t216x.length = 101 := by simp only [t216x,plane_cat,List.length_append,t214xl,t215xl,t214x0,t214x1,t214x2,t215x0,t215x1,t215x2] <;> decide
private theorem t216x0 : plane 0 t216x = 0x15168894454511288a8a8a22a2 := by simp only [t216x,plane_cat,List.length_append,t214xl,t215xl,t214x0,t214x1,t214x2,t215x0,t215x1,t215x2] <;> decide
private theorem t216x1 : plane 1 t216x = 0x44452229111a44528a2228a28 := by simp only [t216x,plane_cat,List.length_append,t214xl,t215xl,t214x0,t214x1,t214x2,t215x0,t215x1,t215x2] <;> decide
private theorem t216x2 : plane 2 t216x = 0x0 := by simp only [t216x,plane_cat,List.length_append,t214xl,t215xl,t214x0,t214x1,t214x2,t215x0,t215x1,t215x2] <;> decide
private def t217x : List ℕ := t211x ++ t216x
private theorem t217xl : t217x.length = 202 := by simp only [t217x,plane_cat,List.length_append,t211xl,t216xl,t211x0,t211x1,t211x2,t216x0,t216x1,t216x2] <;> decide
private theorem t217x0 : plane 0 t217x = 0x2a2d11288a8a22511515144545452251151444a22a2d11288a8 := by simp only [t217x,plane_cat,List.length_append,t211xl,t216xl,t211x0,t211x1,t211x2,t216x0,t216x1,t216x2] <;> decide
private theorem t217x1 : plane 1 t217x = 0x888a4452223488a514445145111488a444691148888a445222 := by simp only [t217x,plane_cat,List.length_append,t211xl,t216xl,t211x0,t211x1,t211x2,t216x0,t216x1,t216x2] <;> decide
private theorem t217x2 : plane 2 t217x = 0x0 := by simp only [t217x,plane_cat,List.length_append,t211xl,t216xl,t211x0,t211x1,t211x2,t216x0,t216x1,t216x2] <;> decide
private def t218x : List ℕ := [0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0]
private theorem t218xl : t218x.length = 26 := by decide
private theorem t218x0 : plane 0 t218x = 0x1111288 := by decide
private theorem t218x1 : plane 1 t218x = 0x4a4452 := by decide
private theorem t218x2 : plane 2 t218x = 0x0 := by decide
private def t219x : List ℕ := [2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 3]
private theorem t219xl : t219x.length = 25 := by decide
private theorem t219x0 : plane 0 t219x = 0x189444a := by decide
private theorem t219x1 : plane 1 t219x = 0x1222911 := by decide
private theorem t219x2 : plane 2 t219x = 0x0 := by decide
private def t220x : List ℕ := t218x ++ t219x
private theorem t220xl : t220x.length = 51 := by simp only [t220x,plane_cat,List.length_append,t218xl,t219xl,t218x0,t218x1,t218x2,t219x0,t219x1,t219x2] <;> decide
private theorem t220x0 : plane 0 t220x = 0x6251129111288 := by simp only [t220x,plane_cat,List.length_append,t218xl,t219xl,t218x0,t218x1,t218x2,t219x0,t219x1,t219x2] <;> decide
private theorem t220x1 : plane 1 t220x = 0x488a4444a4452 := by simp only [t220x,plane_cat,List.length_append,t218xl,t219xl,t218x0,t218x1,t218x2,t219x0,t219x1,t219x2] <;> decide
private theorem t220x2 : plane 2 t220x = 0x0 := by simp only [t220x,plane_cat,List.length_append,t218xl,t219xl,t218x0,t218x1,t218x2,t219x0,t219x1,t219x2] <;> decide
private def t221x : List ℕ := t8x ++ t10x
private theorem t221xl : t221x.length = 50 := by simp only [t221x,plane_cat,List.length_append,t8xl,t10xl,t8x0,t8x1,t8x2,t10x0,t10x1,t10x2] <;> decide
private theorem t221x0 : plane 0 t221x = 0x8a8b444a22a2 := by simp only [t221x,plane_cat,List.length_append,t8xl,t10xl,t8x0,t8x1,t8x2,t10x0,t10x1,t10x2] <;> decide
private theorem t221x1 : plane 1 t221x = 0x1222229114888 := by simp only [t221x,plane_cat,List.length_append,t8xl,t10xl,t8x0,t8x1,t8x2,t10x0,t10x1,t10x2] <;> decide
private theorem t221x2 : plane 2 t221x = 0x0 := by simp only [t221x,plane_cat,List.length_append,t8xl,t10xl,t8x0,t8x1,t8x2,t10x0,t10x1,t10x2] <;> decide
private def t222x : List ℕ := t220x ++ t221x
private theorem t222xl : t222x.length = 101 := by simp only [t222x,plane_cat,List.length_append,t220xl,t221xl,t220x0,t220x1,t220x2,t221x0,t221x1,t221x2] <;> decide
private theorem t222x0 : plane 0 t222x = 0x4545a22511516251129111288 := by simp only [t222x,plane_cat,List.length_append,t220xl,t221xl,t220x0,t220x1,t220x2,t221x0,t221x1,t221x2] <;> decide
private theorem t222x1 : plane 1 t222x = 0x91111488a444488a4444a4452 := by simp only [t222x,plane_cat,List.length_append,t220xl,t221xl,t220x0,t220x1,t220x2,t221x0,t221x1,t221x2] <;> decide
private theorem t222x2 : plane 2 t222x = 0x0 := by simp only [t222x,plane_cat,List.length_append,t220xl,t221xl,t220x0,t220x1,t220x2,t221x0,t221x1,t221x2] <;> decide
private def t223x : List ℕ := [0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 3, 0, 1, 0, 2, 0]
private theorem t223xl : t223x.length = 25 := by decide
private theorem t223x0 : plane 0 t223x = 0x291288 := by decide
private theorem t223x1 : plane 1 t223x = 0x8a4452 := by decide
private theorem t223x2 : plane 2 t223x = 0x0 := by decide
private def t224x : List ℕ := t11x ++ t223x
private theorem t224xl : t224x.length = 50 := by simp only [t224x,plane_cat,List.length_append,t11xl,t223xl,t11x0,t11x1,t11x2,t223x0,t223x1,t223x2] <;> decide
private theorem t224x0 : plane 0 t224x = 0x52251151444a := by simp only [t224x,plane_cat,List.length_append,t11xl,t223xl,t11x0,t11x1,t11x2,t223x0,t223x1,t223x2] <;> decide
private theorem t224x1 : plane 1 t224x = 0x11488a4446911 := by simp only [t224x,plane_cat,List.length_append,t11xl,t223xl,t11x0,t11x1,t11x2,t223x0,t223x1,t223x2] <;> decide
private theorem t224x2 : plane 2 t224x = 0x0 := by simp only [t224x,plane_cat,List.length_append,t11xl,t223xl,t11x0,t11x1,t11x2,t223x0,t223x1,t223x2] <;> decide
private def t225x : List ℕ := [1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2]
private theorem t225xl : t225x.length = 25 := by decide
private theorem t225x0 : plane 0 t225x = 0x511515 := by decide
private theorem t225x1 : plane 1 t225x = 0x1145144 := by decide
private theorem t225x2 : plane 2 t225x = 0x0 := by decide
private def t226x : List ℕ := [0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2]
private theorem t226xl : t226x.length = 25 := by decide
private theorem t226x0 : plane 0 t226x = 0xa22a2a := by decide
private theorem t226x1 : plane 1 t226x = 0x114a288 := by decide
private theorem t226x2 : plane 2 t226x = 0x0 := by decide
private def t227x : List ℕ := t225x ++ t226x
private theorem t227xl : t227x.length = 50 := by simp only [t227x,plane_cat,List.length_append,t225xl,t226xl,t225x0,t225x1,t225x2,t226x0,t226x1,t226x2] <;> decide
private theorem t227x0 : plane 0 t227x = 0x1445454511515 := by simp only [t227x,plane_cat,List.length_append,t225xl,t226xl,t225x0,t225x1,t225x2,t226x0,t226x1,t226x2] <;> decide
private theorem t227x1 : plane 1 t227x = 0x2294511145144 := by simp only [t227x,plane_cat,List.length_append,t225xl,t226xl,t225x0,t225x1,t225x2,t226x0,t226x1,t226x2] <;> decide
private theorem t227x2 : plane 2 t227x = 0x0 := by simp only [t227x,plane_cat,List.length_append,t225xl,t226xl,t225x0,t225x1,t225x2,t226x0,t226x1,t226x2] <;> decide
private def t228x : List ℕ := t224x ++ t227x
private theorem t228xl : t228x.length = 100 := by simp only [t228x,plane_cat,List.length_append,t224xl,t227xl,t224x0,t224x1,t224x2,t227x0,t227x1,t227x2] <;> decide
private theorem t228x0 : plane 0 t228x = 0x511515144545452251151444a := by simp only [t228x,plane_cat,List.length_append,t224xl,t227xl,t224x0,t224x1,t224x2,t227x0,t227x1,t227x2] <;> decide
private theorem t228x1 : plane 1 t228x = 0x8a514445145111488a4446911 := by simp only [t228x,plane_cat,List.length_append,t224xl,t227xl,t224x0,t224x1,t224x2,t227x0,t227x1,t227x2] <;> decide
private theorem t228x2 : plane 2 t228x = 0x0 := by simp only [t228x,plane_cat,List.length_append,t224xl,t227xl,t224x0,t224x1,t224x2,t227x0,t227x1,t227x2] <;> decide
private def t229x : List ℕ := t222x ++ t228x
private theorem t229xl : t229x.length = 201 := by simp only [t229x,plane_cat,List.length_append,t222xl,t228xl,t222x0,t222x1,t222x2,t228x0,t228x1,t228x2] <;> decide
private theorem t229x0 : plane 0 t229x = 0xa22a2a288a8a8a44a22a288944545a22511516251129111288 := by simp only [t229x,plane_cat,List.length_append,t222xl,t228xl,t222x0,t222x1,t222x2,t228x0,t228x1,t228x2] <;> decide
private theorem t229x1 : plane 1 t229x = 0x114a2888a28a2229114888d22291111488a444488a4444a4452 := by simp only [t229x,plane_cat,List.length_append,t222xl,t228xl,t222x0,t222x1,t222x2,t228x0,t228x1,t228x2] <;> decide
private theorem t229x2 : plane 2 t229x = 0x0 := by simp only [t229x,plane_cat,List.length_append,t222xl,t228xl,t222x0,t222x1,t222x2,t228x0,t228x1,t228x2] <;> decide
private def t230x : List ℕ := t217x ++ t229x
private theorem t230xl : t230x.length = 403 := by simp only [t230x,plane_cat,List.length_append,t217xl,t229xl,t217x0,t217x1,t217x2,t229x0,t229x1,t229x2] <;> decide
private theorem t230x0 : plane 0 t230x = 0x288a8a8a22a2a291288a8a225115168894454589444a4444a22a2d11288a8a22511515144545452251151444a22a2d11288a8 := by simp only [t230x,plane_cat,List.length_append,t217xl,t229xl,t217x0,t217x1,t217x2,t229x0,t229x1,t229x2] <;> decide
private theorem t230x1 : plane 1 t230x = 0x4528a2228a2888a4452223488a4444522291112229111291148888a4452223488a514445145111488a444691148888a445222 := by simp only [t230x,plane_cat,List.length_append,t217xl,t229xl,t217x0,t217x1,t217x2,t229x0,t229x1,t229x2] <;> decide
private theorem t230x2 : plane 2 t230x = 0x0 := by simp only [t230x,plane_cat,List.length_append,t217xl,t229xl,t217x0,t217x1,t217x2,t229x0,t229x1,t229x2] <;> decide
private def t231x : List ℕ := t204x ++ t230x
private theorem t231xl : t231x.length = 806 := by simp only [t231x,plane_cat,List.length_append,t204xl,t230xl,t204x0,t204x1,t204x2,t230x0,t230x1,t230x2] <;> decide
private theorem t231x0 : plane 0 t231x = 0x144545451151514894454511288a8b444a22a2c4a22522225115168894454511288a8a8a22a2a291288a8a225115168894454589444a4444a22a2d11288a8a288944545451151514894454511288a8b444a22a2c4a22522225115168894454511288951528 := by simp only [t231x,plane_cat,List.length_append,t204xl,t230xl,t204x0,t204x1,t204x2,t230x0,t230x1,t230x2] <;> decide
private theorem t231x1 : plane 1 t231x = 0x2294511145144452229111a44522222911488891148889488a444452229111a44528a2228a2888a4452223488a4444522291112229111291148888a44522234522294511145144452229111a44522222911488891148889488a444452229111a4452244445 := by simp only [t231x,plane_cat,List.length_append,t204xl,t230xl,t204x0,t204x1,t204x2,t230x0,t230x1,t230x2] <;> decide
private theorem t231x2 : plane 2 t231x = 0x0 := by simp only [t231x,plane_cat,List.length_append,t204xl,t230xl,t204x0,t204x1,t204x2,t230x0,t230x1,t230x2] <;> decide
private def t232x : List ℕ := t177x ++ t231x
private theorem t232xl : t232x.length = 1613 := by simp only [t232x,plane_cat,List.length_append,t177xl,t231xl,t177x0,t177x1,t177x2,t231x0,t231x1,t231x2] <;> decide
private theorem t232x0 : plane 0 t232x = 0xa22a2a288a8a8a44a22a288944545a22511516251129111288a8b444a22a288944545451151514894454511288a8b444a22a2c4a2252222511516889445451444a22a2a288a8a8a44a22a288944545a22511516251129111288a8b444a22a2889444a8a944545451151514894454511288a8b444a22a2c4a22522225115168894454511288a8a8a22a2a291288a8a225115168894454589444a4444a22a2d11288a8a288944545451151514894454511288a8b444a22a2c4a2252222511516889445451128894454545 := by simp only [t232x,plane_cat,List.length_append,t177xl,t231xl,t177x0,t177x1,t177x2,t231x0,t231x1,t231x2] <;> decide
private theorem t232x1 : plane 1 t232x = 0x114a2888a28a2229114888d22291111488a444488a4444a445222229114888d22294511145144452229111a44522222911488891148889488a444452229111a29114a2888a28a2229114888d22291111488a444488a4444a445222229114888d222912222294511145144452229111a44522222911488891148889488a444452229111a44528a2228a2888a4452223488a4444522291112229111291148888a44522234522294511145144452229111a44522222911488891148889488a444452229111a445225145111 := by simp only [t232x,plane_cat,List.length_append,t177xl,t231xl,t177x0,t177x1,t177x2,t231x0,t231x1,t231x2] <;> decide
private theorem t232x2 : plane 2 t232x = 0x0 := by simp only [t232x,plane_cat,List.length_append,t177xl,t231xl,t177x0,t177x1,t177x2,t231x0,t231x1,t231x2] <;> decide
private def t233x : List ℕ := t121x ++ t232x
private theorem t233xl : t233x.length = 3226 := by simp only [t233x,plane_cat,List.length_append,t121xl,t232xl,t121x0,t121x1,t121x2,t232x0,t232x1,t232x2] <;> decide
private theorem t233x0 : plane 0 t233x = 0x144545451151514894454511288a8b444a22a2c4a22522225115168894454511288a8a8a22a2a291288a8a225115168894454589444a4444a22a2d11288a8a288944545451151514894454511288a8b444a22a2c4a225222251151688944545112889515288a8a8a22a2a291288a8a225115168894454589444a4444a22a2d11288a8a22511515144545452251151444a22a2d11288a8b128894888944545a22511514511288a8a8a22a2a291288a8a225115168894454589444a4444a22a2d11288a8a22511288a8a8a22a2a511515144545452251151444a22a2d11288a8b128894888944545a2251151444a22a2a288a8a8a44a22a288944545a22511516251129111288a8b444a22a28a22511515144545452251151444a22a2d11288a8b128894888944545a2251151444a225454a22a2a288a8a8a44a22a288944545a22511516251129111288a8b444a22a288944545451151514894454511288a8b444a22a2c4a2252222511516889445451444a22a2a288a8a8a44a22a288944545a22511516251129111288a8b444a22a2889444a2 := by simp only [t233x,plane_cat,List.length_append,t121xl,t232xl,t121x0,t121x1,t121x2,t232x0,t232x1,t232x2] <;> decide
private theorem t233x1 : plane 1 t233x = 0x2294511145144452229111a44522222911488891148889488a444452229111a44528a2228a2888a4452223488a4444522291112229111291148888a44522234522294511145144452229111a44522222911488891148889488a444452229111a445224444528a2228a2888a4452223488a4444522291112229111291148888a4452223488a514445145111488a444691148888a44522224452222522291111488a44468a44528a2228a2888a4452223488a4444522291112229111291148888a4452223488a44a28a2228a2888a514445145111488a444691148888a44522224452222522291111488a44469114a2888a28a2229114888d22291111488a444488a4444a445222229114888d1488a514445145111488a444691148888a44522224452222522291111488a444691148911114a2888a28a2229114888d22291111488a444488a4444a445222229114888d22294511145144452229111a44522222911488891148889488a444452229111a29114a2888a28a2229114888d22291111488a444488a4444a445222229114888d2229128 := by simp only [t233x,plane_cat,List.length_append,t121xl,t232xl,t121x0,t121x1,t121x2,t232x0,t232x1,t232x2] <;> decide
private theorem t233x2 : plane 2 t233x = 0x0 := by simp only [t233x,plane_cat,List.length_append,t121xl,t232xl,t121x0,t121x1,t121x2,t232x0,t232x1,t232x2] <;> decide
private def t234x : List ℕ := [0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2]
private theorem t234xl : t234x.length = 26 := by decide
private theorem t234x0 : plane 0 t234x = 0xa22a2a := by decide
private theorem t234x1 : plane 1 t234x = 0x228a288 := by decide
private theorem t234x2 : plane 2 t234x = 0x0 := by decide
private def t235x : List ℕ := [0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0]
private theorem t235xl : t235x.length = 25 := by decide
private theorem t235x0 : plane 0 t235x = 0xa22a2a := by decide
private theorem t235x1 : plane 1 t235x = 0x882288 := by decide
private theorem t235x2 : plane 2 t235x = 0x8000 := by decide
private def t236x : List ℕ := t234x ++ t235x
private theorem t236xl : t236x.length = 51 := by simp only [t236x,plane_cat,List.length_append,t234xl,t235xl,t234x0,t234x1,t234x2,t235x0,t235x1,t235x2] <;> decide
private theorem t236x0 : plane 0 t236x = 0x288a8a8a22a2a := by simp only [t236x,plane_cat,List.length_append,t234xl,t235xl,t234x0,t234x1,t234x2,t235x0,t235x1,t235x2] <;> decide
private theorem t236x1 : plane 1 t236x = 0x2208a2228a288 := by simp only [t236x,plane_cat,List.length_append,t234xl,t235xl,t234x0,t234x1,t234x2,t235x0,t235x1,t235x2] <;> decide
private theorem t236x2 : plane 2 t236x = 0x20000000000 := by simp only [t236x,plane_cat,List.length_append,t234xl,t235xl,t234x0,t234x1,t234x2,t235x0,t235x1,t235x2] <;> decide
private def t237x : List ℕ := [1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3]
private theorem t237xl : t237x.length = 25 := by decide
private theorem t237x0 : plane 0 t237x = 0x1515111 := by decide
private theorem t237x1 : plane 1 t237x = 0x1144404 := by decide
private theorem t237x2 : plane 2 t237x = 0x40 := by decide
private def t238x : List ℕ := t237x ++ t192x
private theorem t238xl : t238x.length = 50 := by simp only [t238x,plane_cat,List.length_append,t237xl,t192xl,t237x0,t237x1,t237x2,t192x0,t192x1,t192x2] <;> decide
private theorem t238x0 : plane 0 t238x = 0x1454511515111 := by simp only [t238x,plane_cat,List.length_append,t237xl,t192xl,t237x0,t237x1,t237x2,t192x0,t192x1,t192x2] <;> decide
private theorem t238x1 : plane 1 t238x = 0x511145144404 := by simp only [t238x,plane_cat,List.length_append,t237xl,t192xl,t237x0,t237x1,t237x2,t192x0,t192x1,t192x2] <;> decide
private theorem t238x2 : plane 2 t238x = 0x40 := by simp only [t238x,plane_cat,List.length_append,t237xl,t192xl,t237x0,t237x1,t237x2,t192x0,t192x1,t192x2] <;> decide
private def t239x : List ℕ := t236x ++ t238x
private theorem t239xl : t239x.length = 101 := by simp only [t239x,plane_cat,List.length_append,t236xl,t238xl,t236x0,t236x1,t236x2,t238x0,t238x1,t238x2] <;> decide
private theorem t239x0 : plane 0 t239x = 0xa2a288a8a888a88a8a8a22a2a := by simp only [t239x,plane_cat,List.length_append,t236xl,t238xl,t236x0,t236x1,t236x2,t238x0,t238x1,t238x2] <;> decide
private theorem t239x1 : plane 1 t239x = 0x2888a28a22022208a2228a288 := by simp only [t239x,plane_cat,List.length_append,t236xl,t238xl,t236x0,t236x1,t236x2,t238x0,t238x1,t238x2] <;> decide
private theorem t239x2 : plane 2 t239x = 0x200020000000000 := by simp only [t239x,plane_cat,List.length_append,t236xl,t238xl,t236x0,t236x1,t236x2,t238x0,t238x1,t238x2] <;> decide
private def t240x : List ℕ := [3, 0, 2, 0, 1, 0, 2, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0]
private theorem t240xl : t240x.length = 26 := by decide
private theorem t240x0 : plane 0 t240x = 0x454411 := by decide
private theorem t240x1 : plane 1 t240x = 0x111045 := by decide
private theorem t240x2 : plane 2 t240x = 0x1000100 := by decide
private def t241x : List ℕ := t240x ++ t112x
private theorem t241xl : t241x.length = 51 := by simp only [t241x,plane_cat,List.length_append,t240xl,t112xl,t240x0,t240x1,t240x2,t112x0,t112x1,t112x2] <;> decide
private theorem t241x0 : plane 0 t241x = 0x4454544454411 := by simp only [t241x,plane_cat,List.length_append,t240xl,t112xl,t240x0,t240x1,t240x2,t112x0,t112x1,t112x2] <;> decide
private theorem t241x1 : plane 1 t241x = 0x5145110111045 := by simp only [t241x,plane_cat,List.length_append,t240xl,t112xl,t240x0,t240x1,t240x2,t112x0,t112x1,t112x2] <;> decide
private theorem t241x2 : plane 2 t241x = 0x1000100 := by simp only [t241x,plane_cat,List.length_append,t240xl,t112xl,t240x0,t240x1,t240x2,t112x0,t112x1,t112x2] <;> decide
private def t242x : List ℕ := [0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 3, 0]
private theorem t242xl : t242x.length = 25 := by decide
private theorem t242x0 : plane 0 t242x = 0xa2a2a2 := by decide
private theorem t242x1 : plane 1 t242x = 0x8a2888 := by decide
private theorem t242x2 : plane 2 t242x = 0x0 := by decide
private def t243x : List ℕ := [1, 0, 2, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1]
private theorem t243xl : t243x.length = 25 := by decide
private theorem t243x0 : plane 0 t243x = 0x1514451 := by decide
private theorem t243x1 : plane 1 t243x = 0x445144 := by decide
private theorem t243x2 : plane 2 t243x = 0x0 := by decide
private def t244x : List ℕ := t242x ++ t243x
private theorem t244xl : t244x.length = 50 := by simp only [t244x,plane_cat,List.length_append,t242xl,t243xl,t242x0,t242x1,t242x2,t243x0,t243x1,t243x2] <;> decide
private theorem t244x0 : plane 0 t244x = 0x2a288a2a2a2a2 := by simp only [t244x,plane_cat,List.length_append,t242xl,t243xl,t242x0,t242x1,t242x2,t243x0,t243x1,t243x2] <;> decide
private theorem t244x1 : plane 1 t244x = 0x88a2888a2888 := by simp only [t244x,plane_cat,List.length_append,t242xl,t243xl,t242x0,t242x1,t242x2,t243x0,t243x1,t243x2] <;> decide
private theorem t244x2 : plane 2 t244x = 0x0 := by simp only [t244x,plane_cat,List.length_append,t242xl,t243xl,t242x0,t242x1,t242x2,t243x0,t243x1,t243x2] <;> decide
private def t245x : List ℕ := t241x ++ t244x
private theorem t245xl : t245x.length = 101 := by simp only [t245x,plane_cat,List.length_append,t241xl,t244xl,t241x0,t241x1,t241x2,t244x0,t244x1,t244x2] <;> decide
private theorem t245x0 : plane 0 t245x = 0x15144515151514454544454411 := by simp only [t245x,plane_cat,List.length_append,t241xl,t244xl,t241x0,t241x1,t241x2,t244x0,t244x1,t244x2] <;> decide
private theorem t245x1 : plane 1 t245x = 0x4451444514445145110111045 := by simp only [t245x,plane_cat,List.length_append,t241xl,t244xl,t241x0,t241x1,t241x2,t244x0,t244x1,t244x2] <;> decide
private theorem t245x2 : plane 2 t245x = 0x1000100 := by simp only [t245x,plane_cat,List.length_append,t241xl,t244xl,t241x0,t241x1,t241x2,t244x0,t244x1,t244x2] <;> decide
private def t246x : List ℕ := t239x ++ t245x
private theorem t246xl : t246x.length = 202 := by simp only [t246x,plane_cat,List.length_append,t239xl,t245xl,t239x0,t239x1,t239x2,t245x0,t245x1,t245x2] <;> decide
private theorem t246x0 : plane 0 t246x = 0x2a288a2a2a2a288a8a888a8822a2a288a8a888a88a8a8a22a2a := by simp only [t246x,plane_cat,List.length_append,t239xl,t245xl,t239x0,t239x1,t239x2,t245x0,t245x1,t245x2] <;> decide
private theorem t246x1 : plane 1 t246x = 0x88a2888a2888a28a22022208a2888a28a22022208a2228a288 := by simp only [t246x,plane_cat,List.length_append,t239xl,t245xl,t239x0,t239x1,t239x2,t245x0,t245x1,t245x2] <;> decide
private theorem t246x2 : plane 2 t246x = 0x20002000000000000200020000000000 := by simp only [t246x,plane_cat,List.length_append,t239xl,t245xl,t239x0,t239x1,t239x2,t245x0,t245x1,t245x2] <;> decide
private def t247x : List ℕ := [0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1]
private theorem t247xl : t247x.length = 26 := by decide
private theorem t247x0 : plane 0 t247x = 0x2a288a8 := by decide
private theorem t247x1 : plane 1 t247x = 0x88a28a := by decide
private theorem t247x2 : plane 2 t247x = 0x0 := by decide
private def t248x : List ℕ := [0, 2, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 2, 0]
private theorem t248xl : t248x.length = 25 := by decide
private theorem t248x0 : plane 0 t248x = 0x222a20 := by decide
private theorem t248x1 : plane 1 t248x = 0x808882 := by decide
private theorem t248x2 : plane 2 t248x = 0x80008 := by decide
private def t249x : List ℕ := t247x ++ t248x
private theorem t249xl : t249x.length = 51 := by simp only [t249x,plane_cat,List.length_append,t247xl,t248xl,t247x0,t247x1,t247x2,t248x0,t248x1,t248x2] <;> decide
private theorem t249x0 : plane 0 t249x = 0x88a882a288a8 := by simp only [t249x,plane_cat,List.length_append,t247xl,t248xl,t247x0,t247x1,t247x2,t248x0,t248x1,t248x2] <;> decide
private theorem t249x1 : plane 1 t249x = 0x202220888a28a := by simp only [t249x,plane_cat,List.length_append,t247xl,t248xl,t247x0,t247x1,t247x2,t248x0,t248x1,t248x2] <;> decide
private theorem t249x2 : plane 2 t249x = 0x200020000000 := by simp only [t249x,plane_cat,List.length_append,t247xl,t248xl,t247x0,t247x1,t247x2,t248x0,t248x1,t248x2] <;> decide
private def t250x : List ℕ := [0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 4, 0, 1, 0]
private theorem t250xl : t250x.length = 25 := by decide
private theorem t250x0 : plane 0 t250x = 0x822a2a := by decide
private theorem t250x1 : plane 1 t250x = 0x8a288 := by decide
private theorem t250x2 : plane 2 t250x = 0x200000 := by decide
private def t251x : List ℕ := t225x ++ t250x
private theorem t251xl : t251x.length = 50 := by simp only [t251x,plane_cat,List.length_append,t225xl,t250xl,t225x0,t225x1,t225x2,t250x0,t250x1,t250x2] <;> decide
private theorem t251x0 : plane 0 t251x = 0x1045454511515 := by simp only [t251x,plane_cat,List.length_append,t225xl,t250xl,t225x0,t225x1,t225x2,t250x0,t250x1,t250x2] <;> decide
private theorem t251x1 : plane 1 t251x = 0x114511145144 := by simp only [t251x,plane_cat,List.length_append,t225xl,t250xl,t225x0,t225x1,t225x2,t250x0,t250x1,t250x2] <;> decide
private theorem t251x2 : plane 2 t251x = 0x400000000000 := by simp only [t251x,plane_cat,List.length_append,t225xl,t250xl,t225x0,t225x1,t225x2,t250x0,t250x1,t250x2] <;> decide
private def t252x : List ℕ := t249x ++ t251x
private theorem t252xl : t252x.length = 101 := by simp only [t252x,plane_cat,List.length_append,t249xl,t251xl,t249x0,t249x1,t249x2,t251x0,t251x1,t251x2] <;> decide
private theorem t252x0 : plane 0 t252x = 0x822a2a288a8a888a882a288a8 := by simp only [t252x,plane_cat,List.length_append,t249xl,t251xl,t249x0,t249x1,t249x2,t251x0,t251x1,t251x2] <;> decide
private theorem t252x1 : plane 1 t252x = 0x8a2888a28a2202220888a28a := by simp only [t252x,plane_cat,List.length_append,t249xl,t251xl,t249x0,t249x1,t249x2,t251x0,t251x1,t251x2] <;> decide
private theorem t252x2 : plane 2 t252x = 0x2000000000000200020000000 := by simp only [t252x,plane_cat,List.length_append,t249xl,t251xl,t249x0,t249x1,t249x2,t251x0,t251x1,t251x2] <;> decide
private def t253x : List ℕ := [2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2]
private theorem t253xl : t253x.length = 25 := by decide
private theorem t253x0 : plane 0 t253x = 0x544454 := by decide
private theorem t253x1 : plane 1 t253x = 0x1110111 := by decide
private theorem t253x2 : plane 2 t253x = 0x1000 := by decide
private def t254x : List ℕ := [0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0]
private theorem t254xl : t254x.length = 25 := by decide
private theorem t254x0 : plane 0 t254x = 0xa8a22a := by decide
private theorem t254x1 : plane 1 t254x = 0x2228a2 := by decide
private theorem t254x2 : plane 2 t254x = 0x0 := by decide
private def t255x : List ℕ := t253x ++ t254x
private theorem t255xl : t255x.length = 50 := by simp only [t255x,plane_cat,List.length_append,t253xl,t254xl,t253x0,t253x1,t253x2,t254x0,t254x1,t254x2] <;> decide
private theorem t255x0 : plane 0 t255x = 0x1514454544454 := by simp only [t255x,plane_cat,List.length_append,t253xl,t254xl,t253x0,t253x1,t253x2,t254x0,t254x1,t254x2] <;> decide
private theorem t255x1 : plane 1 t255x = 0x445145110111 := by simp only [t255x,plane_cat,List.length_append,t253xl,t254xl,t253x0,t253x1,t253x2,t254x0,t254x1,t254x2] <;> decide
private theorem t255x2 : plane 2 t255x = 0x1000 := by simp only [t255x,plane_cat,List.length_append,t253xl,t254xl,t253x0,t253x1,t253x2,t254x0,t254x1,t254x2] <;> decide
private def t256x : List ℕ := [2, 0, 3, 0, 1, 0, 3, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4]
private theorem t256xl : t256x.length = 25 := by decide
private theorem t256x0 : plane 0 t256x = 0x454454 := by decide
private theorem t256x1 : plane 1 t256x = 0x111045 := by decide
private theorem t256x2 : plane 2 t256x = 0x1000100 := by decide
private def t257x : List ℕ := [0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0]
private theorem t257xl : t257x.length = 25 := by decide
private theorem t257x0 : plane 0 t257x = 0x22a2a2 := by decide
private theorem t257x1 : plane 1 t257x = 0x8a2888 := by decide
private theorem t257x2 : plane 2 t257x = 0x0 := by decide
private def t258x : List ℕ := t256x ++ t257x
private theorem t258xl : t258x.length = 50 := by simp only [t258x,plane_cat,List.length_append,t256xl,t257xl,t256x0,t256x1,t256x2,t257x0,t257x1,t257x2] <;> decide
private theorem t258x0 : plane 0 t258x = 0x454544454454 := by simp only [t258x,plane_cat,List.length_append,t256xl,t257xl,t256x0,t256x1,t256x2,t257x0,t257x1,t257x2] <;> decide
private theorem t258x1 : plane 1 t258x = 0x1145110111045 := by simp only [t258x,plane_cat,List.length_append,t256xl,t257xl,t256x0,t256x1,t256x2,t257x0,t257x1,t257x2] <;> decide
private theorem t258x2 : plane 2 t258x = 0x1000100 := by simp only [t258x,plane_cat,List.length_append,t256xl,t257xl,t256x0,t256x1,t256x2,t257x0,t257x1,t257x2] <;> decide
private def t259x : List ℕ := t255x ++ t258x
private theorem t259xl : t259x.length = 100 := by simp only [t259x,plane_cat,List.length_append,t255xl,t258xl,t255x0,t255x1,t255x2,t258x0,t258x1,t258x2] <;> decide
private theorem t259x0 : plane 0 t259x = 0x1151511151151514454544454 := by simp only [t259x,plane_cat,List.length_append,t255xl,t258xl,t255x0,t255x1,t255x2,t258x0,t258x1,t258x2] <;> decide
private theorem t259x1 : plane 1 t259x = 0x4514440444114445145110111 := by simp only [t259x,plane_cat,List.length_append,t255xl,t258xl,t255x0,t255x1,t255x2,t258x0,t258x1,t258x2] <;> decide
private theorem t259x2 : plane 2 t259x = 0x4000400000000001000 := by simp only [t259x,plane_cat,List.length_append,t255xl,t258xl,t255x0,t255x1,t255x2,t258x0,t258x1,t258x2] <;> decide
private def t260x : List ℕ := t252x ++ t259x
private theorem t260xl : t260x.length = 201 := by simp only [t260x,plane_cat,List.length_append,t252xl,t259xl,t252x0,t252x1,t252x2,t259x0,t259x1,t259x2] <;> decide
private theorem t260x0 : plane 0 t260x = 0x22a2a222a22a2a288a8a888a8822a2a288a8a888a882a288a8 := by simp only [t260x,plane_cat,List.length_append,t252xl,t259xl,t252x0,t252x1,t252x2,t259x0,t259x1,t259x2] <;> decide
private theorem t260x1 : plane 1 t260x = 0x8a2888088822888a28a22022208a2888a28a2202220888a28a := by simp only [t260x,plane_cat,List.length_append,t252xl,t259xl,t252x0,t252x1,t252x2,t259x0,t259x1,t259x2] <;> decide
private theorem t260x2 : plane 2 t260x = 0x80008000000000020002000000000000200020000000 := by simp only [t260x,plane_cat,List.length_append,t252xl,t259xl,t252x0,t252x1,t252x2,t259x0,t259x1,t259x2] <;> decide
private def t261x : List ℕ := t246x ++ t260x
private theorem t261xl : t261x.length = 403 := by simp only [t261x,plane_cat,List.length_append,t246xl,t260xl,t246x0,t246x1,t246x2,t260x0,t260x1,t260x2] <;> decide
private theorem t261x0 : plane 0 t261x = 0x8a8a888a88a8a8a22a2a222a208a8a8a22a2a222a20a8a22a2a288a2a2a2a288a8a888a8822a2a288a8a888a88a8a8a22a2a := by simp only [t261x,plane_cat,List.length_append,t246xl,t260xl,t246x0,t246x1,t246x2,t260x0,t260x1,t260x2] <;> decide
private theorem t261x1 : plane 1 t261x = 0x228a22022208a2228a28880888228a2228a2888088822228a2888a2888a2888a28a22022208a2888a28a22022208a2228a288 := by simp only [t261x,plane_cat,List.length_append,t246xl,t260xl,t246x0,t246x1,t246x2,t260x0,t260x1,t260x2] <;> decide
private theorem t261x2 : plane 2 t261x = 0x20002000000000008000800000000000080008000000000000000000000000020002000000000000200020000000000 := by simp only [t261x,plane_cat,List.length_append,t246xl,t260xl,t246x0,t246x1,t246x2,t260x0,t260x1,t260x2] <;> decide
private def t262x : List ℕ := [3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0]
private theorem t262xl : t262x.length = 26 := by decide
private theorem t262x0 : plane 0 t262x = 0x1114545 := by decide
private theorem t262x1 : plane 1 t262x = 0x405111 := by decide
private theorem t262x2 : plane 2 t262x = 0x40000 := by decide
private def t263x : List ℕ := [3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 4, 0, 1, 0, 2]
private theorem t263xl : t263x.length = 25 := by decide
private theorem t263x0 : plane 0 t263x = 0x454445 := by decide
private theorem t263x1 : plane 1 t263x = 0x1011011 := by decide
private theorem t263x2 : plane 2 t263x = 0x100100 := by decide
private def t264x : List ℕ := t262x ++ t263x
private theorem t264xl : t264x.length = 51 := by simp only [t264x,plane_cat,List.length_append,t262xl,t263xl,t262x0,t262x1,t262x2,t263x0,t263x1,t263x2] <;> decide
private theorem t264x0 : plane 0 t264x = 0x1151115114545 := by simp only [t264x,plane_cat,List.length_append,t262xl,t263xl,t262x0,t262x1,t262x2,t263x0,t263x1,t263x2] <;> decide
private theorem t264x1 : plane 1 t264x = 0x4044044405111 := by simp only [t264x,plane_cat,List.length_append,t262xl,t263xl,t262x0,t262x1,t262x2,t263x0,t263x1,t263x2] <;> decide
private theorem t264x2 : plane 2 t264x = 0x400400040000 := by simp only [t264x,plane_cat,List.length_append,t262xl,t263xl,t262x0,t262x1,t262x2,t263x0,t263x1,t263x2] <;> decide
private def t265x : List ℕ := [0, 1, 0, 4, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 4, 0, 1, 0, 2, 0]
private theorem t265xl : t265x.length = 25 := by decide
private theorem t265x0 : plane 0 t265x = 0x22a2a2 := by decide
private theorem t265x1 : plane 1 t265x = 0x808880 := by decide
private theorem t265x2 : plane 2 t265x = 0x80008 := by decide
private def t266x : List ℕ := [1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 4, 0, 1]
private theorem t266xl : t266x.length = 25 := by decide
private theorem t266x0 : plane 0 t266x = 0x1151115 := by decide
private theorem t266x1 : plane 1 t266x = 0x44044 := by decide
private theorem t266x2 : plane 2 t266x = 0x400400 := by decide
private def t267x : List ℕ := t265x ++ t266x
private theorem t267xl : t267x.length = 50 := by simp only [t267x,plane_cat,List.length_append,t265xl,t266xl,t265x0,t265x1,t265x2,t266x0,t266x1,t266x2] <;> decide
private theorem t267x0 : plane 0 t267x = 0x22a222a22a2a2 := by simp only [t267x,plane_cat,List.length_append,t265xl,t266xl,t265x0,t265x1,t265x2,t266x0,t266x1,t266x2] <;> decide
private theorem t267x1 : plane 1 t267x = 0x88088808880 := by simp only [t267x,plane_cat,List.length_append,t265xl,t266xl,t265x0,t265x1,t265x2,t266x0,t266x1,t266x2] <;> decide
private theorem t267x2 : plane 2 t267x = 0x800800080008 := by simp only [t267x,plane_cat,List.length_append,t265xl,t266xl,t265x0,t265x1,t265x2,t266x0,t266x1,t266x2] <;> decide
private def t268x : List ℕ := t264x ++ t267x
private theorem t268xl : t268x.length = 101 := by simp only [t268x,plane_cat,List.length_append,t264xl,t267xl,t264x0,t264x1,t264x2,t267x0,t267x1,t267x2] <;> decide
private theorem t268x0 : plane 0 t268x = 0x11511151151511151115114545 := by simp only [t268x,plane_cat,List.length_append,t264xl,t267xl,t264x0,t264x1,t264x2,t267x0,t267x1,t267x2] <;> decide
private theorem t268x1 : plane 1 t268x = 0x440444044404044044405111 := by simp only [t268x,plane_cat,List.length_append,t264xl,t267xl,t264x0,t264x1,t264x2,t267x0,t267x1,t267x2] <;> decide
private theorem t268x2 : plane 2 t268x = 0x4004000400040400400040000 := by simp only [t268x,plane_cat,List.length_append,t264xl,t267xl,t264x0,t264x1,t264x2,t267x0,t267x1,t267x2] <;> decide
private def t269x : List ℕ := [0, 2, 0, 1, 0, 4, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2]
private theorem t269xl : t269x.length = 26 := by decide
private theorem t269x0 : plane 0 t269x = 0x8a8a88 := by decide
private theorem t269x1 : plane 1 t269x = 0x228a202 := by decide
private theorem t269x2 : plane 2 t269x = 0x20 := by decide
private def t270x : List ℕ := t269x ++ t172x
private theorem t270xl : t270x.length = 51 := by simp only [t270x,plane_cat,List.length_append,t269xl,t172xl,t269x0,t269x1,t269x2,t172x0,t172x1,t172x2] <;> decide
private theorem t270x0 : plane 0 t270x = 0x22a2a288a8a88 := by simp only [t270x,plane_cat,List.length_append,t269xl,t172xl,t269x0,t269x1,t269x2,t172x0,t172x1,t172x2] <;> decide
private theorem t270x1 : plane 1 t270x = 0xa2888a28a202 := by simp only [t270x,plane_cat,List.length_append,t269xl,t172xl,t269x0,t269x1,t269x2,t172x0,t172x1,t172x2] <;> decide
private theorem t270x2 : plane 2 t270x = 0x20 := by simp only [t270x,plane_cat,List.length_append,t269xl,t172xl,t269x0,t269x1,t269x2,t172x0,t172x1,t172x2] <;> decide
private def t271x : List ℕ := t270x ++ t258x
private theorem t271xl : t271x.length = 101 := by simp only [t271x,plane_cat,List.length_append,t270xl,t258xl,t270x0,t270x1,t270x2,t258x0,t258x1,t258x2] <;> decide
private theorem t271x0 : plane 0 t271x = 0x22a2a222a22a22a2a288a8a88 := by simp only [t271x,plane_cat,List.length_append,t270xl,t258xl,t270x0,t270x1,t270x2,t258x0,t258x1,t258x2] <;> decide
private theorem t271x1 : plane 1 t271x = 0x8a28880888228a2888a28a202 := by simp only [t271x,plane_cat,List.length_append,t270xl,t258xl,t270x0,t270x1,t270x2,t258x0,t258x1,t258x2] <;> decide
private theorem t271x2 : plane 2 t271x = 0x8000800000000000020 := by simp only [t271x,plane_cat,List.length_append,t270xl,t258xl,t270x0,t270x1,t270x2,t258x0,t258x1,t258x2] <;> decide
private def t272x : List ℕ := t268x ++ t271x
private theorem t272xl : t272x.length = 202 := by simp only [t272x,plane_cat,List.length_append,t268xl,t271xl,t268x0,t268x1,t268x2,t271x0,t271x1,t271x2] <;> decide
private theorem t272x0 : plane 0 t272x = 0x45454445445445454511515111511151151511151115114545 := by simp only [t272x,plane_cat,List.length_append,t268xl,t271xl,t268x0,t268x1,t268x2,t271x0,t271x1,t271x2] <;> decide
private theorem t272x1 : plane 1 t272x = 0x114511011104514511145144040440444044404044044405111 := by simp only [t272x,plane_cat,List.length_append,t268xl,t271xl,t268x0,t268x1,t268x2,t271x0,t271x1,t271x2] <;> decide
private theorem t272x2 : plane 2 t272x = 0x100010000000000000404004000400040400400040000 := by simp only [t272x,plane_cat,List.length_append,t268xl,t271xl,t268x0,t268x1,t268x2,t271x0,t271x1,t271x2] <;> decide
private def t273x : List ℕ := [4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3]
private theorem t273xl : t273x.length = 25 := by decide
private theorem t273x0 : plane 0 t273x = 0x1444544 := by decide
private theorem t273x1 : plane 1 t273x = 0x1101110 := by decide
private theorem t273x2 : plane 2 t273x = 0x10001 := by decide
private def t274x : List ℕ := t122x ++ t273x
private theorem t274xl : t274x.length = 51 := by simp only [t274x,plane_cat,List.length_append,t122xl,t273xl,t122x0,t122x1,t122x2,t273x0,t273x1,t273x2] <;> decide
private theorem t274x0 : plane 0 t274x = 0x5111510454545 := by simp only [t274x,plane_cat,List.length_append,t122xl,t273xl,t122x0,t122x1,t122x2,t273x0,t273x1,t273x2] <;> decide
private theorem t274x1 : plane 1 t274x = 0x4404441145111 := by simp only [t274x,plane_cat,List.length_append,t122xl,t273xl,t122x0,t122x1,t122x2,t273x0,t273x1,t273x2] <;> decide
private theorem t274x2 : plane 2 t274x = 0x40004000000 := by simp only [t274x,plane_cat,List.length_append,t122xl,t273xl,t122x0,t122x1,t122x2,t273x0,t273x1,t273x2] <;> decide
private def t275x : List ℕ := [0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0]
private theorem t275xl : t275x.length = 25 := by decide
private theorem t275x0 : plane 0 t275x = 0x8a22a2 := by decide
private theorem t275x1 : plane 1 t275x = 0x228a28 := by decide
private theorem t275x2 : plane 2 t275x = 0x0 := by decide
private def t276x : List ℕ := [3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3]
private theorem t276xl : t276x.length = 25 := by decide
private theorem t276x0 : plane 0 t276x = 0x1454545 := by decide
private theorem t276x1 : plane 1 t276x = 0x1111451 := by decide
private theorem t276x2 : plane 2 t276x = 0x0 := by decide
private def t277x : List ℕ := t275x ++ t276x
private theorem t277xl : t277x.length = 50 := by simp only [t277x,plane_cat,List.length_append,t275xl,t276xl,t275x0,t275x1,t275x2,t276x0,t276x1,t276x2] <;> decide
private theorem t277x0 : plane 0 t277x = 0x28a8a8a8a22a2 := by simp only [t277x,plane_cat,List.length_append,t275xl,t276xl,t275x0,t275x1,t275x2,t276x0,t276x1,t276x2] <;> decide
private theorem t277x1 : plane 1 t277x = 0x22228a2228a28 := by simp only [t277x,plane_cat,List.length_append,t275xl,t276xl,t275x0,t275x1,t275x2,t276x0,t276x1,t276x2] <;> decide
private theorem t277x2 : plane 2 t277x = 0x0 := by simp only [t277x,plane_cat,List.length_append,t275xl,t276xl,t275x0,t275x1,t275x2,t276x0,t276x1,t276x2] <;> decide
private def t278x : List ℕ := t274x ++ t277x
private theorem t278xl : t278x.length = 101 := by simp only [t278x,plane_cat,List.length_append,t274xl,t277xl,t274x0,t274x1,t274x2,t277x0,t277x1,t277x2] <;> decide
private theorem t278x0 : plane 0 t278x = 0x14545454511515111510454545 := by simp only [t278x,plane_cat,List.length_append,t274xl,t277xl,t274x0,t274x1,t274x2,t277x0,t277x1,t277x2] <;> decide
private theorem t278x1 : plane 1 t278x = 0x11114511145144404441145111 := by simp only [t278x,plane_cat,List.length_append,t274xl,t277xl,t274x0,t274x1,t274x2,t277x0,t277x1,t277x2] <;> decide
private theorem t278x2 : plane 2 t278x = 0x40004000000 := by simp only [t278x,plane_cat,List.length_append,t274xl,t277xl,t274x0,t274x1,t274x2,t277x0,t277x1,t277x2] <;> decide
private def t279x : List ℕ := [3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 4, 0, 1]
private theorem t279xl : t279x.length = 25 := by decide
private theorem t279x0 : plane 0 t279x = 0x1054511 := by decide
private theorem t279x1 : plane 1 t279x = 0x111145 := by decide
private theorem t279x2 : plane 2 t279x = 0x400000 := by decide
private def t280x : List ℕ := t192x ++ t279x
private theorem t280xl : t280x.length = 50 := by simp only [t280x,plane_cat,List.length_append,t192xl,t279xl,t192x0,t192x1,t192x2,t279x0,t279x1,t279x2] <;> decide
private theorem t280x0 : plane 0 t280x = 0x20a8a22a2a288 := by simp only [t280x,plane_cat,List.length_append,t192xl,t279xl,t192x0,t192x1,t192x2,t279x0,t279x1,t279x2] <;> decide
private theorem t280x1 : plane 1 t280x = 0x22228a2888a2 := by simp only [t280x,plane_cat,List.length_append,t192xl,t279xl,t192x0,t192x1,t192x2,t279x0,t279x1,t279x2] <;> decide
private theorem t280x2 : plane 2 t280x = 0x800000000000 := by simp only [t280x,plane_cat,List.length_append,t192xl,t279xl,t192x0,t192x1,t192x2,t279x0,t279x1,t279x2] <;> decide
private def t281x : List ℕ := [0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0]
private theorem t281xl : t281x.length = 25 := by decide
private theorem t281x0 : plane 0 t281x = 0xa888a8 := by decide
private theorem t281x1 : plane 1 t281x = 0x220222 := by decide
private theorem t281x2 : plane 2 t281x = 0x2000 := by decide
private def t282x : List ℕ := [2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1]
private theorem t282xl : t282x.length = 25 := by decide
private theorem t282x0 : plane 0 t282x = 0x1514454 := by decide
private theorem t282x1 : plane 1 t282x = 0x445145 := by decide
private theorem t282x2 : plane 2 t282x = 0x0 := by decide
private def t283x : List ℕ := t281x ++ t282x
private theorem t283xl : t283x.length = 50 := by simp only [t283x,plane_cat,List.length_append,t281xl,t282xl,t281x0,t281x1,t281x2,t282x0,t282x1,t282x2] <;> decide
private theorem t283x0 : plane 0 t283x = 0x2a288a8a888a8 := by simp only [t283x,plane_cat,List.length_append,t281xl,t282xl,t281x0,t281x1,t281x2,t282x0,t282x1,t282x2] <;> decide
private theorem t283x1 : plane 1 t283x = 0x88a28a220222 := by simp only [t283x,plane_cat,List.length_append,t281xl,t282xl,t281x0,t281x1,t281x2,t282x0,t282x1,t282x2] <;> decide
private theorem t283x2 : plane 2 t283x = 0x2000 := by simp only [t283x,plane_cat,List.length_append,t281xl,t282xl,t281x0,t281x1,t281x2,t282x0,t282x1,t282x2] <;> decide
private def t284x : List ℕ := t280x ++ t283x
private theorem t284xl : t284x.length = 100 := by simp only [t284x,plane_cat,List.length_append,t280xl,t283xl,t280x0,t280x1,t280x2,t283x0,t283x1,t283x2] <;> decide
private theorem t284x0 : plane 0 t284x = 0xa8a22a2a222a20a8a22a2a288 := by simp only [t284x,plane_cat,List.length_append,t280xl,t283xl,t280x0,t280x1,t280x2,t283x0,t283x1,t283x2] <;> decide
private theorem t284x1 : plane 1 t284x = 0x2228a2888088822228a2888a2 := by simp only [t284x,plane_cat,List.length_append,t280xl,t283xl,t280x0,t280x1,t280x2,t283x0,t283x1,t283x2] <;> decide
private theorem t284x2 : plane 2 t284x = 0x8000800000000000 := by simp only [t284x,plane_cat,List.length_append,t280xl,t283xl,t280x0,t280x1,t280x2,t283x0,t283x1,t283x2] <;> decide
private def t285x : List ℕ := t278x ++ t284x
private theorem t285xl : t285x.length = 201 := by simp only [t285x,plane_cat,List.length_append,t278xl,t284xl,t278x0,t278x1,t278x2,t284x0,t284x1,t284x2] <;> decide
private theorem t285x0 : plane 0 t285x = 0x151445454445441514454545114545454511515111510454545 := by simp only [t285x,plane_cat,List.length_append,t278xl,t284xl,t278x0,t278x1,t278x2,t284x0,t284x1,t284x2] <;> decide
private theorem t285x1 : plane 1 t285x = 0x44514511011104445145111451114511145144404441145111 := by simp only [t285x,plane_cat,List.length_append,t278xl,t284xl,t278x0,t278x1,t278x2,t284x0,t284x1,t284x2] <;> decide
private theorem t285x2 : plane 2 t285x = 0x100010000000000000000000000000040004000000 := by simp only [t285x,plane_cat,List.length_append,t278xl,t284xl,t278x0,t278x1,t278x2,t284x0,t284x1,t284x2] <;> decide
private def t286x : List ℕ := t272x ++ t285x
private theorem t286xl : t286x.length = 403 := by simp only [t286x,plane_cat,List.length_append,t272xl,t285xl,t272x0,t272x1,t272x2,t285x0,t285x1,t285x2] <;> decide
private theorem t286x0 : plane 0 t286x = 0x54511515111510545115151445151515144545444544115151445454445445445454511515111511151151511151115114545 := by simp only [t286x,plane_cat,List.length_append,t272xl,t285xl,t272x0,t272x1,t272x2,t285x0,t285x1,t285x2] <;> decide
private theorem t286x1 : plane 1 t286x = 0x11145144404441111451444514445144451451101110451444514511011104514511145144040440444044404044044405111 := by simp only [t286x,plane_cat,List.length_append,t272xl,t285xl,t272x0,t272x1,t272x2,t285x0,t285x1,t285x2] <;> decide
private theorem t286x2 : plane 2 t286x = 0x40004000000000000000000000000010001000000000000100010000000000000404004000400040400400040000 := by simp only [t286x,plane_cat,List.length_append,t272xl,t285xl,t272x0,t272x1,t272x2,t285x0,t285x1,t285x2] <;> decide
private def t287x : List ℕ := t261x ++ t286x
private theorem t287xl : t287x.length = 806 := by simp only [t287x,plane_cat,List.length_append,t261xl,t286xl,t261x0,t261x1,t261x2,t286x0,t286x1,t286x2] <;> decide
private theorem t287x0 : plane 0 t287x = 0x2a288a8a888a882a288a8a8a228a8a8a8a22a2a222a208a8a8a22a2a222a22a22a2a288a8a888a888a88a8a888a888a88a2a288a8a888a88a8a8a22a2a222a208a8a8a22a2a222a20a8a22a2a288a2a2a2a288a8a888a8822a2a288a8a888a88a8a8a22a2a := by simp only [t287x,plane_cat,List.length_append,t261xl,t286xl,t261x0,t261x1,t261x2,t286x0,t286x1,t286x2] <;> decide
private theorem t287x1 : plane 1 t287x = 0x88a28a2202220888a28a2228a2228a2228a28880888228a2228a28880888228a2888a28a2020220222022202022022202888a28a22022208a2228a28880888228a2228a2888088822228a2888a2888a2888a28a22022208a2888a28a22022208a2228a288 := by simp only [t287x,plane_cat,List.length_append,t261xl,t286xl,t261x0,t261x1,t261x2,t286x0,t286x1,t286x2] <;> decide
private theorem t287x2 : plane 2 t287x = 0x2000200000000000000000000000000800080000000000008000800000000000020200200020002020020002000000000020002000000000008000800000000000080008000000000000000000000000020002000000000000200020000000000 := by simp only [t287x,plane_cat,List.length_append,t261xl,t286xl,t261x0,t261x1,t261x2,t286x0,t286x1,t286x2] <;> decide
private def t288x : List ℕ := [0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1]
private theorem t288xl : t288x.length = 26 := by decide
private theorem t288x0 : plane 0 t288x = 0x2a208a8 := by decide
private theorem t288x1 : plane 1 t288x = 0x88228a := by decide
private theorem t288x2 : plane 2 t288x = 0x8000 := by decide
private def t289x : List ℕ := [0, 2, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0]
private theorem t289xl : t289x.length = 25 := by decide
private theorem t289x0 : plane 0 t289x = 0xa8a888 := by decide
private theorem t289x1 : plane 1 t289x = 0x8a2202 := by decide
private theorem t289x2 : plane 2 t289x = 0x20 := by decide
private def t290x : List ℕ := t288x ++ t289x
private theorem t290xl : t290x.length = 51 := by simp only [t290x,plane_cat,List.length_append,t288xl,t289xl,t288x0,t288x1,t288x2,t289x0,t289x1,t289x2] <;> decide
private theorem t290x0 : plane 0 t290x = 0x2a2a222a208a8 := by simp only [t290x,plane_cat,List.length_append,t288xl,t289xl,t288x0,t288x1,t288x2,t289x0,t289x1,t289x2] <;> decide
private theorem t290x1 : plane 1 t290x = 0x228880888228a := by simp only [t290x,plane_cat,List.length_append,t288xl,t289xl,t288x0,t288x1,t288x2,t289x0,t289x1,t289x2] <;> decide
private theorem t290x2 : plane 2 t290x = 0x80008000 := by simp only [t290x,plane_cat,List.length_append,t288xl,t289xl,t288x0,t288x1,t288x2,t289x0,t289x1,t289x2] <;> decide
private def t291x : List ℕ := [0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0]
private theorem t291xl : t291x.length = 25 := by decide
private theorem t291x0 : plane 0 t291x = 0x888a88 := by decide
private theorem t291x1 : plane 1 t291x = 0x202220 := by decide
private theorem t291x2 : plane 2 t291x = 0x20002 := by decide
private def t292x : List ℕ := t54x ++ t291x
private theorem t292xl : t292x.length = 50 := by simp only [t292x,plane_cat,List.length_append,t54xl,t291xl,t54x0,t54x1,t54x2,t291x0,t291x1,t291x2] <;> decide
private theorem t292x0 : plane 0 t292x = 0x1111511515144 := by simp only [t292x,plane_cat,List.length_append,t54xl,t291xl,t54x0,t54x1,t54x2,t291x0,t291x1,t291x2] <;> decide
private theorem t292x1 : plane 1 t292x = 0x404441144451 := by simp only [t292x,plane_cat,List.length_append,t54xl,t291xl,t54x0,t54x1,t54x2,t291x0,t291x1,t291x2] <;> decide
private theorem t292x2 : plane 2 t292x = 0x40004000000 := by simp only [t292x,plane_cat,List.length_append,t54xl,t291xl,t54x0,t54x1,t54x2,t291x0,t291x1,t291x2] <;> decide
private def t293x : List ℕ := t290x ++ t292x
private theorem t293xl : t293x.length = 101 := by simp only [t293x,plane_cat,List.length_append,t290xl,t292xl,t290x0,t290x1,t290x2,t292x0,t292x1,t292x2] <;> decide
private theorem t293x0 : plane 0 t293x = 0x888a88a8a8a22a2a222a208a8 := by simp only [t293x,plane_cat,List.length_append,t290xl,t292xl,t290x0,t290x1,t290x2,t292x0,t292x1,t292x2] <;> decide
private theorem t293x1 : plane 1 t293x = 0x2022208a2228a28880888228a := by simp only [t293x,plane_cat,List.length_append,t290xl,t292xl,t290x0,t290x1,t290x2,t292x0,t292x1,t292x2] <;> decide
private theorem t293x2 : plane 2 t293x = 0x200020000000000080008000 := by simp only [t293x,plane_cat,List.length_append,t290xl,t292xl,t290x0,t290x1,t290x2,t292x0,t292x1,t292x2] <;> decide
private def t294x : List ℕ := [3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0]
private theorem t294xl : t294x.length = 26 := by decide
private theorem t294x0 : plane 0 t294x = 0x1144545 := by decide
private theorem t294x1 : plane 1 t294x = 0x451451 := by decide
private theorem t294x2 : plane 2 t294x = 0x0 := by decide
private def t295x : List ℕ := [3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1]
private theorem t295xl : t295x.length = 25 := by decide
private theorem t295x0 : plane 0 t295x = 0x1151145 := by decide
private theorem t295x1 : plane 1 t295x = 0x444051 := by decide
private theorem t295x2 : plane 2 t295x = 0x400 := by decide
private def t296x : List ℕ := t294x ++ t295x
private theorem t296xl : t296x.length = 51 := by simp only [t296x,plane_cat,List.length_append,t294xl,t295xl,t294x0,t294x1,t294x2,t295x0,t295x1,t295x2] <;> decide
private theorem t296x0 : plane 0 t296x = 0x4544515144545 := by simp only [t296x,plane_cat,List.length_append,t294xl,t295xl,t294x0,t294x1,t294x2,t295x0,t295x1,t295x2] <;> decide
private theorem t296x1 : plane 1 t296x = 0x1110144451451 := by simp only [t296x,plane_cat,List.length_append,t294xl,t295xl,t294x0,t294x1,t294x2,t295x0,t295x1,t295x2] <;> decide
private theorem t296x2 : plane 2 t296x = 0x1000000000 := by simp only [t296x,plane_cat,List.length_append,t294xl,t295xl,t294x0,t294x1,t294x2,t295x0,t295x1,t295x2] <;> decide
private def t297x : List ℕ := [0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0]
private theorem t297xl : t297x.length = 25 := by decide
private theorem t297x0 : plane 0 t297x = 0x888a88 := by decide
private theorem t297x1 : plane 1 t297x = 0x20220 := by decide
private theorem t297x2 : plane 2 t297x = 0x202002 := by decide
private def t298x : List ℕ := [3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2]
private theorem t298xl : t298x.length = 25 := by decide
private theorem t298x0 : plane 0 t298x = 0x544545 := by decide
private theorem t298x1 : plane 1 t298x = 0x1110111 := by decide
private theorem t298x2 : plane 2 t298x = 0x1000 := by decide
private def t299x : List ℕ := t297x ++ t298x
private theorem t299xl : t299x.length = 50 := by simp only [t299x,plane_cat,List.length_append,t297xl,t298xl,t297x0,t297x1,t297x2,t298x0,t298x1,t298x2] <;> decide
private theorem t299x0 : plane 0 t299x = 0xa88a8a888a88 := by simp only [t299x,plane_cat,List.length_append,t297xl,t298xl,t297x0,t297x1,t297x2,t298x0,t298x1,t298x2] <;> decide
private theorem t299x1 : plane 1 t299x = 0x2220222020220 := by simp only [t299x,plane_cat,List.length_append,t297xl,t298xl,t297x0,t297x1,t297x2,t298x0,t298x1,t298x2] <;> decide
private theorem t299x2 : plane 2 t299x = 0x2000202002 := by simp only [t299x,plane_cat,List.length_append,t297xl,t298xl,t297x0,t297x1,t297x2,t298x0,t298x1,t298x2] <;> decide
private def t300x : List ℕ := t296x ++ t299x
private theorem t300xl : t300x.length = 101 := by simp only [t300x,plane_cat,List.length_append,t296xl,t299xl,t296x0,t296x1,t296x2,t299x0,t299x1,t299x2] <;> decide
private theorem t300x0 : plane 0 t300x = 0x5445454445444544515144545 := by simp only [t300x,plane_cat,List.length_append,t296xl,t299xl,t296x0,t296x1,t296x2,t299x0,t299x1,t299x2] <;> decide
private theorem t300x1 : plane 1 t300x = 0x11101110101101110144451451 := by simp only [t300x,plane_cat,List.length_append,t296xl,t299xl,t296x0,t296x1,t296x2,t299x0,t299x1,t299x2] <;> decide
private theorem t300x2 : plane 2 t300x = 0x10001010010001000000000 := by simp only [t300x,plane_cat,List.length_append,t296xl,t299xl,t296x0,t296x1,t296x2,t299x0,t299x1,t299x2] <;> decide
private def t301x : List ℕ := t293x ++ t300x
private theorem t301xl : t301x.length = 202 := by simp only [t301x,plane_cat,List.length_append,t293xl,t300xl,t293x0,t293x1,t293x2,t300x0,t300x1,t300x2] <;> decide
private theorem t301x0 : plane 0 t301x = 0xa88a8a888a888a88a2a288a8a888a88a8a8a22a2a222a208a8 := by simp only [t301x,plane_cat,List.length_append,t293xl,t300xl,t293x0,t293x1,t293x2,t300x0,t300x1,t300x2] <;> decide
private theorem t301x1 : plane 1 t301x = 0x222022202022022202888a28a22022208a2228a28880888228a := by simp only [t301x,plane_cat,List.length_append,t293xl,t300xl,t293x0,t293x1,t293x2,t300x0,t300x1,t300x2] <;> decide
private theorem t301x2 : plane 2 t301x = 0x200020200200020000000000200020000000000080008000 := by simp only [t301x,plane_cat,List.length_append,t293xl,t300xl,t293x0,t293x1,t293x2,t300x0,t300x1,t300x2] <;> decide
private def t302x : List ℕ := [0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1]
private theorem t302xl : t302x.length = 26 := by decide
private theorem t302x0 : plane 0 t302x = 0x2222a22 := by decide
private theorem t302x1 : plane 1 t302x = 0x80880 := by decide
private theorem t302x2 : plane 2 t302x = 0x808008 := by decide
private def t303x : List ℕ := t302x ++ t16x
private theorem t303xl : t303x.length = 51 := by simp only [t303x,plane_cat,List.length_append,t302xl,t16xl,t302x0,t302x1,t302x2,t16x0,t16x1,t16x2] <;> decide
private theorem t303x0 : plane 0 t303x = 0xa22a2a222a22 := by simp only [t303x,plane_cat,List.length_append,t302xl,t16xl,t302x0,t302x1,t302x2,t16x0,t16x1,t16x2] <;> decide
private theorem t303x1 : plane 1 t303x = 0x228a288080880 := by simp only [t303x,plane_cat,List.length_append,t302xl,t16xl,t302x0,t302x1,t302x2,t16x0,t16x1,t16x2] <;> decide
private theorem t303x2 : plane 2 t303x = 0x808008 := by simp only [t303x,plane_cat,List.length_append,t302xl,t16xl,t302x0,t302x1,t302x2,t16x0,t16x1,t16x2] <;> decide
private def t304x : List ℕ := [1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1]
private theorem t304xl : t304x.length = 25 := by decide
private theorem t304x0 : plane 0 t304x = 0x1511515 := by decide
private theorem t304x1 : plane 1 t304x = 0x441144 := by decide
private theorem t304x2 : plane 2 t304x = 0x4000 := by decide
private def t305x : List ℕ := t304x ++ t289x
private theorem t305xl : t305x.length = 50 := by simp only [t305x,plane_cat,List.length_append,t304xl,t289xl,t304x0,t304x1,t304x2,t289x0,t289x1,t289x2] <;> decide
private theorem t305x0 : plane 0 t305x = 0x1515111511515 := by simp only [t305x,plane_cat,List.length_append,t304xl,t289xl,t304x0,t304x1,t304x2,t289x0,t289x1,t289x2] <;> decide
private theorem t305x1 : plane 1 t305x = 0x1144404441144 := by simp only [t305x,plane_cat,List.length_append,t304xl,t289xl,t304x0,t304x1,t304x2,t289x0,t289x1,t289x2] <;> decide
private theorem t305x2 : plane 2 t305x = 0x40004000 := by simp only [t305x,plane_cat,List.length_append,t304xl,t289xl,t304x0,t304x1,t304x2,t289x0,t289x1,t289x2] <;> decide
private def t306x : List ℕ := t303x ++ t305x
private theorem t306xl : t306x.length = 101 := by simp only [t306x,plane_cat,List.length_append,t303xl,t305xl,t303x0,t303x1,t303x2,t305x0,t305x1,t305x2] <;> decide
private theorem t306x0 : plane 0 t306x = 0xa8a888a88a8a8a22a2a222a22 := by simp only [t306x,plane_cat,List.length_append,t303xl,t305xl,t303x0,t303x1,t303x2,t305x0,t305x1,t305x2] <;> decide
private theorem t306x1 : plane 1 t306x = 0x8a22022208a2228a288080880 := by simp only [t306x,plane_cat,List.length_append,t303xl,t305xl,t303x0,t303x1,t303x2,t305x0,t305x1,t305x2] <;> decide
private theorem t306x2 : plane 2 t306x = 0x200020000000000808008 := by simp only [t306x,plane_cat,List.length_append,t303xl,t305xl,t303x0,t303x1,t303x2,t305x0,t305x1,t305x2] <;> decide
private def t307x : List ℕ := [0, 2, 0, 1, 0, 2, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0]
private theorem t307xl : t307x.length = 25 := by decide
private theorem t307x0 : plane 0 t307x = 0x22a208 := by decide
private theorem t307x1 : plane 1 t307x = 0x88822 := by decide
private theorem t307x2 : plane 2 t307x = 0x800080 := by decide
private def t308x : List ℕ := t54x ++ t307x
private theorem t308xl : t308x.length = 50 := by simp only [t308x,plane_cat,List.length_append,t54xl,t307xl,t54x0,t54x1,t54x2,t307x0,t307x1,t307x2] <;> decide
private theorem t308x0 : plane 0 t308x = 0x454411515144 := by simp only [t308x,plane_cat,List.length_append,t54xl,t307xl,t54x0,t54x1,t54x2,t307x0,t307x1,t307x2] <;> decide
private theorem t308x1 : plane 1 t308x = 0x111045144451 := by simp only [t308x,plane_cat,List.length_append,t54xl,t307xl,t54x0,t54x1,t54x2,t307x0,t307x1,t307x2] <;> decide
private theorem t308x2 : plane 2 t308x = 0x1000100000000 := by simp only [t308x,plane_cat,List.length_append,t54xl,t307xl,t54x0,t54x1,t54x2,t307x0,t307x1,t307x2] <;> decide
private def t309x : List ℕ := t112x ++ t242x
private theorem t309xl : t309x.length = 50 := by simp only [t309x,plane_cat,List.length_append,t112xl,t242xl,t112x0,t112x1,t112x2,t242x0,t242x1,t242x2] <;> decide
private theorem t309x0 : plane 0 t309x = 0x1454545115151 := by simp only [t309x,plane_cat,List.length_append,t112xl,t242xl,t112x0,t112x1,t112x2,t242x0,t242x1,t242x2] <;> decide
private theorem t309x1 : plane 1 t309x = 0x1145111451444 := by simp only [t309x,plane_cat,List.length_append,t112xl,t242xl,t112x0,t112x1,t112x2,t242x0,t242x1,t242x2] <;> decide
private theorem t309x2 : plane 2 t309x = 0x0 := by simp only [t309x,plane_cat,List.length_append,t112xl,t242xl,t112x0,t112x1,t112x2,t242x0,t242x1,t242x2] <;> decide
private def t310x : List ℕ := t308x ++ t309x
private theorem t310xl : t310x.length = 100 := by simp only [t310x,plane_cat,List.length_append,t308xl,t309xl,t308x0,t308x1,t308x2,t309x0,t309x1,t309x2] <;> decide
private theorem t310x0 : plane 0 t310x = 0x5151514454544454411515144 := by simp only [t310x,plane_cat,List.length_append,t308xl,t309xl,t308x0,t308x1,t308x2,t309x0,t309x1,t309x2] <;> decide
private theorem t310x1 : plane 1 t310x = 0x4514445145110111045144451 := by simp only [t310x,plane_cat,List.length_append,t308xl,t309xl,t308x0,t308x1,t308x2,t309x0,t309x1,t309x2] <;> decide
private theorem t310x2 : plane 2 t310x = 0x1000100000000 := by simp only [t310x,plane_cat,List.length_append,t308xl,t309xl,t308x0,t308x1,t308x2,t309x0,t309x1,t309x2] <;> decide
private def t311x : List ℕ := t306x ++ t310x
private theorem t311xl : t311x.length = 201 := by simp only [t311x,plane_cat,List.length_append,t306xl,t310xl,t306x0,t306x1,t306x2,t310x0,t310x1,t310x2] <;> decide
private theorem t311x0 : plane 0 t311x = 0xa2a2a288a8a888a8822a2a288a8a888a88a8a8a22a2a222a22 := by simp only [t311x,plane_cat,List.length_append,t306xl,t310xl,t306x0,t306x1,t306x2,t310x0,t310x1,t310x2] <;> decide
private theorem t311x1 : plane 1 t311x = 0x8a2888a28a22022208a2888a28a22022208a2228a288080880 := by simp only [t311x,plane_cat,List.length_append,t306xl,t310xl,t306x0,t306x1,t306x2,t310x0,t310x1,t310x2] <;> decide
private theorem t311x2 : plane 2 t311x = 0x20002000000000000200020000000000808008 := by simp only [t311x,plane_cat,List.length_append,t306xl,t310xl,t306x0,t306x1,t306x2,t310x0,t310x1,t310x2] <;> decide
private def t312x : List ℕ := t301x ++ t311x
private theorem t312xl : t312x.length = 403 := by simp only [t312x,plane_cat,List.length_append,t301xl,t311xl,t301x0,t301x1,t301x2,t311x0,t311x1,t311x2] <;> decide
private theorem t312x0 : plane 0 t312x = 0x28a8a8a22a2a222a208a8a8a22a2a222a22a2a288a8a888a888a88a8a888a888a88a2a288a8a888a88a8a8a22a2a222a208a8 := by simp only [t312x,plane_cat,List.length_append,t301xl,t311xl,t301x0,t301x1,t301x2,t311x0,t311x1,t311x2] <;> decide
private theorem t312x1 : plane 1 t312x = 0x228a2228a28880888228a2228a2888088822888a28a2020220222022202022022202888a28a22022208a2228a28880888228a := by simp only [t312x,plane_cat,List.length_append,t301xl,t311xl,t301x0,t301x1,t301x2,t311x0,t311x1,t311x2] <;> decide
private theorem t312x2 : plane 2 t312x = 0x8000800000000000080008000000000202002000200020200200020000000000200020000000000080008000 := by simp only [t312x,plane_cat,List.length_append,t301xl,t311xl,t301x0,t301x1,t301x2,t311x0,t311x1,t311x2] <;> decide
private def t313x : List ℕ := [1, 0, 2, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0]
private theorem t313xl : t313x.length = 26 := by decide
private theorem t313x0 : plane 0 t313x = 0x1514451 := by decide
private theorem t313x1 : plane 1 t313x = 0x445144 := by decide
private theorem t313x2 : plane 2 t313x = 0x0 := by decide
private def t314x : List ℕ := t313x ++ t282x
private theorem t314xl : t314x.length = 51 := by simp only [t314x,plane_cat,List.length_append,t313xl,t282xl,t313x0,t313x1,t313x2,t282x0,t282x1,t282x2] <;> decide
private theorem t314x0 : plane 0 t314x = 0x5451151514451 := by simp only [t314x,plane_cat,List.length_append,t313xl,t282xl,t313x0,t313x1,t313x2,t282x0,t282x1,t282x2] <;> decide
private theorem t314x1 : plane 1 t314x = 0x1114514445144 := by simp only [t314x,plane_cat,List.length_append,t313xl,t282xl,t313x0,t313x1,t313x2,t282x0,t282x1,t282x2] <;> decide
private theorem t314x2 : plane 2 t314x = 0x0 := by simp only [t314x,plane_cat,List.length_append,t313xl,t282xl,t313x0,t313x1,t313x2,t282x0,t282x1,t282x2] <;> decide
private def t315x : List ℕ := t248x ++ t225x
private theorem t315xl : t315x.length = 50 := by simp only [t315x,plane_cat,List.length_append,t248xl,t225xl,t248x0,t248x1,t248x2,t225x0,t225x1,t225x2] <;> decide
private theorem t315x0 : plane 0 t315x = 0xa22a2a222a20 := by simp only [t315x,plane_cat,List.length_append,t248xl,t225xl,t248x0,t248x1,t248x2,t225x0,t225x1,t225x2] <;> decide
private theorem t315x1 : plane 1 t315x = 0x228a288808882 := by simp only [t315x,plane_cat,List.length_append,t248xl,t225xl,t248x0,t248x1,t248x2,t225x0,t225x1,t225x2] <;> decide
private theorem t315x2 : plane 2 t315x = 0x80008 := by simp only [t315x,plane_cat,List.length_append,t248xl,t225xl,t248x0,t248x1,t248x2,t225x0,t225x1,t225x2] <;> decide
private def t316x : List ℕ := t314x ++ t315x
private theorem t316xl : t316x.length = 101 := by simp only [t316x,plane_cat,List.length_append,t314xl,t315xl,t314x0,t314x1,t314x2,t315x0,t315x1,t315x2] <;> decide
private theorem t316x0 : plane 0 t316x = 0x5115151115105451151514451 := by simp only [t316x,plane_cat,List.length_append,t314xl,t315xl,t314x0,t314x1,t314x2,t315x0,t315x1,t315x2] <;> decide
private theorem t316x1 : plane 1 t316x = 0x11451444044411114514445144 := by simp only [t316x,plane_cat,List.length_append,t314xl,t315xl,t314x0,t314x1,t314x2,t315x0,t315x1,t315x2] <;> decide
private theorem t316x2 : plane 2 t316x = 0x400040000000000000 := by simp only [t316x,plane_cat,List.length_append,t314xl,t315xl,t314x0,t314x1,t314x2,t315x0,t315x1,t315x2] <;> decide
private def t317x : List ℕ := [0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 4, 0, 1, 0, 2]
private theorem t317xl : t317x.length = 26 := by decide
private theorem t317x0 : plane 0 t317x = 0x822a2a := by decide
private theorem t317x1 : plane 1 t317x = 0x208a288 := by decide
private theorem t317x2 : plane 2 t317x = 0x200000 := by decide
private def t318x : List ℕ := [0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0]
private theorem t318xl : t318x.length = 25 := by decide
private theorem t318x0 : plane 0 t318x = 0x2a222a := by decide
private theorem t318x1 : plane 1 t318x = 0x888088 := by decide
private theorem t318x2 : plane 2 t318x = 0x800 := by decide
private def t319x : List ℕ := t317x ++ t318x
private theorem t319xl : t319x.length = 51 := by simp only [t319x,plane_cat,List.length_append,t317xl,t318xl,t317x0,t317x1,t317x2,t318x0,t318x1,t318x2] <;> decide
private theorem t319x0 : plane 0 t319x = 0xa888a8822a2a := by simp only [t319x,plane_cat,List.length_append,t317xl,t318xl,t317x0,t317x1,t317x2,t318x0,t318x1,t318x2] <;> decide
private theorem t319x1 : plane 1 t319x = 0x222022208a288 := by simp only [t319x,plane_cat,List.length_append,t317xl,t318xl,t317x0,t317x1,t317x2,t318x0,t318x1,t318x2] <;> decide
private theorem t319x2 : plane 2 t319x = 0x2000200000 := by simp only [t319x,plane_cat,List.length_append,t317xl,t318xl,t317x0,t317x1,t317x2,t318x0,t318x1,t318x2] <;> decide
private def t320x : List ℕ := [3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2]
private theorem t320xl : t320x.length = 25 := by decide
private theorem t320x0 : plane 0 t320x = 0x545115 := by decide
private theorem t320x1 : plane 1 t320x = 0x1111451 := by decide
private theorem t320x2 : plane 2 t320x = 0x0 := by decide
private def t321x : List ℕ := [0, 3, 0, 1, 0, 3, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0]
private theorem t321xl : t321x.length = 25 := by decide
private theorem t321x0 : plane 0 t321x = 0x22a22a := by decide
private theorem t321x1 : plane 1 t321x = 0x88822 := by decide
private theorem t321x2 : plane 2 t321x = 0x800080 := by decide
private def t322x : List ℕ := t320x ++ t321x
private theorem t322xl : t322x.length = 50 := by simp only [t322x,plane_cat,List.length_append,t320xl,t321xl,t320x0,t320x1,t320x2,t321x0,t321x1,t321x2] <;> decide
private theorem t322x0 : plane 0 t322x = 0x454454545115 := by simp only [t322x,plane_cat,List.length_append,t320xl,t321xl,t320x0,t320x1,t320x2,t321x0,t321x1,t321x2] <;> decide
private theorem t322x1 : plane 1 t322x = 0x111045111451 := by simp only [t322x,plane_cat,List.length_append,t320xl,t321xl,t320x0,t320x1,t320x2,t321x0,t321x1,t321x2] <;> decide
private theorem t322x2 : plane 2 t322x = 0x1000100000000 := by simp only [t322x,plane_cat,List.length_append,t320xl,t321xl,t320x0,t320x1,t320x2,t321x0,t321x1,t321x2] <;> decide
private def t323x : List ℕ := t319x ++ t322x
private theorem t323xl : t323x.length = 101 := by simp only [t323x,plane_cat,List.length_append,t319xl,t322xl,t319x0,t319x1,t319x2,t322x0,t322x1,t322x2] <;> decide
private theorem t323x0 : plane 0 t323x = 0x22a22a2a288a8a888a8822a2a := by simp only [t323x,plane_cat,List.length_append,t319xl,t322xl,t319x0,t319x1,t319x2,t322x0,t322x1,t322x2] <;> decide
private theorem t323x1 : plane 1 t323x = 0x88822888a28a22022208a288 := by simp only [t323x,plane_cat,List.length_append,t319xl,t322xl,t319x0,t319x1,t319x2,t322x0,t322x1,t322x2] <;> decide
private theorem t323x2 : plane 2 t323x = 0x8000800000000002000200000 := by simp only [t323x,plane_cat,List.length_append,t319xl,t322xl,t319x0,t319x1,t319x2,t322x0,t322x1,t322x2] <;> decide
private def t324x : List ℕ := t316x ++ t323x
private theorem t324xl : t324x.length = 202 := by simp only [t324x,plane_cat,List.length_append,t316xl,t323xl,t316x0,t316x1,t316x2,t323x0,t323x1,t323x2] <;> decide
private theorem t324x0 : plane 0 t324x = 0x45445454511515111510454545115151115105451151514451 := by simp only [t324x,plane_cat,List.length_append,t316xl,t323xl,t316x0,t316x1,t316x2,t323x0,t323x1,t323x2] <;> decide
private theorem t324x1 : plane 1 t324x = 0x11104511145144404441145111451444044411114514445144 := by simp only [t324x,plane_cat,List.length_append,t316xl,t323xl,t316x0,t316x1,t316x2,t323x0,t323x1,t323x2] <;> decide
private theorem t324x2 : plane 2 t324x = 0x100010000000000040004000000000000400040000000000000 := by simp only [t324x,plane_cat,List.length_append,t316xl,t323xl,t316x0,t316x1,t316x2,t323x0,t323x1,t323x2] <;> decide
private def t325x : List ℕ := [1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3]
private theorem t325xl : t325x.length = 25 := by decide
private theorem t325x0 : plane 0 t325x = 0x1445151 := by decide
private theorem t325x1 : plane 1 t325x = 0x1101444 := by decide
private theorem t325x2 : plane 2 t325x = 0x10000 := by decide
private def t326x : List ℕ := t155x ++ t325x
private theorem t326xl : t326x.length = 51 := by simp only [t326x,plane_cat,List.length_append,t155xl,t325xl,t155x0,t155x1,t155x2,t325x0,t325x1,t325x2] <;> decide
private theorem t326x0 : plane 0 t326x = 0x5114545115151 := by simp only [t326x,plane_cat,List.length_append,t155xl,t325xl,t155x0,t155x1,t155x2,t325x0,t325x1,t325x2] <;> decide
private theorem t326x1 : plane 1 t326x = 0x4405111451444 := by simp only [t326x,plane_cat,List.length_append,t155xl,t325xl,t155x0,t155x1,t155x2,t325x0,t325x1,t325x2] <;> decide
private theorem t326x2 : plane 2 t326x = 0x40000000000 := by simp only [t326x,plane_cat,List.length_append,t155xl,t325xl,t155x0,t155x1,t155x2,t325x0,t325x1,t325x2] <;> decide
private def t327x : List ℕ := [0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 4, 0, 1, 0, 2, 0]
private theorem t327xl : t327x.length = 25 := by decide
private theorem t327x0 : plane 0 t327x = 0x22a222 := by decide
private theorem t327x1 : plane 1 t327x = 0x808808 := by decide
private theorem t327x2 : plane 2 t327x = 0x80080 := by decide
private def t328x : List ℕ := [1, 0, 4, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1]
private theorem t328xl : t328x.length = 25 := by decide
private theorem t328x0 : plane 0 t328x = 0x1115151 := by decide
private theorem t328x1 : plane 1 t328x = 0x404440 := by decide
private theorem t328x2 : plane 2 t328x = 0x40004 := by decide
private def t329x : List ℕ := t327x ++ t328x
private theorem t329xl : t329x.length = 50 := by simp only [t329x,plane_cat,List.length_append,t327xl,t328xl,t327x0,t327x1,t327x2,t328x0,t328x1,t328x2] <;> decide
private theorem t329x0 : plane 0 t329x = 0x222a2a222a222 := by simp only [t329x,plane_cat,List.length_append,t327xl,t328xl,t327x0,t327x1,t327x2,t328x0,t328x1,t328x2] <;> decide
private theorem t329x1 : plane 1 t329x = 0x808880808808 := by simp only [t329x,plane_cat,List.length_append,t327xl,t328xl,t327x0,t327x1,t327x2,t328x0,t328x1,t328x2] <;> decide
private theorem t329x2 : plane 2 t329x = 0x80008080080 := by simp only [t329x,plane_cat,List.length_append,t327xl,t328xl,t327x0,t327x1,t327x2,t328x0,t328x1,t328x2] <;> decide
private def t330x : List ℕ := t326x ++ t329x
private theorem t330xl : t330x.length = 101 := by simp only [t330x,plane_cat,List.length_append,t326xl,t329xl,t326x0,t326x1,t326x2,t329x0,t329x1,t329x2] <;> decide
private theorem t330x0 : plane 0 t330x = 0x11151511151115114545115151 := by simp only [t330x,plane_cat,List.length_append,t326xl,t329xl,t326x0,t326x1,t326x2,t329x0,t329x1,t329x2] <;> decide
private theorem t330x1 : plane 1 t330x = 0x4044404044044405111451444 := by simp only [t330x,plane_cat,List.length_append,t326xl,t329xl,t326x0,t326x1,t326x2,t329x0,t329x1,t329x2] <;> decide
private theorem t330x2 : plane 2 t330x = 0x400040400400040000000000 := by simp only [t330x,plane_cat,List.length_append,t326xl,t329xl,t326x0,t326x1,t326x2,t329x0,t329x1,t329x2] <;> decide
private def t331x : List ℕ := [0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 4, 0, 1, 0]
private theorem t331xl : t331x.length = 25 := by decide
private theorem t331x0 : plane 0 t331x = 0x8a888a := by decide
private theorem t331x1 : plane 1 t331x = 0x22022 := by decide
private theorem t331x2 : plane 2 t331x = 0x200200 := by decide
private def t332x : List ℕ := [2, 0, 1, 0, 4, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2]
private theorem t332xl : t332x.length = 25 := by decide
private theorem t332x0 : plane 0 t332x = 0x454544 := by decide
private theorem t332x1 : plane 1 t332x = 0x1145101 := by decide
private theorem t332x2 : plane 2 t332x = 0x10 := by decide
private def t333x : List ℕ := t331x ++ t332x
private theorem t333xl : t333x.length = 50 := by simp only [t333x,plane_cat,List.length_append,t331xl,t332xl,t331x0,t331x1,t331x2,t332x0,t332x1,t332x2] <;> decide
private theorem t333x0 : plane 0 t333x = 0x8a8a888a888a := by simp only [t333x,plane_cat,List.length_append,t331xl,t332xl,t331x0,t331x1,t331x2,t332x0,t332x1,t332x2] <;> decide
private theorem t333x1 : plane 1 t333x = 0x228a202022022 := by simp only [t333x,plane_cat,List.length_append,t331xl,t332xl,t331x0,t331x1,t331x2,t332x0,t332x1,t332x2] <;> decide
private theorem t333x2 : plane 2 t333x = 0x20200200 := by simp only [t333x,plane_cat,List.length_append,t331xl,t332xl,t331x0,t331x1,t331x2,t332x0,t332x1,t332x2] <;> decide
private def t334x : List ℕ := [0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0]
private theorem t334xl : t334x.length = 25 := by decide
private theorem t334x0 : plane 0 t334x = 0x8a888a := by decide
private theorem t334x1 : plane 1 t334x = 0x222022 := by decide
private theorem t334x2 : plane 2 t334x = 0x200 := by decide
private def t335x : List ℕ := [4, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3]
private theorem t335xl : t335x.length = 25 := by decide
private theorem t335x0 : plane 0 t335x = 0x1515144 := by decide
private theorem t335x1 : plane 1 t335x = 0x1144450 := by decide
private theorem t335x2 : plane 2 t335x = 0x1 := by decide
private def t336x : List ℕ := t334x ++ t335x
private theorem t336xl : t336x.length = 50 := by simp only [t336x,plane_cat,List.length_append,t334xl,t335xl,t334x0,t334x1,t334x2,t335x0,t335x1,t335x2] <;> decide
private theorem t336x0 : plane 0 t336x = 0x2a2a2888a888a := by simp only [t336x,plane_cat,List.length_append,t334xl,t335xl,t334x0,t334x1,t334x2,t335x0,t335x1,t335x2] <;> decide
private theorem t336x1 : plane 1 t336x = 0x22888a0222022 := by simp only [t336x,plane_cat,List.length_append,t334xl,t335xl,t334x0,t334x1,t334x2,t335x0,t335x1,t335x2] <;> decide
private theorem t336x2 : plane 2 t336x = 0x2000200 := by simp only [t336x,plane_cat,List.length_append,t334xl,t335xl,t334x0,t334x1,t334x2,t335x0,t335x1,t335x2] <;> decide
private def t337x : List ℕ := t333x ++ t336x
private theorem t337xl : t337x.length = 100 := by simp only [t337x,plane_cat,List.length_append,t333xl,t336xl,t333x0,t333x1,t333x2,t336x0,t336x1,t336x2] <;> decide
private theorem t337x0 : plane 0 t337x = 0xa8a8a222a22288a8a888a888a := by simp only [t337x,plane_cat,List.length_append,t333xl,t336xl,t333x0,t333x1,t333x2,t336x0,t336x1,t336x2] <;> decide
private theorem t337x1 : plane 1 t337x = 0x8a2228088808a28a202022022 := by simp only [t337x,plane_cat,List.length_append,t333xl,t336xl,t333x0,t333x1,t333x2,t336x0,t336x1,t336x2] <;> decide
private theorem t337x2 : plane 2 t337x = 0x8000800000020200200 := by simp only [t337x,plane_cat,List.length_append,t333xl,t336xl,t333x0,t333x1,t333x2,t336x0,t336x1,t336x2] <;> decide
private def t338x : List ℕ := t330x ++ t337x
private theorem t338xl : t338x.length = 201 := by simp only [t338x,plane_cat,List.length_append,t330xl,t337xl,t330x0,t330x1,t330x2,t337x0,t337x1,t337x2] <;> decide
private theorem t338x0 : plane 0 t338x = 0x151514445444511515111511151151511151115114545115151 := by simp only [t338x,plane_cat,List.length_append,t330xl,t337xl,t330x0,t330x1,t330x2,t337x0,t337x1,t337x2] <;> decide
private theorem t338x1 : plane 1 t338x = 0x114445011101145144040440444044404044044405111451444 := by simp only [t338x,plane_cat,List.length_append,t330xl,t337xl,t330x0,t330x1,t330x2,t337x0,t337x1,t337x2] <;> decide
private theorem t338x2 : plane 2 t338x = 0x100010000000404004000400040400400040000000000 := by simp only [t338x,plane_cat,List.length_append,t330xl,t337xl,t330x0,t330x1,t330x2,t337x0,t337x1,t337x2] <;> decide
private def t339x : List ℕ := t324x ++ t338x
private theorem t339xl : t339x.length = 403 := by simp only [t339x,plane_cat,List.length_append,t324xl,t338xl,t324x0,t324x1,t324x2,t338x0,t338x1,t338x2] <;> decide
private theorem t339x0 : plane 0 t339x = 0x54545111511144545444544454454544454445445151445454445445454511515111510454545115151115105451151514451 := by simp only [t339x,plane_cat,List.length_append,t324xl,t338xl,t324x0,t324x1,t324x2,t338x0,t338x1,t338x2] <;> decide
private theorem t339x1 : plane 1 t339x = 0x45111404440451451010110111011101011011101444514511011104511145144404441145111451444044411114514445144 := by simp only [t339x,plane_cat,List.length_append,t324xl,t338xl,t324x0,t324x1,t324x2,t338x0,t338x1,t338x2] <;> decide
private theorem t339x2 : plane 2 t339x = 0x40004000000101001000100010100100010000000000100010000000000040004000000000000400040000000000000 := by simp only [t339x,plane_cat,List.length_append,t324xl,t338xl,t324x0,t324x1,t324x2,t338x0,t338x1,t338x2] <;> decide
private def t340x : List ℕ := t312x ++ t339x
private theorem t340xl : t340x.length = 806 := by simp only [t340x,plane_cat,List.length_append,t312xl,t339xl,t312x0,t312x1,t312x2,t339x0,t339x1,t339x2] <;> decide
private theorem t340x0 : plane 0 t340x = 0x2a2a2888a888a22a2a222a222a22a2a222a222a228a8a22a2a222a22a2a288a8a888a8822a2a288a8a888a882a288a8a8a228a8a8a8a22a2a222a208a8a8a22a2a222a22a2a288a8a888a888a88a8a888a888a88a2a288a8a888a88a8a8a22a2a222a208a8 := by simp only [t340x,plane_cat,List.length_append,t312xl,t339xl,t312x0,t312x1,t312x2,t339x0,t339x1,t339x2] <;> decide
private theorem t340x1 : plane 1 t340x = 0x22888a02220228a28808088088808880808808880a2228a2888088822888a28a22022208a2888a28a2202220888a28a2228a2228a2228a28880888228a2228a2888088822888a28a2020220222022202022022202888a28a22022208a2228a28880888228a := by simp only [t340x,plane_cat,List.length_append,t312xl,t339xl,t312x0,t312x1,t312x2,t339x0,t339x1,t339x2] <;> decide
private theorem t340x2 : plane 2 t340x = 0x2000200000008080080008000808008000800000000008000800000000002000200000000000020002000000000000000000000000008000800000000000080008000000000202002000200020200200020000000000200020000000000080008000 := by simp only [t340x,plane_cat,List.length_append,t312xl,t339xl,t312x0,t312x1,t312x2,t339x0,t339x1,t339x2] <;> decide
private def t341x : List ℕ := t287x ++ t340x
private theorem t341xl : t341x.length = 1612 := by simp only [t341x,plane_cat,List.length_append,t287xl,t340xl,t287x0,t287x1,t287x2,t340x0,t340x1,t340x2] <;> decide
private theorem t341x0 : plane 0 t341x = 0xa8a8a222a22288a8a888a888a88a8a888a888a88a2a288a8a888a88a8a8a22a2a222a208a8a8a22a2a222a20a8a22a2a288a2a2a2a288a8a888a8822a2a288a8a888a88a8a8a22a2a222a222a22a2a222a222a228a8a22a2a222a22a2a288a8a888a8822a2a288a8a888a882a288a8a8a228a8a8a8a22a2a222a208a8a8a22a2a222a22a22a2a288a8a888a888a88a8a888a888a88a2a288a8a888a88a8a8a22a2a222a208a8a8a22a2a222a20a8a22a2a288a2a2a2a288a8a888a8822a2a288a8a888a88a8a8a22a2a := by simp only [t341x,plane_cat,List.length_append,t287xl,t340xl,t287x0,t287x1,t287x2,t340x0,t340x1,t340x2] <;> decide
private theorem t341x1 : plane 1 t341x = 0x8a2228088808a28a2020220222022202022022202888a28a22022208a2228a28880888228a2228a2888088822228a2888a2888a2888a28a22022208a2888a28a22022208a2228a28808088088808880808808880a2228a2888088822888a28a22022208a2888a28a2202220888a28a2228a2228a2228a28880888228a2228a28880888228a2888a28a2020220222022202022022202888a28a22022208a2228a28880888228a2228a2888088822228a2888a2888a2888a28a22022208a2888a28a22022208a2228a288 := by simp only [t341x,plane_cat,List.length_append,t287xl,t340xl,t287x0,t287x1,t287x2,t340x0,t340x1,t340x2] <;> decide
private theorem t341x2 : plane 2 t341x = 0x8000800000020200200020002020020002000000000020002000000000008000800000000000080008000000000000000000000000020002000000000000200020000000000808008000800080800800080000000000800080000000000200020000000000002000200000000000000000000000000800080000000000008000800000000000020200200020002020020002000000000020002000000000008000800000000000080008000000000000000000000000020002000000000000200020000000000 := by simp only [t341x,plane_cat,List.length_append,t287xl,t340xl,t287x0,t287x1,t287x2,t340x0,t340x1,t340x2] <;> decide
private def t342x : List ℕ := [0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3]
private theorem t342xl : t342x.length = 26 := by decide
private theorem t342x0 : plane 0 t342x = 0x2a2a288 := by decide
private theorem t342x1 : plane 1 t342x = 0x22888a2 := by decide
private theorem t342x2 : plane 2 t342x = 0x0 := by decide
private def t343x : List ℕ := t342x ++ t291x
private theorem t343xl : t343x.length = 51 := by simp only [t343x,plane_cat,List.length_append,t342xl,t291xl,t342x0,t342x1,t342x2,t291x0,t291x1,t291x2] <;> decide
private theorem t343x0 : plane 0 t343x = 0x2222a22a2a288 := by simp only [t343x,plane_cat,List.length_append,t342xl,t291xl,t342x0,t342x1,t342x2,t291x0,t291x1,t291x2] <;> decide
private theorem t343x1 : plane 1 t343x = 0x8088822888a2 := by simp only [t343x,plane_cat,List.length_append,t342xl,t291xl,t342x0,t342x1,t342x2,t291x0,t291x1,t291x2] <;> decide
private theorem t343x2 : plane 2 t343x = 0x80008000000 := by simp only [t343x,plane_cat,List.length_append,t342xl,t291xl,t342x0,t342x1,t342x2,t291x0,t291x1,t291x2] <;> decide
private def t344x : List ℕ := [3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1]
private theorem t344xl : t344x.length = 25 := by decide
private theorem t344x0 : plane 0 t344x = 0x1144545 := by decide
private theorem t344x1 : plane 1 t344x = 0x451451 := by decide
private theorem t344x2 : plane 2 t344x = 0x0 := by decide
private def t345x : List ℕ := [0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 4, 0, 1, 0, 2, 0]
private theorem t345xl : t345x.length = 25 := by decide
private theorem t345x0 : plane 0 t345x = 0x208a8a := by decide
private theorem t345x1 : plane 1 t345x = 0x8228a2 := by decide
private theorem t345x2 : plane 2 t345x = 0x80000 := by decide
private def t346x : List ℕ := t344x ++ t345x
private theorem t346xl : t346x.length = 50 := by simp only [t346x,plane_cat,List.length_append,t344xl,t345xl,t344x0,t344x1,t344x2,t345x0,t345x1,t345x2] <;> decide
private theorem t346x0 : plane 0 t346x = 0x411515144545 := by simp only [t346x,plane_cat,List.length_append,t344xl,t345xl,t344x0,t344x1,t344x2,t345x0,t345x1,t345x2] <;> decide
private theorem t346x1 : plane 1 t346x = 0x1045144451451 := by simp only [t346x,plane_cat,List.length_append,t344xl,t345xl,t344x0,t344x1,t344x2,t345x0,t345x1,t345x2] <;> decide
private theorem t346x2 : plane 2 t346x = 0x100000000000 := by simp only [t346x,plane_cat,List.length_append,t344xl,t345xl,t344x0,t344x1,t344x2,t345x0,t345x1,t345x2] <;> decide
private def t347x : List ℕ := t343x ++ t346x
private theorem t347xl : t347x.length = 101 := by simp only [t347x,plane_cat,List.length_append,t343xl,t346xl,t343x0,t343x1,t343x2,t346x0,t346x1,t346x2] <;> decide
private theorem t347x0 : plane 0 t347x = 0x208a8a8a22a2a222a22a2a288 := by simp only [t347x,plane_cat,List.length_append,t343xl,t346xl,t343x0,t343x1,t343x2,t346x0,t346x1,t346x2] <;> decide
private theorem t347x1 : plane 1 t347x = 0x8228a2228a2888088822888a2 := by simp only [t347x,plane_cat,List.length_append,t343xl,t346xl,t343x0,t343x1,t343x2,t346x0,t346x1,t346x2] <;> decide
private theorem t347x2 : plane 2 t347x = 0x800000000000080008000000 := by simp only [t347x,plane_cat,List.length_append,t343xl,t346xl,t343x0,t343x1,t343x2,t346x0,t346x1,t346x2] <;> decide
private def t348x : List ℕ := [1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0]
private theorem t348xl : t348x.length = 26 := by decide
private theorem t348x0 : plane 0 t348x = 0x1151115 := by decide
private theorem t348x1 : plane 1 t348x = 0x1444044 := by decide
private theorem t348x2 : plane 2 t348x = 0x400 := by decide
private def t349x : List ℕ := [1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3]
private theorem t349xl : t349x.length = 25 := by decide
private theorem t349x0 : plane 0 t349x = 0x1151445 := by decide
private theorem t349x1 : plane 1 t349x = 0x1444514 := by decide
private theorem t349x2 : plane 2 t349x = 0x0 := by decide
private def t350x : List ℕ := t348x ++ t349x
private theorem t350xl : t350x.length = 51 := by simp only [t350x,plane_cat,List.length_append,t348xl,t349xl,t348x0,t348x1,t348x2,t349x0,t349x1,t349x2] <;> decide
private theorem t350x0 : plane 0 t350x = 0x4545115151115 := by simp only [t350x,plane_cat,List.length_append,t348xl,t349xl,t348x0,t348x1,t348x2,t349x0,t349x1,t349x2] <;> decide
private theorem t350x1 : plane 1 t350x = 0x5111451444044 := by simp only [t350x,plane_cat,List.length_append,t348xl,t349xl,t348x0,t348x1,t348x2,t349x0,t349x1,t349x2] <;> decide
private theorem t350x2 : plane 2 t350x = 0x400 := by simp only [t350x,plane_cat,List.length_append,t348xl,t349xl,t348x0,t348x1,t348x2,t349x0,t349x1,t349x2] <;> decide
private def t351x : List ℕ := [0, 1, 0, 3, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0]
private theorem t351xl : t351x.length = 25 := by decide
private theorem t351x0 : plane 0 t351x = 0x228a8a := by decide
private theorem t351x1 : plane 1 t351x = 0x8a2228 := by decide
private theorem t351x2 : plane 2 t351x = 0x0 := by decide
private def t352x : List ℕ := [3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2]
private theorem t352xl : t352x.length = 25 := by decide
private theorem t352x0 : plane 0 t352x = 0x454545 := by decide
private theorem t352x1 : plane 1 t352x = 0x1145111 := by decide
private theorem t352x2 : plane 2 t352x = 0x0 := by decide
private def t353x : List ℕ := t351x ++ t352x
private theorem t353xl : t353x.length = 50 := by simp only [t353x,plane_cat,List.length_append,t351xl,t352xl,t351x0,t351x1,t351x2,t352x0,t352x1,t352x2] <;> decide
private theorem t353x0 : plane 0 t353x = 0x8a8a8a228a8a := by simp only [t353x,plane_cat,List.length_append,t351xl,t352xl,t351x0,t351x1,t351x2,t352x0,t352x1,t352x2] <;> decide
private theorem t353x1 : plane 1 t353x = 0x228a2228a2228 := by simp only [t353x,plane_cat,List.length_append,t351xl,t352xl,t351x0,t351x1,t351x2,t352x0,t352x1,t352x2] <;> decide
private theorem t353x2 : plane 2 t353x = 0x0 := by simp only [t353x,plane_cat,List.length_append,t351xl,t352xl,t351x0,t351x1,t351x2,t352x0,t352x1,t352x2] <;> decide
private def t354x : List ℕ := t350x ++ t353x
private theorem t354xl : t354x.length = 101 := by simp only [t354x,plane_cat,List.length_append,t350xl,t353xl,t350x0,t350x1,t350x2,t353x0,t353x1,t353x2] <;> decide
private theorem t354x0 : plane 0 t354x = 0x4545451145454545115151115 := by simp only [t354x,plane_cat,List.length_append,t350xl,t353xl,t350x0,t350x1,t350x2,t353x0,t353x1,t353x2] <;> decide
private theorem t354x1 : plane 1 t354x = 0x11451114511145111451444044 := by simp only [t354x,plane_cat,List.length_append,t350xl,t353xl,t350x0,t350x1,t350x2,t353x0,t353x1,t353x2] <;> decide
private theorem t354x2 : plane 2 t354x = 0x400 := by simp only [t354x,plane_cat,List.length_append,t350xl,t353xl,t350x0,t350x1,t350x2,t353x0,t353x1,t353x2] <;> decide
private def t355x : List ℕ := t347x ++ t354x
private theorem t355xl : t355x.length = 202 := by simp only [t355x,plane_cat,List.length_append,t347xl,t354xl,t347x0,t347x1,t347x2,t354x0,t354x1,t354x2] <;> decide
private theorem t355x0 : plane 0 t355x = 0x8a8a8a228a8a8a8a22a2a222a208a8a8a22a2a222a22a2a288 := by simp only [t355x,plane_cat,List.length_append,t347xl,t354xl,t347x0,t347x1,t347x2,t354x0,t354x1,t354x2] <;> decide
private theorem t355x1 : plane 1 t355x = 0x228a2228a2228a2228a28880888228a2228a2888088822888a2 := by simp only [t355x,plane_cat,List.length_append,t347xl,t354xl,t347x0,t347x1,t347x2,t354x0,t354x1,t354x2] <;> decide
private theorem t355x2 : plane 2 t355x = 0x8000800000000000080008000000 := by simp only [t355x,plane_cat,List.length_append,t347xl,t354xl,t347x0,t347x1,t347x2,t354x0,t354x1,t354x2] <;> decide
private def t356x : List ℕ := [0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1]
private theorem t356xl : t356x.length = 26 := by decide
private theorem t356x0 : plane 0 t356x = 0x2a20a8a := by decide
private theorem t356x1 : plane 1 t356x = 0x882222 := by decide
private theorem t356x2 : plane 2 t356x = 0x8000 := by decide
private def t357x : List ℕ := t356x ++ t289x
private theorem t357xl : t357x.length = 51 := by simp only [t357x,plane_cat,List.length_append,t356xl,t289xl,t356x0,t356x1,t356x2,t289x0,t289x1,t289x2] <;> decide
private theorem t357x0 : plane 0 t357x = 0x2a2a222a20a8a := by simp only [t357x,plane_cat,List.length_append,t356xl,t289xl,t356x0,t356x1,t356x2,t289x0,t289x1,t289x2] <;> decide
private theorem t357x1 : plane 1 t357x = 0x2288808882222 := by simp only [t357x,plane_cat,List.length_append,t356xl,t289xl,t356x0,t356x1,t356x2,t289x0,t289x1,t289x2] <;> decide
private theorem t357x2 : plane 2 t357x = 0x80008000 := by simp only [t357x,plane_cat,List.length_append,t356xl,t289xl,t356x0,t356x1,t356x2,t289x0,t289x1,t289x2] <;> decide
private def t358x : List ℕ := t357x ++ t308x
private theorem t358xl : t358x.length = 101 := by simp only [t358x,plane_cat,List.length_append,t357xl,t308xl,t357x0,t357x1,t357x2,t308x0,t308x1,t308x2] <;> decide
private theorem t358x0 : plane 0 t358x = 0x22a208a8a8a22a2a222a20a8a := by simp only [t358x,plane_cat,List.length_append,t357xl,t308xl,t357x0,t357x1,t357x2,t308x0,t308x1,t308x2] <;> decide
private theorem t358x1 : plane 1 t358x = 0x888228a2228a288808882222 := by simp only [t358x,plane_cat,List.length_append,t357xl,t308xl,t357x0,t357x1,t357x2,t308x0,t308x1,t308x2] <;> decide
private theorem t358x2 : plane 2 t358x = 0x8000800000000000080008000 := by simp only [t358x,plane_cat,List.length_append,t357xl,t308xl,t357x0,t357x1,t357x2,t308x0,t308x1,t308x2] <;> decide
private def t359x : List ℕ := [0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 4, 0, 1, 0, 2, 0]
private theorem t359xl : t359x.length = 25 := by decide
private theorem t359x0 : plane 0 t359x = 0x22a2a2 := by decide
private theorem t359x1 : plane 1 t359x = 0x822888 := by decide
private theorem t359x2 : plane 2 t359x = 0x80000 := by decide
private def t360x : List ℕ := t112x ++ t359x
private theorem t360xl : t360x.length = 50 := by simp only [t360x,plane_cat,List.length_append,t112xl,t359xl,t112x0,t112x1,t112x2,t359x0,t359x1,t359x2] <;> decide
private theorem t360x0 : plane 0 t360x = 0x454545115151 := by simp only [t360x,plane_cat,List.length_append,t112xl,t359xl,t112x0,t112x1,t112x2,t359x0,t359x1,t359x2] <;> decide
private theorem t360x1 : plane 1 t360x = 0x1045111451444 := by simp only [t360x,plane_cat,List.length_append,t112xl,t359xl,t112x0,t112x1,t112x2,t359x0,t359x1,t359x2] <;> decide
private theorem t360x2 : plane 2 t360x = 0x100000000000 := by simp only [t360x,plane_cat,List.length_append,t112xl,t359xl,t112x0,t112x1,t112x2,t359x0,t359x1,t359x2] <;> decide
private def t361x : List ℕ := [1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3]
private theorem t361xl : t361x.length = 25 := by decide
private theorem t361x0 : plane 0 t361x = 0x1151115 := by decide
private theorem t361x1 : plane 1 t361x = 0x1444044 := by decide
private theorem t361x2 : plane 2 t361x = 0x400 := by decide
private def t362x : List ℕ := t361x ++ t74x
private theorem t362xl : t362x.length = 50 := by simp only [t362x,plane_cat,List.length_append,t361xl,t74xl,t361x0,t361x1,t361x2,t74x0,t74x1,t74x2] <;> decide
private theorem t362x0 : plane 0 t362x = 0x545115151115 := by simp only [t362x,plane_cat,List.length_append,t361xl,t74xl,t361x0,t361x1,t361x2,t74x0,t74x1,t74x2] <;> decide
private theorem t362x1 : plane 1 t362x = 0x1111451444044 := by simp only [t362x,plane_cat,List.length_append,t361xl,t74xl,t361x0,t361x1,t361x2,t74x0,t74x1,t74x2] <;> decide
private theorem t362x2 : plane 2 t362x = 0x400 := by simp only [t362x,plane_cat,List.length_append,t361xl,t74xl,t361x0,t361x1,t361x2,t74x0,t74x1,t74x2] <;> decide
private def t363x : List ℕ := t360x ++ t362x
private theorem t363xl : t363x.length = 100 := by simp only [t363x,plane_cat,List.length_append,t360xl,t362xl,t360x0,t360x1,t360x2,t362x0,t362x1,t362x2] <;> decide
private theorem t363x0 : plane 0 t363x = 0x1514454544454454545115151 := by simp only [t363x,plane_cat,List.length_append,t360xl,t362xl,t360x0,t360x1,t360x2,t362x0,t362x1,t362x2] <;> decide
private theorem t363x1 : plane 1 t363x = 0x4445145110111045111451444 := by simp only [t363x,plane_cat,List.length_append,t360xl,t362xl,t360x0,t360x1,t360x2,t362x0,t362x1,t362x2] <;> decide
private theorem t363x2 : plane 2 t363x = 0x1000100000000000 := by simp only [t363x,plane_cat,List.length_append,t360xl,t362xl,t360x0,t360x1,t360x2,t362x0,t362x1,t362x2] <;> decide
private def t364x : List ℕ := t358x ++ t363x
private theorem t364xl : t364x.length = 201 := by simp only [t364x,plane_cat,List.length_append,t358xl,t363xl,t358x0,t358x1,t358x2,t363x0,t363x1,t363x2] <;> decide
private theorem t364x0 : plane 0 t364x = 0x2a288a8a888a88a8a8a22a2a222a208a8a8a22a2a222a20a8a := by simp only [t364x,plane_cat,List.length_append,t358xl,t363xl,t358x0,t358x1,t358x2,t363x0,t363x1,t363x2] <;> decide
private theorem t364x1 : plane 1 t364x = 0x888a28a22022208a2228a28880888228a2228a288808882222 := by simp only [t364x,plane_cat,List.length_append,t358xl,t363xl,t358x0,t358x1,t358x2,t363x0,t363x1,t363x2] <;> decide
private theorem t364x2 : plane 2 t364x = 0x20002000000000008000800000000000080008000 := by simp only [t364x,plane_cat,List.length_append,t358xl,t363xl,t358x0,t358x1,t358x2,t363x0,t363x1,t363x2] <;> decide
private def t365x : List ℕ := t355x ++ t364x
private theorem t365xl : t365x.length = 403 := by simp only [t365x,plane_cat,List.length_append,t355xl,t364xl,t355x0,t355x1,t355x2,t364x0,t364x1,t364x2] <;> decide
private theorem t365x0 : plane 0 t365x = 0xa8a22a2a222a22a2a288a8a888a8822a2a288a8a888a882a288a8a8a228a8a8a8a22a2a222a208a8a8a22a2a222a22a2a288 := by simp only [t365x,plane_cat,List.length_append,t355xl,t364xl,t355x0,t355x1,t355x2,t364x0,t364x1,t364x2] <;> decide
private theorem t365x1 : plane 1 t365x = 0x22228a2888088822888a28a22022208a2888a28a2202220888a28a2228a2228a2228a28880888228a2228a2888088822888a2 := by simp only [t365x,plane_cat,List.length_append,t355xl,t364xl,t355x0,t355x1,t355x2,t364x0,t364x1,t364x2] <;> decide
private theorem t365x2 : plane 2 t365x = 0x8000800000000002000200000000000020002000000000000000000000000008000800000000000080008000000 := by simp only [t365x,plane_cat,List.length_append,t355xl,t364xl,t355x0,t355x1,t355x2,t364x0,t364x1,t364x2] <;> decide
private def t366x : List ℕ := [3, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 2, 0]
private theorem t366xl : t366x.length = 26 := by decide
private theorem t366x0 : plane 0 t366x = 0x445445 := by decide
private theorem t366x1 : plane 1 t366x = 0x1011101 := by decide
private theorem t366x2 : plane 2 t366x = 0x100010 := by decide
private def t367x : List ℕ := [1, 0, 3, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1]
private theorem t367xl : t367x.length = 25 := by decide
private theorem t367x0 : plane 0 t367x = 0x1151115 := by decide
private theorem t367x1 : plane 1 t367x = 0x440404 := by decide
private theorem t367x2 : plane 2 t367x = 0x4040 := by decide
private def t368x : List ℕ := t366x ++ t367x
private theorem t368xl : t368x.length = 51 := by simp only [t368x,plane_cat,List.length_append,t366xl,t367xl,t366x0,t366x1,t366x2,t367x0,t367x1,t367x2] <;> decide
private theorem t368x0 : plane 0 t368x = 0x4544454445445 := by simp only [t368x,plane_cat,List.length_append,t366xl,t367xl,t366x0,t366x1,t366x2,t367x0,t367x1,t367x2] <;> decide
private theorem t368x1 : plane 1 t368x = 0x1101011011101 := by simp only [t368x,plane_cat,List.length_append,t366xl,t367xl,t366x0,t366x1,t366x2,t367x0,t367x1,t367x2] <;> decide
private theorem t368x2 : plane 2 t368x = 0x10100100010 := by simp only [t368x,plane_cat,List.length_append,t366xl,t367xl,t366x0,t366x1,t366x2,t367x0,t367x1,t367x2] <;> decide
private def t369x : List ℕ := [0, 3, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0]
private theorem t369xl : t369x.length = 25 := by decide
private theorem t369x0 : plane 0 t369x = 0x88a88a := by decide
private theorem t369x1 : plane 1 t369x = 0x22202 := by decide
private theorem t369x2 : plane 2 t369x = 0x200020 := by decide
private def t370x : List ℕ := [2, 0, 1, 0, 3, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 3, 0, 1, 0, 2]
private theorem t370xl : t370x.length = 25 := by decide
private theorem t370x0 : plane 0 t370x = 0x544454 := by decide
private theorem t370x1 : plane 1 t370x = 0x1101011 := by decide
private theorem t370x2 : plane 2 t370x = 0x10100 := by decide
private def t371x : List ℕ := t369x ++ t370x
private theorem t371xl : t371x.length = 50 := by simp only [t371x,plane_cat,List.length_append,t369xl,t370xl,t369x0,t369x1,t369x2,t370x0,t370x1,t370x2] <;> decide
private theorem t371x0 : plane 0 t371x = 0xa888a888a88a := by simp only [t371x,plane_cat,List.length_append,t369xl,t370xl,t369x0,t369x1,t369x2,t370x0,t370x1,t370x2] <;> decide
private theorem t371x1 : plane 1 t371x = 0x2202022022202 := by simp only [t371x,plane_cat,List.length_append,t369xl,t370xl,t369x0,t369x1,t369x2,t370x0,t370x1,t370x2] <;> decide
private theorem t371x2 : plane 2 t371x = 0x20200200020 := by simp only [t371x,plane_cat,List.length_append,t369xl,t370xl,t369x0,t369x1,t369x2,t370x0,t370x1,t370x2] <;> decide
private def t372x : List ℕ := t368x ++ t371x
private theorem t372xl : t372x.length = 101 := by simp only [t372x,plane_cat,List.length_append,t368xl,t371xl,t368x0,t368x1,t368x2,t371x0,t371x1,t371x2] <;> decide
private theorem t372x0 : plane 0 t372x = 0x5444544454454544454445445 := by simp only [t372x,plane_cat,List.length_append,t368xl,t371xl,t368x0,t368x1,t368x2,t371x0,t371x1,t371x2] <;> decide
private theorem t372x1 : plane 1 t372x = 0x11010110111011101011011101 := by simp only [t372x,plane_cat,List.length_append,t368xl,t371xl,t368x0,t368x1,t368x2,t371x0,t371x1,t371x2] <;> decide
private theorem t372x2 : plane 2 t372x = 0x101001000100010100100010 := by simp only [t372x,plane_cat,List.length_append,t368xl,t371xl,t368x0,t368x1,t368x2,t371x0,t371x1,t371x2] <;> decide
private def t373x : List ℕ := [0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2]
private theorem t373xl : t373x.length = 26 := by decide
private theorem t373x0 : plane 0 t373x = 0xa8a22a := by decide
private theorem t373x1 : plane 1 t373x = 0x22228a2 := by decide
private theorem t373x2 : plane 2 t373x = 0x0 := by decide
private def t374x : List ℕ := [0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 4, 0, 1, 0, 2, 0]
private theorem t374xl : t374x.length = 25 := by decide
private theorem t374x0 : plane 0 t374x = 0x22a22a := by decide
private theorem t374x1 : plane 1 t374x = 0x8228a2 := by decide
private theorem t374x2 : plane 2 t374x = 0x80000 := by decide
private def t375x : List ℕ := t373x ++ t374x
private theorem t375xl : t375x.length = 51 := by simp only [t375x,plane_cat,List.length_append,t373xl,t374xl,t373x0,t373x1,t373x2,t374x0,t374x1,t374x2] <;> decide
private theorem t375x0 : plane 0 t375x = 0x8a88a8a8a22a := by simp only [t375x,plane_cat,List.length_append,t373xl,t374xl,t373x0,t373x1,t373x2,t374x0,t374x1,t374x2] <;> decide
private theorem t375x1 : plane 1 t375x = 0x208a28a2228a2 := by simp only [t375x,plane_cat,List.length_append,t373xl,t374xl,t373x0,t373x1,t373x2,t374x0,t374x1,t374x2] <;> decide
private theorem t375x2 : plane 2 t375x = 0x200000000000 := by simp only [t375x,plane_cat,List.length_append,t373xl,t374xl,t373x0,t373x1,t373x2,t374x0,t374x1,t374x2] <;> decide
private def t376x : List ℕ := t375x ++ t362x
private theorem t376xl : t376x.length = 101 := by simp only [t376x,plane_cat,List.length_append,t375xl,t362xl,t375x0,t375x1,t375x2,t362x0,t362x1,t362x2] <;> decide
private theorem t376x0 : plane 0 t376x = 0x2a288a8a888a88a88a8a8a22a := by simp only [t376x,plane_cat,List.length_append,t375xl,t362xl,t375x0,t375x1,t375x2,t362x0,t362x1,t362x2] <;> decide
private theorem t376x1 : plane 1 t376x = 0x888a28a22022208a28a2228a2 := by simp only [t376x,plane_cat,List.length_append,t375xl,t362xl,t375x0,t375x1,t375x2,t362x0,t362x1,t362x2] <;> decide
private theorem t376x2 : plane 2 t376x = 0x2000200000000000 := by simp only [t376x,plane_cat,List.length_append,t375xl,t362xl,t375x0,t375x1,t375x2,t362x0,t362x1,t362x2] <;> decide
private def t377x : List ℕ := t372x ++ t376x
private theorem t377xl : t377x.length = 202 := by simp only [t377x,plane_cat,List.length_append,t372xl,t376xl,t372x0,t372x1,t372x2,t376x0,t376x1,t376x2] <;> decide
private theorem t377x0 : plane 0 t377x = 0x54511515111511511515144545444544454454544454445445 := by simp only [t377x,plane_cat,List.length_append,t372xl,t376xl,t372x0,t372x1,t372x2,t376x0,t376x1,t376x2] <;> decide
private theorem t377x1 : plane 1 t377x = 0x111145144404441145144451451010110111011101011011101 := by simp only [t377x,plane_cat,List.length_append,t372xl,t376xl,t372x0,t372x1,t372x2,t376x0,t376x1,t376x2] <;> decide
private theorem t377x2 : plane 2 t377x = 0x40004000000000000101001000100010100100010 := by simp only [t377x,plane_cat,List.length_append,t372xl,t376xl,t372x0,t372x1,t372x2,t376x0,t376x1,t376x2] <;> decide
private def t378x : List ℕ := [3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0]
private theorem t378xl : t378x.length = 26 := by decide
private theorem t378x0 : plane 0 t378x = 0x544115 := by decide
private theorem t378x1 : plane 1 t378x = 0x1110451 := by decide
private theorem t378x2 : plane 2 t378x = 0x1000 := by decide
private def t379x : List ℕ := [1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1]
private theorem t379xl : t379x.length = 25 := by decide
private theorem t379x0 : plane 0 t379x = 0x1151511 := by decide
private theorem t379x1 : plane 1 t379x = 0x514440 := by decide
private theorem t379x2 : plane 2 t379x = 0x4 := by decide
private def t380x : List ℕ := t378x ++ t379x
private theorem t380xl : t380x.length = 51 := by simp only [t380x,plane_cat,List.length_append,t378xl,t379xl,t378x0,t378x1,t378x2,t379x0,t379x1,t379x2] <;> decide
private theorem t380x0 : plane 0 t380x = 0x4545444544115 := by simp only [t380x,plane_cat,List.length_append,t378xl,t379xl,t378x0,t378x1,t378x2,t379x0,t379x1,t379x2] <;> decide
private theorem t380x1 : plane 1 t380x = 0x1451101110451 := by simp only [t380x,plane_cat,List.length_append,t378xl,t379xl,t378x0,t378x1,t378x2,t379x0,t379x1,t379x2] <;> decide
private theorem t380x2 : plane 2 t380x = 0x10001000 := by simp only [t380x,plane_cat,List.length_append,t378xl,t379xl,t378x0,t378x1,t378x2,t379x0,t379x1,t379x2] <;> decide
private def t381x : List ℕ := [0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0]
private theorem t381xl : t381x.length = 25 := by decide
private theorem t381x0 : plane 0 t381x = 0x2a2a28 := by decide
private theorem t381x1 : plane 1 t381x = 0xa2888a := by decide
private theorem t381x2 : plane 2 t381x = 0x0 := by decide
private def t382x : List ℕ := [1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1]
private theorem t382xl : t382x.length = 25 := by decide
private theorem t382x0 : plane 0 t382x = 0x1144515 := by decide
private theorem t382x1 : plane 1 t382x = 0x451444 := by decide
private theorem t382x2 : plane 2 t382x = 0x0 := by decide
private def t383x : List ℕ := t381x ++ t382x
private theorem t383xl : t383x.length = 50 := by simp only [t383x,plane_cat,List.length_append,t381xl,t382xl,t381x0,t381x1,t381x2,t382x0,t382x1,t382x2] <;> decide
private theorem t383x0 : plane 0 t383x = 0x2288a2a2a2a28 := by simp only [t383x,plane_cat,List.length_append,t381xl,t382xl,t381x0,t381x1,t381x2,t382x0,t382x1,t382x2] <;> decide
private theorem t383x1 : plane 1 t383x = 0x8a2888a2888a := by simp only [t383x,plane_cat,List.length_append,t381xl,t382xl,t381x0,t381x1,t381x2,t382x0,t382x1,t382x2] <;> decide
private theorem t383x2 : plane 2 t383x = 0x0 := by simp only [t383x,plane_cat,List.length_append,t381xl,t382xl,t381x0,t381x1,t381x2,t382x0,t382x1,t382x2] <;> decide
private def t384x : List ℕ := t380x ++ t383x
private theorem t384xl : t384x.length = 101 := by simp only [t384x,plane_cat,List.length_append,t380xl,t383xl,t380x0,t380x1,t380x2,t383x0,t383x1,t383x2] <;> decide
private theorem t384x0 : plane 0 t384x = 0x11445151515144545444544115 := by simp only [t384x,plane_cat,List.length_append,t380xl,t383xl,t380x0,t380x1,t380x2,t383x0,t383x1,t383x2] <;> decide
private theorem t384x1 : plane 1 t384x = 0x4514445144451451101110451 := by simp only [t384x,plane_cat,List.length_append,t380xl,t383xl,t380x0,t380x1,t380x2,t383x0,t383x1,t383x2] <;> decide
private theorem t384x2 : plane 2 t384x = 0x10001000 := by simp only [t384x,plane_cat,List.length_append,t380xl,t383xl,t380x0,t380x1,t380x2,t383x0,t383x1,t383x2] <;> decide
private def t385x : List ℕ := [1, 0, 3, 0, 1, 0, 2, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4]
private theorem t385xl : t385x.length = 25 := by decide
private theorem t385x0 : plane 0 t385x = 0x454415 := by decide
private theorem t385x1 : plane 1 t385x = 0x111044 := by decide
private theorem t385x2 : plane 2 t385x = 0x1000100 := by decide
private def t386x : List ℕ := t16x ++ t385x
private theorem t386xl : t386x.length = 50 := by simp only [t386x,plane_cat,List.length_append,t16xl,t385xl,t16x0,t16x1,t16x2,t385x0,t385x1,t385x2] <;> decide
private theorem t386x0 : plane 0 t386x = 0x8a882a288a8a := by simp only [t386x,plane_cat,List.length_append,t16xl,t385xl,t16x0,t16x1,t16x2,t385x0,t385x1,t385x2] <;> decide
private theorem t386x1 : plane 1 t386x = 0x2220888a28a2 := by simp only [t386x,plane_cat,List.length_append,t16xl,t385xl,t16x0,t16x1,t16x2,t385x0,t385x1,t385x2] <;> decide
private theorem t386x2 : plane 2 t386x = 0x2000200000000 := by simp only [t386x,plane_cat,List.length_append,t16xl,t385xl,t16x0,t16x1,t16x2,t385x0,t385x1,t385x2] <;> decide
private def t387x : List ℕ := t257x ++ t352x
private theorem t387xl : t387x.length = 50 := by simp only [t387x,plane_cat,List.length_append,t257xl,t352xl,t257x0,t257x1,t257x2,t352x0,t352x1,t352x2] <;> decide
private theorem t387x0 : plane 0 t387x = 0x8a8a8a22a2a2 := by simp only [t387x,plane_cat,List.length_append,t257xl,t352xl,t257x0,t257x1,t257x2,t352x0,t352x1,t352x2] <;> decide
private theorem t387x1 : plane 1 t387x = 0x228a2228a2888 := by simp only [t387x,plane_cat,List.length_append,t257xl,t352xl,t257x0,t257x1,t257x2,t352x0,t352x1,t352x2] <;> decide
private theorem t387x2 : plane 2 t387x = 0x0 := by simp only [t387x,plane_cat,List.length_append,t257xl,t352xl,t257x0,t257x1,t257x2,t352x0,t352x1,t352x2] <;> decide
private def t388x : List ℕ := t386x ++ t387x
private theorem t388xl : t388x.length = 100 := by simp only [t388x,plane_cat,List.length_append,t386xl,t387xl,t386x0,t386x1,t386x2,t387x0,t387x1,t387x2] <;> decide
private theorem t388x0 : plane 0 t388x = 0x22a2a288a8a888a882a288a8a := by simp only [t388x,plane_cat,List.length_append,t386xl,t387xl,t386x0,t386x1,t386x2,t387x0,t387x1,t387x2] <;> decide
private theorem t388x1 : plane 1 t388x = 0x8a2888a28a2202220888a28a2 := by simp only [t388x,plane_cat,List.length_append,t386xl,t387xl,t386x0,t386x1,t386x2,t387x0,t387x1,t387x2] <;> decide
private theorem t388x2 : plane 2 t388x = 0x2000200000000 := by simp only [t388x,plane_cat,List.length_append,t386xl,t387xl,t386x0,t386x1,t386x2,t387x0,t387x1,t387x2] <;> decide
private def t389x : List ℕ := t384x ++ t388x
private theorem t389xl : t389x.length = 201 := by simp only [t389x,plane_cat,List.length_append,t384xl,t388xl,t384x0,t384x1,t384x2,t388x0,t388x1,t388x2] <;> decide
private theorem t389x0 : plane 0 t389x = 0x45454511515111510545115151445151515144545444544115 := by simp only [t389x,plane_cat,List.length_append,t384xl,t388xl,t384x0,t384x1,t384x2,t388x0,t388x1,t388x2] <;> decide
private theorem t389x1 : plane 1 t389x = 0x114511145144404441111451444514445144451451101110451 := by simp only [t389x,plane_cat,List.length_append,t384xl,t388xl,t384x0,t384x1,t384x2,t388x0,t388x1,t388x2] <;> decide
private theorem t389x2 : plane 2 t389x = 0x40004000000000000000000000000010001000 := by simp only [t389x,plane_cat,List.length_append,t384xl,t388xl,t384x0,t384x1,t384x2,t388x0,t388x1,t388x2] <;> decide
private def t390x : List ℕ := t377x ++ t389x
private theorem t390xl : t390x.length = 403 := by simp only [t390x,plane_cat,List.length_append,t377xl,t389xl,t377x0,t377x1,t377x2,t389x0,t389x1,t389x2] <;> decide
private theorem t390x0 : plane 0 t390x = 0x11515144545444544151445454511454545451151511151045454511515111511511515144545444544454454544454445445 := by simp only [t390x,plane_cat,List.length_append,t377xl,t389xl,t377x0,t377x1,t377x2,t389x0,t389x1,t389x2] <;> decide
private theorem t390x1 : plane 1 t390x = 0x45144451451101110444514511145111451114514440444114511145144404441145144451451010110111011101011011101 := by simp only [t390x,plane_cat,List.length_append,t377xl,t389xl,t377x0,t377x1,t377x2,t389x0,t389x1,t389x2] <;> decide
private theorem t390x2 : plane 2 t390x = 0x10001000000000000000000000000004000400000000000040004000000000000101001000100010100100010 := by simp only [t390x,plane_cat,List.length_append,t377xl,t389xl,t377x0,t377x1,t377x2,t389x0,t389x1,t389x2] <;> decide
private def t391x : List ℕ := t365x ++ t390x
private theorem t391xl : t391x.length = 806 := by simp only [t391x,plane_cat,List.length_append,t365xl,t390xl,t365x0,t365x1,t365x2,t390x0,t390x1,t390x2] <;> decide
private theorem t391x0 : plane 0 t391x = 0x8a8a8a22a2a222a20a8a22a2a288a2a2a2a288a8a888a8822a2a288a8a888a88a88a8a8a22a2a222a222a22a2a222a222a228a8a22a2a222a22a2a288a8a888a8822a2a288a8a888a882a288a8a8a228a8a8a8a22a2a222a208a8a8a22a2a222a22a2a288 := by simp only [t391x,plane_cat,List.length_append,t365xl,t390xl,t365x0,t365x1,t365x2,t390x0,t390x1,t390x2] <;> decide
private theorem t391x1 : plane 1 t391x = 0x228a2228a2888088822228a2888a2888a2888a28a22022208a2888a28a22022208a28a2228a28808088088808880808808880a2228a2888088822888a28a22022208a2888a28a2202220888a28a2228a2228a2228a28880888228a2228a2888088822888a2 := by simp only [t391x,plane_cat,List.length_append,t365xl,t390xl,t365x0,t365x1,t365x2,t390x0,t390x1,t390x2] <;> decide
private theorem t391x2 : plane 2 t391x = 0x800080000000000000000000000000200020000000000002000200000000000008080080008000808008000800000000008000800000000002000200000000000020002000000000000000000000000008000800000000000080008000000 := by simp only [t391x,plane_cat,List.length_append,t365xl,t390xl,t365x0,t365x1,t365x2,t390x0,t390x1,t390x2] <;> decide
private def t392x : List ℕ := [0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3]
private theorem t392xl : t392x.length = 26 := by decide
private theorem t392x0 : plane 0 t392x = 0x2888a88 := by decide
private theorem t392x1 : plane 1 t392x = 0x2202220 := by decide
private theorem t392x2 : plane 2 t392x = 0x20002 := by decide
private def t393x : List ℕ := t392x ++ t275x
private theorem t393xl : t393x.length = 51 := by simp only [t393x,plane_cat,List.length_append,t392xl,t275xl,t392x0,t392x1,t392x2,t275x0,t275x1,t275x2] <;> decide
private theorem t393x0 : plane 0 t393x = 0x2288a8a888a88 := by simp only [t393x,plane_cat,List.length_append,t392xl,t275xl,t392x0,t392x1,t392x2,t275x0,t275x1,t275x2] <;> decide
private theorem t393x1 : plane 1 t393x = 0x8a28a2202220 := by simp only [t393x,plane_cat,List.length_append,t392xl,t275xl,t392x0,t392x1,t392x2,t275x0,t275x1,t275x2] <;> decide
private theorem t393x2 : plane 2 t393x = 0x20002 := by simp only [t393x,plane_cat,List.length_append,t392xl,t275xl,t392x0,t392x1,t392x2,t275x0,t275x1,t275x2] <;> decide
private def t394x : List ℕ := [3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2]
private theorem t394xl : t394x.length = 25 := by decide
private theorem t394x0 : plane 0 t394x = 0x544545 := by decide
private theorem t394x1 : plane 1 t394x = 0x1110451 := by decide
private theorem t394x2 : plane 2 t394x = 0x1000 := by decide
private def t395x : List ℕ := [0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0]
private theorem t395xl : t395x.length = 25 := by decide
private theorem t395x0 : plane 0 t395x = 0x2a2a22 := by decide
private theorem t395x1 : plane 1 t395x = 0xa28880 := by decide
private theorem t395x2 : plane 2 t395x = 0x8 := by decide
private def t396x : List ℕ := t394x ++ t395x
private theorem t396xl : t396x.length = 50 := by simp only [t396x,plane_cat,List.length_append,t394xl,t395xl,t394x0,t394x1,t394x2,t395x0,t395x1,t395x2] <;> decide
private theorem t396x0 : plane 0 t396x = 0x545444544545 := by simp only [t396x,plane_cat,List.length_append,t394xl,t395xl,t394x0,t394x1,t394x2,t395x0,t395x1,t395x2] <;> decide
private theorem t396x1 : plane 1 t396x = 0x1451101110451 := by simp only [t396x,plane_cat,List.length_append,t394xl,t395xl,t394x0,t394x1,t394x2,t395x0,t395x1,t395x2] <;> decide
private theorem t396x2 : plane 2 t396x = 0x10001000 := by simp only [t396x,plane_cat,List.length_append,t394xl,t395xl,t394x0,t394x1,t394x2,t395x0,t395x1,t395x2] <;> decide
private def t397x : List ℕ := t393x ++ t396x
private theorem t397xl : t397x.length = 101 := by simp only [t397x,plane_cat,List.length_append,t393xl,t396xl,t393x0,t393x1,t393x2,t396x0,t396x1,t396x2] <;> decide
private theorem t397x0 : plane 0 t397x = 0x2a2a222a22a2a288a8a888a88 := by simp only [t397x,plane_cat,List.length_append,t393xl,t396xl,t393x0,t393x1,t393x2,t396x0,t396x1,t396x2] <;> decide
private theorem t397x1 : plane 1 t397x = 0xa2888088822888a28a2202220 := by simp only [t397x,plane_cat,List.length_append,t393xl,t396xl,t393x0,t393x1,t393x2,t396x0,t396x1,t396x2] <;> decide
private theorem t397x2 : plane 2 t397x = 0x80008000000000020002 := by simp only [t397x,plane_cat,List.length_append,t393xl,t396xl,t393x0,t393x1,t393x2,t396x0,t396x1,t396x2] <;> decide
private def t398x : List ℕ := [1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 4, 0, 1, 0]
private theorem t398xl : t398x.length = 26 := by decide
private theorem t398x0 : plane 0 t398x = 0x1145451 := by decide
private theorem t398x1 : plane 1 t398x = 0x51114 := by decide
private theorem t398x2 : plane 2 t398x = 0x400000 := by decide
private def t399x : List ℕ := [2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 4]
private theorem t399xl : t399x.length = 25 := by decide
private theorem t399x0 : plane 0 t399x = 0x544454 := by decide
private theorem t399x1 : plane 1 t399x = 0x110111 := by decide
private theorem t399x2 : plane 2 t399x = 0x1001000 := by decide
private def t400x : List ℕ := t398x ++ t399x
private theorem t400xl : t400x.length = 51 := by simp only [t400x,plane_cat,List.length_append,t398xl,t399xl,t398x0,t398x1,t398x2,t399x0,t399x1,t399x2] <;> decide
private theorem t400x0 : plane 0 t400x = 0x1511151145451 := by simp only [t400x,plane_cat,List.length_append,t398xl,t399xl,t398x0,t398x1,t398x2,t399x0,t399x1,t399x2] <;> decide
private theorem t400x1 : plane 1 t400x = 0x440444051114 := by simp only [t400x,plane_cat,List.length_append,t398xl,t399xl,t398x0,t398x1,t398x2,t399x0,t399x1,t399x2] <;> decide
private theorem t400x2 : plane 2 t400x = 0x4004000400000 := by simp only [t400x,plane_cat,List.length_append,t398xl,t399xl,t398x0,t398x1,t398x2,t399x0,t399x1,t399x2] <;> decide
private def t401x : List ℕ := [0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 4, 0]
private theorem t401xl : t401x.length = 25 := by decide
private theorem t401x0 : plane 0 t401x = 0x2a2a22 := by decide
private theorem t401x1 : plane 1 t401x = 0x88808 := by decide
private theorem t401x2 : plane 2 t401x = 0x800080 := by decide
private def t402x : List ℕ := [1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1]
private theorem t402xl : t402x.length = 25 := by decide
private theorem t402x0 : plane 0 t402x = 0x1511151 := by decide
private theorem t402x1 : plane 1 t402x = 0x440444 := by decide
private theorem t402x2 : plane 2 t402x = 0x4000 := by decide
private def t403x : List ℕ := t401x ++ t402x
private theorem t403xl : t403x.length = 50 := by simp only [t403x,plane_cat,List.length_append,t401xl,t402xl,t401x0,t401x1,t401x2,t402x0,t402x1,t402x2] <;> decide
private theorem t403x0 : plane 0 t403x = 0x2a222a22a2a22 := by simp only [t403x,plane_cat,List.length_append,t401xl,t402xl,t401x0,t401x1,t401x2,t402x0,t402x1,t402x2] <;> decide
private theorem t403x1 : plane 1 t403x = 0x880888088808 := by simp only [t403x,plane_cat,List.length_append,t401xl,t402xl,t401x0,t401x1,t401x2,t402x0,t402x1,t402x2] <;> decide
private theorem t403x2 : plane 2 t403x = 0x8000800080 := by simp only [t403x,plane_cat,List.length_append,t401xl,t402xl,t401x0,t401x1,t401x2,t402x0,t402x1,t402x2] <;> decide
private def t404x : List ℕ := t400x ++ t403x
private theorem t404xl : t404x.length = 101 := by simp only [t404x,plane_cat,List.length_append,t400xl,t403xl,t400x0,t400x1,t400x2,t403x0,t403x1,t403x2] <;> decide
private theorem t404x0 : plane 0 t404x = 0x15111511515111511151145451 := by simp only [t404x,plane_cat,List.length_append,t400xl,t403xl,t400x0,t400x1,t400x2,t403x0,t403x1,t403x2] <;> decide
private theorem t404x1 : plane 1 t404x = 0x4404440444040440444051114 := by simp only [t404x,plane_cat,List.length_append,t400xl,t403xl,t400x0,t400x1,t400x2,t403x0,t403x1,t403x2] <;> decide
private theorem t404x2 : plane 2 t404x = 0x40004000404004000400000 := by simp only [t404x,plane_cat,List.length_append,t400xl,t403xl,t400x0,t400x1,t400x2,t403x0,t403x1,t403x2] <;> decide
private def t405x : List ℕ := t397x ++ t404x
private theorem t405xl : t405x.length = 202 := by simp only [t405x,plane_cat,List.length_append,t397xl,t404xl,t397x0,t397x1,t397x2,t404x0,t404x1,t404x2] <;> decide
private theorem t405x0 : plane 0 t405x = 0x2a222a22a2a222a222a228a8a22a2a222a22a2a288a8a888a88 := by simp only [t405x,plane_cat,List.length_append,t397xl,t404xl,t397x0,t397x1,t397x2,t404x0,t404x1,t404x2] <;> decide
private theorem t405x1 : plane 1 t405x = 0x88088808880808808880a2228a2888088822888a28a2202220 := by simp only [t405x,plane_cat,List.length_append,t397xl,t404xl,t397x0,t397x1,t397x2,t404x0,t404x1,t404x2] <;> decide
private theorem t405x2 : plane 2 t405x = 0x800080008080080008000000000080008000000000020002 := by simp only [t405x,plane_cat,List.length_append,t397xl,t404xl,t397x0,t397x1,t397x2,t404x0,t404x1,t404x2] <;> decide
private def t406x : List ℕ := [0, 4, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2]
private theorem t406xl : t406x.length = 26 := by decide
private theorem t406x0 : plane 0 t406x = 0xa8a888 := by decide
private theorem t406x1 : plane 1 t406x = 0x28a2020 := by decide
private theorem t406x2 : plane 2 t406x = 0x202 := by decide
private def t407x : List ℕ := [0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0]
private theorem t407xl : t407x.length = 25 := by decide
private theorem t407x0 : plane 0 t407x = 0xa8a8a2 := by decide
private theorem t407x1 : plane 1 t407x = 0x8a2228 := by decide
private theorem t407x2 : plane 2 t407x = 0x0 := by decide
private def t408x : List ℕ := t406x ++ t407x
private theorem t408xl : t408x.length = 51 := by simp only [t408x,plane_cat,List.length_append,t406xl,t407xl,t406x0,t406x1,t406x2,t407x0,t407x1,t407x2] <;> decide
private theorem t408x0 : plane 0 t408x = 0x2a2a288a8a888 := by simp only [t408x,plane_cat,List.length_append,t406xl,t407xl,t406x0,t406x1,t406x2,t407x0,t407x1,t407x2] <;> decide
private theorem t408x1 : plane 1 t408x = 0x22888a28a2020 := by simp only [t408x,plane_cat,List.length_append,t406xl,t407xl,t406x0,t406x1,t406x2,t407x0,t407x1,t407x2] <;> decide
private theorem t408x2 : plane 2 t408x = 0x202 := by simp only [t408x,plane_cat,List.length_append,t406xl,t407xl,t406x0,t406x1,t406x2,t407x0,t407x1,t407x2] <;> decide
private def t409x : List ℕ := t273x ++ t275x
private theorem t409xl : t409x.length = 50 := by simp only [t409x,plane_cat,List.length_append,t273xl,t275xl,t273x0,t273x1,t273x2,t275x0,t275x1,t275x2] <;> decide
private theorem t409x0 : plane 0 t409x = 0x1144545444544 := by simp only [t409x,plane_cat,List.length_append,t273xl,t275xl,t273x0,t273x1,t273x2,t275x0,t275x1,t275x2] <;> decide
private theorem t409x1 : plane 1 t409x = 0x451451101110 := by simp only [t409x,plane_cat,List.length_append,t273xl,t275xl,t273x0,t273x1,t273x2,t275x0,t275x1,t275x2] <;> decide
private theorem t409x2 : plane 2 t409x = 0x10001 := by simp only [t409x,plane_cat,List.length_append,t273xl,t275xl,t273x0,t273x1,t273x2,t275x0,t275x1,t275x2] <;> decide
private def t410x : List ℕ := t408x ++ t409x
private theorem t410xl : t410x.length = 101 := by simp only [t410x,plane_cat,List.length_append,t408xl,t409xl,t408x0,t408x1,t408x2,t409x0,t409x1,t409x2] <;> decide
private theorem t410x0 : plane 0 t410x = 0x8a22a2a222a22a2a288a8a888 := by simp only [t410x,plane_cat,List.length_append,t408xl,t409xl,t408x0,t408x1,t408x2,t409x0,t409x1,t409x2] <;> decide
private theorem t410x1 : plane 1 t410x = 0x228a2888088822888a28a2020 := by simp only [t410x,plane_cat,List.length_append,t408xl,t409xl,t408x0,t408x1,t408x2,t409x0,t409x1,t409x2] <;> decide
private theorem t410x2 : plane 2 t410x = 0x80008000000000202 := by simp only [t410x,plane_cat,List.length_append,t408xl,t409xl,t408x0,t408x1,t408x2,t409x0,t409x1,t409x2] <;> decide
private def t411x : List ℕ := [3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 4, 0, 1, 0, 2, 0, 1]
private theorem t411xl : t411x.length = 25 := by decide
private theorem t411x0 : plane 0 t411x = 0x1104545 := by decide
private theorem t411x1 : plane 1 t411x = 0x411451 := by decide
private theorem t411x2 : plane 2 t411x = 0x40000 := by decide
private def t412x : List ℕ := [0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0]
private theorem t412xl : t412x.length = 25 := by decide
private theorem t412x0 : plane 0 t412x = 0x8a888a := by decide
private theorem t412x1 : plane 1 t412x = 0xa22022 := by decide
private theorem t412x2 : plane 2 t412x = 0x200 := by decide
private def t413x : List ℕ := t411x ++ t412x
private theorem t413xl : t413x.length = 50 := by simp only [t413x,plane_cat,List.length_append,t411xl,t412xl,t411x0,t411x1,t411x2,t412x0,t412x1,t412x2] <;> decide
private theorem t413x0 : plane 0 t413x = 0x1151115104545 := by simp only [t413x,plane_cat,List.length_append,t411xl,t412xl,t411x0,t411x1,t411x2,t412x0,t412x1,t412x2] <;> decide
private theorem t413x1 : plane 1 t413x = 0x1444044411451 := by simp only [t413x,plane_cat,List.length_append,t411xl,t412xl,t411x0,t411x1,t411x2,t412x0,t412x1,t412x2] <;> decide
private theorem t413x2 : plane 2 t413x = 0x400040000 := by simp only [t413x,plane_cat,List.length_append,t411xl,t412xl,t411x0,t411x1,t411x2,t412x0,t412x1,t412x2] <;> decide
private def t414x : List ℕ := t349x ++ t351x
private theorem t414xl : t414x.length = 50 := by simp only [t414x,plane_cat,List.length_append,t349xl,t351xl,t349x0,t349x1,t349x2,t351x0,t351x1,t351x2] <;> decide
private theorem t414x0 : plane 0 t414x = 0x451515151445 := by simp only [t414x,plane_cat,List.length_append,t349xl,t351xl,t349x0,t349x1,t349x2,t351x0,t351x1,t351x2] <;> decide
private theorem t414x1 : plane 1 t414x = 0x1144451444514 := by simp only [t414x,plane_cat,List.length_append,t349xl,t351xl,t349x0,t349x1,t349x2,t351x0,t351x1,t351x2] <;> decide
private theorem t414x2 : plane 2 t414x = 0x0 := by simp only [t414x,plane_cat,List.length_append,t349xl,t351xl,t349x0,t349x1,t349x2,t351x0,t351x1,t351x2] <;> decide
private def t415x : List ℕ := t413x ++ t414x
private theorem t415xl : t415x.length = 100 := by simp only [t415x,plane_cat,List.length_append,t413xl,t414xl,t413x0,t413x1,t413x2,t414x0,t414x1,t414x2] <;> decide
private theorem t415x0 : plane 0 t415x = 0x1145454545115151115104545 := by simp only [t415x,plane_cat,List.length_append,t413xl,t414xl,t413x0,t413x1,t413x2,t414x0,t414x1,t414x2] <;> decide
private theorem t415x1 : plane 1 t415x = 0x4511145111451444044411451 := by simp only [t415x,plane_cat,List.length_append,t413xl,t414xl,t413x0,t413x1,t413x2,t414x0,t414x1,t414x2] <;> decide
private theorem t415x2 : plane 2 t415x = 0x400040000 := by simp only [t415x,plane_cat,List.length_append,t413xl,t414xl,t413x0,t413x1,t413x2,t414x0,t414x1,t414x2] <;> decide
private def t416x : List ℕ := t410x ++ t415x
private theorem t416xl : t416x.length = 201 := by simp only [t416x,plane_cat,List.length_append,t410xl,t415xl,t410x0,t410x1,t410x2,t415x0,t415x1,t415x2] <;> decide
private theorem t416x0 : plane 0 t416x = 0x228a8a8a8a22a2a222a208a8a8a22a2a222a22a2a288a8a888 := by simp only [t416x,plane_cat,List.length_append,t410xl,t415xl,t410x0,t410x1,t410x2,t415x0,t415x1,t415x2] <;> decide
private theorem t416x1 : plane 1 t416x = 0x8a2228a2228a28880888228a2228a2888088822888a28a2020 := by simp only [t416x,plane_cat,List.length_append,t410xl,t415xl,t410x0,t410x1,t410x2,t415x0,t415x1,t415x2] <;> decide
private theorem t416x2 : plane 2 t416x = 0x8000800000000000080008000000000202 := by simp only [t416x,plane_cat,List.length_append,t410xl,t415xl,t410x0,t410x1,t410x2,t415x0,t415x1,t415x2] <;> decide
private def t417x : List ℕ := t405x ++ t416x
private theorem t417xl : t417x.length = 403 := by simp only [t417x,plane_cat,List.length_append,t405xl,t416xl,t405x0,t405x1,t405x2,t416x0,t416x1,t416x2] <;> decide
private theorem t417x0 : plane 0 t417x = 0x8a2a2a2a288a8a888a8822a2a288a8a888a88a8a8a22a2a222a222a22a2a222a222a228a8a22a2a222a22a2a288a8a888a88 := by simp only [t417x,plane_cat,List.length_append,t405xl,t416xl,t405x0,t405x1,t405x2,t416x0,t416x1,t416x2] <;> decide
private theorem t417x1 : plane 1 t417x = 0x22888a2888a28a22022208a2888a28a22022208a2228a28808088088808880808808880a2228a2888088822888a28a2202220 := by simp only [t417x,plane_cat,List.length_append,t405xl,t416xl,t405x0,t405x1,t405x2,t416x0,t416x1,t416x2] <;> decide
private theorem t417x2 : plane 2 t417x = 0x2000200000000000020002000000000080800800080008080080008000000000080008000000000020002 := by simp only [t417x,plane_cat,List.length_append,t405xl,t416xl,t405x0,t405x1,t405x2,t416x0,t416x1,t416x2] <;> decide
private def t418x : List ℕ := [3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1]
private theorem t418xl : t418x.length = 25 := by decide
private theorem t418x0 : plane 0 t418x = 0x1510545 := by decide
private theorem t418x1 : plane 1 t418x = 0x441111 := by decide
private theorem t418x2 : plane 2 t418x = 0x4000 := by decide
private def t419x : List ℕ := t122x ++ t418x
private theorem t419xl : t419x.length = 51 := by simp only [t419x,plane_cat,List.length_append,t122xl,t418xl,t122x0,t122x1,t122x2,t418x0,t418x1,t418x2] <;> decide
private theorem t419x0 : plane 0 t419x = 0x5441514454545 := by simp only [t419x,plane_cat,List.length_append,t122xl,t418xl,t122x0,t122x1,t122x2,t418x0,t418x1,t418x2] <;> decide
private theorem t419x1 : plane 1 t419x = 0x1104445145111 := by simp only [t419x,plane_cat,List.length_append,t122xl,t418xl,t122x0,t122x1,t122x2,t418x0,t418x1,t418x2] <;> decide
private theorem t419x2 : plane 2 t419x = 0x10000000000 := by simp only [t419x,plane_cat,List.length_append,t122xl,t418xl,t122x0,t122x1,t122x2,t418x0,t418x1,t418x2] <;> decide
private def t420x : List ℕ := t289x ++ t54x
private theorem t420xl : t420x.length = 50 := by simp only [t420x,plane_cat,List.length_append,t289xl,t54xl,t289x0,t289x1,t289x2,t54x0,t54x1,t54x2] <;> decide
private theorem t420x0 : plane 0 t420x = 0x2a2a288a8a888 := by simp only [t420x,plane_cat,List.length_append,t289xl,t54xl,t289x0,t289x1,t289x2,t54x0,t54x1,t54x2] <;> decide
private theorem t420x1 : plane 1 t420x = 0x22888a28a2202 := by simp only [t420x,plane_cat,List.length_append,t289xl,t54xl,t289x0,t289x1,t289x2,t54x0,t54x1,t54x2] <;> decide
private theorem t420x2 : plane 2 t420x = 0x20 := by simp only [t420x,plane_cat,List.length_append,t289xl,t54xl,t289x0,t289x1,t289x2,t54x0,t54x1,t54x2] <;> decide
private def t421x : List ℕ := t419x ++ t420x
private theorem t421xl : t421x.length = 101 := by simp only [t421x,plane_cat,List.length_append,t419xl,t420xl,t419x0,t419x1,t419x2,t420x0,t420x1,t420x2] <;> decide
private theorem t421x0 : plane 0 t421x = 0x15151445454445441514454545 := by simp only [t421x,plane_cat,List.length_append,t419xl,t420xl,t419x0,t419x1,t419x2,t420x0,t420x1,t420x2] <;> decide
private theorem t421x1 : plane 1 t421x = 0x11444514511011104445145111 := by simp only [t421x,plane_cat,List.length_append,t419xl,t420xl,t419x0,t419x1,t419x2,t420x0,t420x1,t420x2] <;> decide
private theorem t421x2 : plane 2 t421x = 0x100010000000000 := by simp only [t421x,plane_cat,List.length_append,t419xl,t420xl,t419x0,t419x1,t419x2,t420x0,t420x1,t420x2] <;> decide
private def t422x : List ℕ := t307x ++ t112x
private theorem t422xl : t422x.length = 50 := by simp only [t422x,plane_cat,List.length_append,t307xl,t112xl,t307x0,t307x1,t307x2,t112x0,t112x1,t112x2] <;> decide
private theorem t422x0 : plane 0 t422x = 0x222a2a222a208 := by simp only [t422x,plane_cat,List.length_append,t307xl,t112xl,t307x0,t307x1,t307x2,t112x0,t112x1,t112x2] <;> decide
private theorem t422x1 : plane 1 t422x = 0x28a2888088822 := by simp only [t422x,plane_cat,List.length_append,t307xl,t112xl,t307x0,t307x1,t307x2,t112x0,t112x1,t112x2] <;> decide
private theorem t422x2 : plane 2 t422x = 0x800080 := by simp only [t422x,plane_cat,List.length_append,t307xl,t112xl,t307x0,t307x1,t307x2,t112x0,t112x1,t112x2] <;> decide
private def t423x : List ℕ := t359x ++ t361x
private theorem t423xl : t423x.length = 50 := by simp only [t423x,plane_cat,List.length_append,t359xl,t361xl,t359x0,t359x1,t359x2,t361x0,t361x1,t361x2] <;> decide
private theorem t423x0 : plane 0 t423x = 0x22a222a22a2a2 := by simp only [t423x,plane_cat,List.length_append,t359xl,t361xl,t359x0,t359x1,t359x2,t361x0,t361x1,t361x2] <;> decide
private theorem t423x1 : plane 1 t423x = 0x2888088822888 := by simp only [t423x,plane_cat,List.length_append,t359xl,t361xl,t359x0,t359x1,t359x2,t361x0,t361x1,t361x2] <;> decide
private theorem t423x2 : plane 2 t423x = 0x800080000 := by simp only [t423x,plane_cat,List.length_append,t359xl,t361xl,t359x0,t359x1,t359x2,t361x0,t361x1,t361x2] <;> decide
private def t424x : List ℕ := t422x ++ t423x
private theorem t424xl : t424x.length = 100 := by simp only [t424x,plane_cat,List.length_append,t422xl,t423xl,t422x0,t422x1,t422x2,t423x0,t423x1,t423x2] <;> decide
private theorem t424x0 : plane 0 t424x = 0x8a888a88a8a8a22a2a222a208 := by simp only [t424x,plane_cat,List.length_append,t422xl,t423xl,t422x0,t422x1,t422x2,t423x0,t423x1,t423x2] <;> decide
private theorem t424x1 : plane 1 t424x = 0xa22022208a2228a2888088822 := by simp only [t424x,plane_cat,List.length_append,t422xl,t423xl,t422x0,t422x1,t422x2,t423x0,t423x1,t423x2] <;> decide
private theorem t424x2 : plane 2 t424x = 0x2000200000000000800080 := by simp only [t424x,plane_cat,List.length_append,t422xl,t423xl,t422x0,t422x1,t422x2,t423x0,t423x1,t423x2] <;> decide
private def t425x : List ℕ := t421x ++ t424x
private theorem t425xl : t425x.length = 201 := by simp only [t425x,plane_cat,List.length_append,t421xl,t424xl,t421x0,t421x1,t421x2,t424x0,t424x1,t424x2] <;> decide
private theorem t425x0 : plane 0 t425x = 0x115111511515144545444544115151445454445441514454545 := by simp only [t425x,plane_cat,List.length_append,t421xl,t424xl,t421x0,t421x1,t421x2,t424x0,t424x1,t424x2] <;> decide
private theorem t425x1 : plane 1 t425x = 0x144404441144451451101110451444514511011104445145111 := by simp only [t425x,plane_cat,List.length_append,t421xl,t424xl,t421x0,t421x1,t421x2,t424x0,t424x1,t424x2] <;> decide
private theorem t425x2 : plane 2 t425x = 0x40004000000000010001000000000000100010000000000 := by simp only [t425x,plane_cat,List.length_append,t421xl,t424xl,t421x0,t421x1,t421x2,t424x0,t424x1,t424x2] <;> decide
private def t426x : List ℕ := [0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3]
private theorem t426xl : t426x.length = 26 := by decide
private theorem t426x0 : plane 0 t426x = 0x22a288a := by decide
private theorem t426x1 : plane 1 t426x = 0x2888a28 := by decide
private theorem t426x2 : plane 2 t426x = 0x0 := by decide
private def t427x : List ℕ := [0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 2, 0]
private theorem t427xl : t427x.length = 25 := by decide
private theorem t427x0 : plane 0 t427x = 0x222a22 := by decide
private theorem t427x1 : plane 1 t427x = 0x808880 := by decide
private theorem t427x2 : plane 2 t427x = 0x80008 := by decide
private def t428x : List ℕ := t426x ++ t427x
private theorem t428xl : t428x.length = 51 := by simp only [t428x,plane_cat,List.length_append,t426xl,t427xl,t426x0,t426x1,t426x2,t427x0,t427x1,t427x2] <;> decide
private theorem t428x0 : plane 0 t428x = 0x88a88a2a288a := by simp only [t428x,plane_cat,List.length_append,t426xl,t427xl,t426x0,t426x1,t426x2,t427x0,t427x1,t427x2] <;> decide
private theorem t428x1 : plane 1 t428x = 0x2022202888a28 := by simp only [t428x,plane_cat,List.length_append,t426xl,t427xl,t426x0,t426x1,t426x2,t427x0,t427x1,t427x2] <;> decide
private theorem t428x2 : plane 2 t428x = 0x200020000000 := by simp only [t428x,plane_cat,List.length_append,t426xl,t427xl,t426x0,t426x1,t426x2,t427x0,t427x1,t427x2] <;> decide
private def t429x : List ℕ := t367x ++ t369x
private theorem t429xl : t429x.length = 50 := by simp only [t429x,plane_cat,List.length_append,t367xl,t369xl,t367x0,t367x1,t367x2,t369x0,t369x1,t369x2] <;> decide
private theorem t429x0 : plane 0 t429x = 0x1115115151115 := by simp only [t429x,plane_cat,List.length_append,t367xl,t369xl,t367x0,t367x1,t367x2,t369x0,t369x1,t369x2] <;> decide
private theorem t429x1 : plane 1 t429x = 0x44404440404 := by simp only [t429x,plane_cat,List.length_append,t367xl,t369xl,t367x0,t367x1,t367x2,t369x0,t369x1,t369x2] <;> decide
private theorem t429x2 : plane 2 t429x = 0x400040004040 := by simp only [t429x,plane_cat,List.length_append,t367xl,t369xl,t367x0,t367x1,t367x2,t369x0,t369x1,t369x2] <;> decide
private def t430x : List ℕ := t428x ++ t429x
private theorem t430xl : t430x.length = 101 := by simp only [t430x,plane_cat,List.length_append,t428xl,t429xl,t428x0,t428x1,t428x2,t429x0,t429x1,t429x2] <;> decide
private theorem t430x0 : plane 0 t430x = 0x88a88a8a888a888a88a2a288a := by simp only [t430x,plane_cat,List.length_append,t428xl,t429xl,t428x0,t428x1,t428x2,t429x0,t429x1,t429x2] <;> decide
private theorem t430x1 : plane 1 t430x = 0x222022202022022202888a28 := by simp only [t430x,plane_cat,List.length_append,t428xl,t429xl,t428x0,t428x1,t428x2,t429x0,t429x1,t429x2] <;> decide
private theorem t430x2 : plane 2 t430x = 0x2000200020200200020000000 := by simp only [t430x,plane_cat,List.length_append,t428xl,t429xl,t428x0,t428x1,t428x2,t429x0,t429x1,t429x2] <;> decide
private def t431x : List ℕ := [0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0]
private theorem t431xl : t431x.length = 25 := by decide
private theorem t431x0 : plane 0 t431x = 0x88a22a := by decide
private theorem t431x1 : plane 1 t431x = 0x228a2 := by decide
private theorem t431x2 : plane 2 t431x = 0x200000 := by decide
private def t432x : List ℕ := t370x ++ t431x
private theorem t432xl : t432x.length = 50 := by simp only [t432x,plane_cat,List.length_append,t370xl,t431xl,t370x0,t370x1,t370x2,t431x0,t431x1,t431x2] <;> decide
private theorem t432x0 : plane 0 t432x = 0x1114454544454 := by simp only [t432x,plane_cat,List.length_append,t370xl,t431xl,t370x0,t370x1,t370x2,t431x0,t431x1,t431x2] <;> decide
private theorem t432x1 : plane 1 t432x = 0x45145101011 := by simp only [t432x,plane_cat,List.length_append,t370xl,t431xl,t370x0,t370x1,t370x2,t431x0,t431x1,t431x2] <;> decide
private theorem t432x2 : plane 2 t432x = 0x400000010100 := by simp only [t432x,plane_cat,List.length_append,t370xl,t431xl,t370x0,t370x1,t370x2,t431x0,t431x1,t431x2] <;> decide
private def t433x : List ℕ := [2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 5, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2]
private theorem t433xl : t433x.length = 25 := by decide
private theorem t433x0 : plane 0 t433x = 0x545454 := by decide
private theorem t433x1 : plane 1 t433x = 0x1110111 := by decide
private theorem t433x2 : plane 2 t433x = 0x1000 := by decide
private def t434x : List ℕ := [0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 5, 0, 1, 0, 2, 0]
private theorem t434xl : t434x.length = 25 := by decide
private theorem t434x0 : plane 0 t434x = 0x2a2a22 := by decide
private theorem t434x1 : plane 1 t434x = 0x808880 := by decide
private theorem t434x2 : plane 2 t434x = 0x80008 := by decide
private def t435x : List ℕ := t433x ++ t434x
private theorem t435xl : t435x.length = 50 := by simp only [t435x,plane_cat,List.length_append,t433xl,t434xl,t433x0,t433x1,t433x2,t434x0,t434x1,t434x2] <;> decide
private theorem t435x0 : plane 0 t435x = 0x545444545454 := by simp only [t435x,plane_cat,List.length_append,t433xl,t434xl,t433x0,t433x1,t433x2,t434x0,t434x1,t434x2] <;> decide
private theorem t435x1 : plane 1 t435x = 0x1011101110111 := by simp only [t435x,plane_cat,List.length_append,t433xl,t434xl,t433x0,t433x1,t433x2,t434x0,t434x1,t434x2] <;> decide
private theorem t435x2 : plane 2 t435x = 0x100010001000 := by simp only [t435x,plane_cat,List.length_append,t433xl,t434xl,t433x0,t433x1,t433x2,t434x0,t434x1,t434x2] <;> decide
private def t436x : List ℕ := t432x ++ t435x
private theorem t436xl : t436x.length = 100 := by simp only [t436x,plane_cat,List.length_append,t432xl,t435xl,t432x0,t432x1,t432x2,t435x0,t435x1,t435x2] <;> decide
private theorem t436x0 : plane 0 t436x = 0x1515111515151114454544454 := by simp only [t436x,plane_cat,List.length_append,t432xl,t435xl,t432x0,t432x1,t432x2,t435x0,t435x1,t435x2] <;> decide
private theorem t436x1 : plane 1 t436x = 0x4044404440444045145101011 := by simp only [t436x,plane_cat,List.length_append,t432xl,t435xl,t432x0,t432x1,t432x2,t435x0,t435x1,t435x2] <;> decide
private theorem t436x2 : plane 2 t436x = 0x400040004000400000010100 := by simp only [t436x,plane_cat,List.length_append,t432xl,t435xl,t432x0,t432x1,t432x2,t435x0,t435x1,t435x2] <;> decide
private def t437x : List ℕ := t430x ++ t436x
private theorem t437xl : t437x.length = 201 := by simp only [t437x,plane_cat,List.length_append,t430xl,t436xl,t430x0,t430x1,t430x2,t436x0,t436x1,t436x2] <;> decide
private theorem t437x0 : plane 0 t437x = 0x2a2a222a2a2a22288a8a888a888a88a8a888a888a88a2a288a := by simp only [t437x,plane_cat,List.length_append,t430xl,t436xl,t430x0,t430x1,t430x2,t436x0,t436x1,t436x2] <;> decide
private theorem t437x1 : plane 1 t437x = 0x808880888088808a28a2020220222022202022022202888a28 := by simp only [t437x,plane_cat,List.length_append,t430xl,t436xl,t430x0,t430x1,t430x2,t436x0,t436x1,t436x2] <;> decide
private theorem t437x2 : plane 2 t437x = 0x8000800080008000000202002000200020200200020000000 := by simp only [t437x,plane_cat,List.length_append,t430xl,t436xl,t430x0,t430x1,t430x2,t436x0,t436x1,t436x2] <;> decide
private def t438x : List ℕ := t425x ++ t437x
private theorem t438xl : t438x.length = 402 := by simp only [t438x,plane_cat,List.length_append,t425xl,t437xl,t425x0,t425x1,t425x2,t437x0,t437x1,t437x2] <;> decide
private theorem t438x0 : plane 0 t438x = 0x5454445454544451151511151115115151115111511454511515111511515144545444544115151445454445441514454545 := by simp only [t438x,plane_cat,List.length_append,t425xl,t437xl,t425x0,t425x1,t425x2,t437x0,t437x1,t437x2] <;> decide
private theorem t438x1 : plane 1 t438x = 0x10111011101110114514404044044404440404404440511145144404441144451451101110451444514511011104445145111 := by simp only [t438x,plane_cat,List.length_append,t425xl,t437xl,t425x0,t425x1,t425x2,t437x0,t437x1,t437x2] <;> decide
private theorem t438x2 : plane 2 t438x = 0x1000100010001000000040400400040004040040004000000000040004000000000010001000000000000100010000000000 := by simp only [t438x,plane_cat,List.length_append,t425xl,t437xl,t425x0,t425x1,t425x2,t437x0,t437x1,t437x2] <;> decide
private def t439x : List ℕ := t417x ++ t438x
private theorem t439xl : t439x.length = 805 := by simp only [t439x,plane_cat,List.length_append,t417xl,t438xl,t417x0,t417x1,t417x2,t438x0,t438x1,t438x2] <;> decide
private theorem t439x0 : plane 0 t439x = 0x2a2a222a2a2a22288a8a888a888a88a8a888a888a88a2a288a8a888a88a8a8a22a2a222a208a8a8a22a2a222a20a8a22a2a288a2a2a2a288a8a888a8822a2a288a8a888a88a8a8a22a2a222a222a22a2a222a222a228a8a22a2a222a22a2a288a8a888a88 := by simp only [t439x,plane_cat,List.length_append,t417xl,t438xl,t417x0,t417x1,t417x2,t438x0,t438x1,t438x2] <;> decide
private theorem t439x1 : plane 1 t439x = 0x808880888088808a28a2020220222022202022022202888a28a22022208a2228a28880888228a2228a2888088822228a2888a2888a2888a28a22022208a2888a28a22022208a2228a28808088088808880808808880a2228a2888088822888a28a2202220 := by simp only [t439x,plane_cat,List.length_append,t417xl,t438xl,t417x0,t417x1,t417x2,t438x0,t438x1,t438x2] <;> decide
private theorem t439x2 : plane 2 t439x = 0x80008000800080000002020020002000202002000200000000002000200000000000800080000000000008000800000000000000000000000002000200000000000020002000000000080800800080008080080008000000000080008000000000020002 := by simp only [t439x,plane_cat,List.length_append,t417xl,t438xl,t417x0,t417x1,t417x2,t438x0,t438x1,t438x2] <;> decide
private def t440x : List ℕ := t391x ++ t439x
private theorem t440xl : t440x.length = 1611 := by simp only [t440x,plane_cat,List.length_append,t391xl,t439xl,t391x0,t391x1,t391x2,t439x0,t439x1,t439x2] <;> decide
private theorem t440x0 : plane 0 t440x = 0xa8a888a8a8a888a22a2a222a222a22a2a222a222a228a8a22a2a222a22a2a288a8a888a8822a2a288a8a888a882a288a8a8a228a8a8a8a22a2a222a208a8a8a22a2a222a22a2a288a8a888a888a88a8a888a888a88a2a288a8a888a88a8a8a22a2a222a208a8a8a22a2a222a20a8a22a2a288a2a2a2a288a8a888a8822a2a288a8a888a88a88a8a8a22a2a222a222a22a2a222a222a228a8a22a2a222a22a2a288a8a888a8822a2a288a8a888a882a288a8a8a228a8a8a8a22a2a222a208a8a8a22a2a222a22a2a288 := by simp only [t440x,plane_cat,List.length_append,t391xl,t439xl,t391x0,t391x1,t391x2,t439x0,t439x1,t439x2] <;> decide
private theorem t440x1 : plane 1 t440x = 0x20222022202220228a28808088088808880808808880a2228a2888088822888a28a22022208a2888a28a2202220888a28a2228a2228a2228a28880888228a2228a2888088822888a28a2020220222022202022022202888a28a22022208a2228a28880888228a2228a2888088822228a2888a2888a2888a28a22022208a2888a28a22022208a28a2228a28808088088808880808808880a2228a2888088822888a28a22022208a2888a28a2202220888a28a2228a2228a2228a28880888228a2228a2888088822888a2 := by simp only [t440x,plane_cat,List.length_append,t391xl,t439xl,t391x0,t391x1,t391x2,t439x0,t439x1,t439x2] <;> decide
private theorem t440x2 : plane 2 t440x = 0x200020002000200000008080080008000808008000800000000008000800000000002000200000000000020002000000000000000000000000008000800000000000080008000000000202002000200020200200020000000000200020000000000080008000000000000800080000000000000000000000000200020000000000002000200000000000008080080008000808008000800000000008000800000000002000200000000000020002000000000000000000000000008000800000000000080008000000 := by simp only [t440x,plane_cat,List.length_append,t391xl,t439xl,t391x0,t391x1,t391x2,t439x0,t439x1,t439x2] <;> decide
private def t441x : List ℕ := t341x ++ t440x
private theorem t441xl : t441x.length = 3223 := by simp only [t441x,plane_cat,List.length_append,t341xl,t440xl,t341x0,t341x1,t341x2,t440x0,t440x1,t440x2] <;> decide
private theorem t441x0 : plane 0 t441x = 0xa8a888a8a8a888a22a2a222a222a22a2a222a222a228a8a22a2a222a22a2a288a8a888a8822a2a288a8a888a882a288a8a8a228a8a8a8a22a2a222a208a8a8a22a2a222a22a2a288a8a888a888a88a8a888a888a88a2a288a8a888a88a8a8a22a2a222a208a8a8a22a2a222a20a8a22a2a288a2a2a2a288a8a888a8822a2a288a8a888a88a88a8a8a22a2a222a222a22a2a222a222a228a8a22a2a222a22a2a288a8a888a8822a2a288a8a888a882a288a8a8a228a8a8a8a22a2a222a208a8a8a22a2a222a22a2a288a8a8a222a22288a8a888a888a88a8a888a888a88a2a288a8a888a88a8a8a22a2a222a208a8a8a22a2a222a20a8a22a2a288a2a2a2a288a8a888a8822a2a288a8a888a88a8a8a22a2a222a222a22a2a222a222a228a8a22a2a222a22a2a288a8a888a8822a2a288a8a888a882a288a8a8a228a8a8a8a22a2a222a208a8a8a22a2a222a22a22a2a288a8a888a888a88a8a888a888a88a2a288a8a888a88a8a8a22a2a222a208a8a8a22a2a222a20a8a22a2a288a2a2a2a288a8a888a8822a2a288a8a888a88a8a8a22a2a := by simp only [t441x,plane_cat,List.length_append,t341xl,t440xl,t341x0,t341x1,t341x2,t440x0,t440x1,t440x2] <;> decide
private theorem t441x1 : plane 1 t441x = 0x20222022202220228a28808088088808880808808880a2228a2888088822888a28a22022208a2888a28a2202220888a28a2228a2228a2228a28880888228a2228a2888088822888a28a2020220222022202022022202888a28a22022208a2228a28880888228a2228a2888088822228a2888a2888a2888a28a22022208a2888a28a22022208a28a2228a28808088088808880808808880a2228a2888088822888a28a22022208a2888a28a2202220888a28a2228a2228a2228a28880888228a2228a2888088822888a28a2228088808a28a2020220222022202022022202888a28a22022208a2228a28880888228a2228a2888088822228a2888a2888a2888a28a22022208a2888a28a22022208a2228a28808088088808880808808880a2228a2888088822888a28a22022208a2888a28a2202220888a28a2228a2228a2228a28880888228a2228a28880888228a2888a28a2020220222022202022022202888a28a22022208a2228a28880888228a2228a2888088822228a2888a2888a2888a28a22022208a2888a28a22022208a2228a288 := by simp only [t441x,plane_cat,List.length_append,t341xl,t440xl,t341x0,t341x1,t341x2,t440x0,t440x1,t440x2] <;> decide
private theorem t441x2 : plane 2 t441x = 0x2000200020002000000080800800080008080080008000000000080008000000000020002000000000000200020000000000000000000000000080008000000000000800080000000002020020002000202002000200000000002000200000000000800080000000000008000800000000000000000000000002000200000000000020002000000000000080800800080008080080008000000000080008000000000020002000000000000200020000000000000000000000000080008000000000000800080000000000008000800000020200200020002020020002000000000020002000000000008000800000000000080008000000000000000000000000020002000000000000200020000000000808008000800080800800080000000000800080000000000200020000000000002000200000000000000000000000000800080000000000008000800000000000020200200020002020020002000000000020002000000000008000800000000000080008000000000000000000000000020002000000000000200020000000000 := by simp only [t441x,plane_cat,List.length_append,t341xl,t440xl,t341x0,t341x1,t341x2,t440x0,t440x1,t440x2] <;> decide
private def t442x : List ℕ := [3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 4, 0, 1, 0, 2]
private theorem t442xl : t442x.length = 25 := by decide
private theorem t442x0 : plane 0 t442x = 0x454545 := by decide
private theorem t442x1 : plane 1 t442x = 0x1045111 := by decide
private theorem t442x2 : plane 2 t442x = 0x100000 := by decide
private def t443x : List ℕ := t122x ++ t442x
private theorem t443xl : t443x.length = 51 := by simp only [t443x,plane_cat,List.length_append,t122xl,t442xl,t122x0,t122x1,t122x2,t442x0,t442x1,t442x2] <;> decide
private theorem t443x0 : plane 0 t443x = 0x1151514454545 := by simp only [t443x,plane_cat,List.length_append,t122xl,t442xl,t122x0,t122x1,t122x2,t442x0,t442x1,t442x2] <;> decide
private theorem t443x1 : plane 1 t443x = 0x4114445145111 := by simp only [t443x,plane_cat,List.length_append,t122xl,t442xl,t122x0,t122x1,t122x2,t442x0,t442x1,t442x2] <;> decide
private theorem t443x2 : plane 2 t443x = 0x400000000000 := by simp only [t443x,plane_cat,List.length_append,t122xl,t442xl,t122x0,t122x1,t122x2,t442x0,t442x1,t442x2] <;> decide
private def t444x : List ℕ := t318x ++ t320x
private theorem t444xl : t444x.length = 50 := by simp only [t444x,plane_cat,List.length_append,t318xl,t320xl,t318x0,t318x1,t318x2,t320x0,t320x1,t320x2] <;> decide
private theorem t444x0 : plane 0 t444x = 0xa8a22a2a222a := by simp only [t444x,plane_cat,List.length_append,t318xl,t320xl,t318x0,t318x1,t318x2,t320x0,t320x1,t320x2] <;> decide
private theorem t444x1 : plane 1 t444x = 0x22228a2888088 := by simp only [t444x,plane_cat,List.length_append,t318xl,t320xl,t318x0,t318x1,t318x2,t320x0,t320x1,t320x2] <;> decide
private theorem t444x2 : plane 2 t444x = 0x800 := by simp only [t444x,plane_cat,List.length_append,t318xl,t320xl,t318x0,t318x1,t318x2,t320x0,t320x1,t320x2] <;> decide
private def t445x : List ℕ := t443x ++ t444x
private theorem t445xl : t445x.length = 101 := by simp only [t445x,plane_cat,List.length_append,t443xl,t444xl,t443x0,t443x1,t443x2,t444x0,t444x1,t444x2] <;> decide
private theorem t445x0 : plane 0 t445x = 0x5451151511151151514454545 := by simp only [t445x,plane_cat,List.length_append,t443xl,t444xl,t443x0,t443x1,t443x2,t444x0,t444x1,t444x2] <;> decide
private theorem t445x1 : plane 1 t445x = 0x11114514440444114445145111 := by simp only [t445x,plane_cat,List.length_append,t443xl,t444xl,t443x0,t443x1,t443x2,t444x0,t444x1,t444x2] <;> decide
private theorem t445x2 : plane 2 t445x = 0x4000400000000000 := by simp only [t445x,plane_cat,List.length_append,t443xl,t444xl,t443x0,t443x1,t443x2,t444x0,t444x1,t444x2] <;> decide
private def t446x : List ℕ := [0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2]
private theorem t446xl : t446x.length = 26 := by decide
private theorem t446x0 : plane 0 t446x = 0xa8822a := by decide
private theorem t446x1 : plane 1 t446x = 0x22208a2 := by decide
private theorem t446x2 : plane 2 t446x = 0x2000 := by decide
private def t447x : List ℕ := t446x ++ t395x
private theorem t447xl : t447x.length = 51 := by simp only [t447x,plane_cat,List.length_append,t446xl,t395xl,t446x0,t446x1,t446x2,t395x0,t395x1,t395x2] <;> decide
private theorem t447x0 : plane 0 t447x = 0xa8a888a8822a := by simp only [t447x,plane_cat,List.length_append,t446xl,t395xl,t446x0,t446x1,t446x2,t395x0,t395x1,t395x2] <;> decide
private theorem t447x1 : plane 1 t447x = 0x28a22022208a2 := by simp only [t447x,plane_cat,List.length_append,t446xl,t395xl,t446x0,t446x1,t446x2,t395x0,t395x1,t395x2] <;> decide
private theorem t447x2 : plane 2 t447x = 0x20002000 := by simp only [t447x,plane_cat,List.length_append,t446xl,t395xl,t446x0,t446x1,t446x2,t395x0,t395x1,t395x2] <;> decide
private def t448x : List ℕ := [1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2]
private theorem t448xl : t448x.length = 25 := by decide
private theorem t448x0 : plane 0 t448x = 0x545451 := by decide
private theorem t448x1 : plane 1 t448x = 0x1451114 := by decide
private theorem t448x2 : plane 2 t448x = 0x0 := by decide
private def t449x : List ℕ := [0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0]
private theorem t449xl : t449x.length = 25 := by decide
private theorem t449x0 : plane 0 t449x = 0x288a2a := by decide
private theorem t449x1 : plane 1 t449x = 0x8a2888 := by decide
private theorem t449x2 : plane 2 t449x = 0x0 := by decide
private def t450x : List ℕ := t448x ++ t449x
private theorem t450xl : t450x.length = 50 := by simp only [t450x,plane_cat,List.length_append,t448xl,t449xl,t448x0,t448x1,t448x2,t449x0,t449x1,t449x2] <;> decide
private theorem t450x0 : plane 0 t450x = 0x511454545451 := by simp only [t450x,plane_cat,List.length_append,t448xl,t449xl,t448x0,t448x1,t448x2,t449x0,t449x1,t449x2] <;> decide
private theorem t450x1 : plane 1 t450x = 0x1145111451114 := by simp only [t450x,plane_cat,List.length_append,t448xl,t449xl,t448x0,t448x1,t448x2,t449x0,t449x1,t449x2] <;> decide
private theorem t450x2 : plane 2 t450x = 0x0 := by simp only [t450x,plane_cat,List.length_append,t448xl,t449xl,t448x0,t448x1,t448x2,t449x0,t449x1,t449x2] <;> decide
private def t451x : List ℕ := t447x ++ t450x
private theorem t451xl : t451x.length = 101 := by simp only [t451x,plane_cat,List.length_append,t447xl,t450xl,t447x0,t447x1,t447x2,t450x0,t450x1,t450x2] <;> decide
private theorem t451x0 : plane 0 t451x = 0x288a2a2a2a288a8a888a8822a := by simp only [t451x,plane_cat,List.length_append,t447xl,t450xl,t447x0,t447x1,t447x2,t450x0,t450x1,t450x2] <;> decide
private theorem t451x1 : plane 1 t451x = 0x8a2888a2888a28a22022208a2 := by simp only [t451x,plane_cat,List.length_append,t447xl,t450xl,t447x0,t447x1,t447x2,t450x0,t450x1,t450x2] <;> decide
private theorem t451x2 : plane 2 t451x = 0x20002000 := by simp only [t451x,plane_cat,List.length_append,t447xl,t450xl,t447x0,t447x1,t447x2,t450x0,t450x1,t450x2] <;> decide
private def t452x : List ℕ := t445x ++ t451x
private theorem t452xl : t452x.length = 202 := by simp only [t452x,plane_cat,List.length_append,t445xl,t451xl,t445x0,t445x1,t445x2,t451x0,t451x1,t451x2] <;> decide
private theorem t452x0 : plane 0 t452x = 0x51145454545115151115104545451151511151151514454545 := by simp only [t452x,plane_cat,List.length_append,t445xl,t451xl,t445x0,t445x1,t445x2,t451x0,t451x1,t451x2] <;> decide
private theorem t452x1 : plane 1 t452x = 0x114511145111451444044411451114514440444114445145111 := by simp only [t452x,plane_cat,List.length_append,t445xl,t451xl,t445x0,t445x1,t445x2,t451x0,t451x1,t451x2] <;> decide
private theorem t452x2 : plane 2 t452x = 0x400040000000000004000400000000000 := by simp only [t452x,plane_cat,List.length_append,t445xl,t451xl,t445x0,t445x1,t445x2,t451x0,t451x1,t451x2] <;> decide
private def t453x : List ℕ := [1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0]
private theorem t453xl : t453x.length = 26 := by decide
private theorem t453x0 : plane 0 t453x = 0x511515 := by decide
private theorem t453x1 : plane 1 t453x = 0x1145144 := by decide
private theorem t453x2 : plane 2 t453x = 0x0 := by decide
private def t454x : List ℕ := t453x ++ t385x
private theorem t454xl : t454x.length = 51 := by simp only [t454x,plane_cat,List.length_append,t453xl,t385xl,t453x0,t453x1,t453x2,t385x0,t385x1,t385x2] <;> decide
private theorem t454x0 : plane 0 t454x = 0x1151054511515 := by simp only [t454x,plane_cat,List.length_append,t453xl,t385xl,t453x0,t453x1,t453x2,t385x0,t385x1,t385x2] <;> decide
private theorem t454x1 : plane 1 t454x = 0x444111145144 := by simp only [t454x,plane_cat,List.length_append,t453xl,t385xl,t453x0,t453x1,t453x2,t385x0,t385x1,t385x2] <;> decide
private theorem t454x2 : plane 2 t454x = 0x4000400000000 := by simp only [t454x,plane_cat,List.length_append,t453xl,t385xl,t453x0,t453x1,t453x2,t385x0,t385x1,t385x2] <;> decide
private def t455x : List ℕ := t454x ++ t387x
private theorem t455xl : t455x.length = 101 := by simp only [t455x,plane_cat,List.length_append,t454xl,t387xl,t454x0,t454x1,t454x2,t387x0,t387x1,t387x2] <;> decide
private theorem t455x0 : plane 0 t455x = 0x4545451151511151054511515 := by simp only [t455x,plane_cat,List.length_append,t454xl,t387xl,t454x0,t454x1,t454x2,t387x0,t387x1,t387x2] <;> decide
private theorem t455x1 : plane 1 t455x = 0x11451114514440444111145144 := by simp only [t455x,plane_cat,List.length_append,t454xl,t387xl,t454x0,t454x1,t454x2,t387x0,t387x1,t387x2] <;> decide
private theorem t455x2 : plane 2 t455x = 0x4000400000000 := by simp only [t455x,plane_cat,List.length_append,t454xl,t387xl,t454x0,t454x1,t454x2,t387x0,t387x1,t387x2] <;> decide
private def t456x : List ℕ := t291x ++ t344x
private theorem t456xl : t456x.length = 50 := by simp only [t456x,plane_cat,List.length_append,t291xl,t344xl,t291x0,t291x1,t291x2,t344x0,t344x1,t344x2] <;> decide
private theorem t456x0 : plane 0 t456x = 0x2288a8a888a88 := by simp only [t456x,plane_cat,List.length_append,t291xl,t344xl,t291x0,t291x1,t291x2,t344x0,t344x1,t344x2] <;> decide
private theorem t456x1 : plane 1 t456x = 0x8a28a2202220 := by simp only [t456x,plane_cat,List.length_append,t291xl,t344xl,t291x0,t291x1,t291x2,t344x0,t344x1,t344x2] <;> decide
private theorem t456x2 : plane 2 t456x = 0x20002 := by simp only [t456x,plane_cat,List.length_append,t291xl,t344xl,t291x0,t291x1,t291x2,t344x0,t344x1,t344x2] <;> decide
private def t457x : List ℕ := [0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0]
private theorem t457xl : t457x.length = 25 := by decide
private theorem t457x0 : plane 0 t457x = 0xa88a8a := by decide
private theorem t457x1 : plane 1 t457x = 0x2208a2 := by decide
private theorem t457x2 : plane 2 t457x = 0x2000 := by decide
private def t458x : List ℕ := [2, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2]
private theorem t458xl : t458x.length = 25 := by decide
private theorem t458x0 : plane 0 t458x = 0x545444 := by decide
private theorem t458x1 : plane 1 t458x = 0x1451101 := by decide
private theorem t458x2 : plane 2 t458x = 0x10 := by decide
private def t459x : List ℕ := t457x ++ t458x
private theorem t459xl : t459x.length = 50 := by simp only [t459x,plane_cat,List.length_append,t457xl,t458xl,t457x0,t457x1,t457x2,t458x0,t458x1,t458x2] <;> decide
private theorem t459x0 : plane 0 t459x = 0xa8a888a88a8a := by simp only [t459x,plane_cat,List.length_append,t457xl,t458xl,t457x0,t457x1,t457x2,t458x0,t458x1,t458x2] <;> decide
private theorem t459x1 : plane 1 t459x = 0x28a22022208a2 := by simp only [t459x,plane_cat,List.length_append,t457xl,t458xl,t457x0,t457x1,t457x2,t458x0,t458x1,t458x2] <;> decide
private theorem t459x2 : plane 2 t459x = 0x20002000 := by simp only [t459x,plane_cat,List.length_append,t457xl,t458xl,t457x0,t457x1,t457x2,t458x0,t458x1,t458x2] <;> decide
private def t460x : List ℕ := t456x ++ t459x
private theorem t460xl : t460x.length = 100 := by simp only [t460x,plane_cat,List.length_append,t456xl,t459xl,t456x0,t456x1,t456x2,t459x0,t459x1,t459x2] <;> decide
private theorem t460x0 : plane 0 t460x = 0x2a2a222a22a2a288a8a888a88 := by simp only [t460x,plane_cat,List.length_append,t456xl,t459xl,t456x0,t456x1,t456x2,t459x0,t459x1,t459x2] <;> decide
private theorem t460x1 : plane 1 t460x = 0xa2888088822888a28a2202220 := by simp only [t460x,plane_cat,List.length_append,t456xl,t459xl,t456x0,t456x1,t456x2,t459x0,t459x1,t459x2] <;> decide
private theorem t460x2 : plane 2 t460x = 0x80008000000000020002 := by simp only [t460x,plane_cat,List.length_append,t456xl,t459xl,t456x0,t456x1,t456x2,t459x0,t459x1,t459x2] <;> decide
private def t461x : List ℕ := t455x ++ t460x
private theorem t461xl : t461x.length = 201 := by simp only [t461x,plane_cat,List.length_append,t455xl,t460xl,t455x0,t455x1,t455x2,t460x0,t460x1,t460x2] <;> decide
private theorem t461x0 : plane 0 t461x = 0x54544454454545115151115104545451151511151054511515 := by simp only [t461x,plane_cat,List.length_append,t455xl,t460xl,t455x0,t455x1,t455x2,t460x0,t460x1,t460x2] <;> decide
private theorem t461x1 : plane 1 t461x = 0x145110111045111451444044411451114514440444111145144 := by simp only [t461x,plane_cat,List.length_append,t455xl,t460xl,t455x0,t455x1,t455x2,t460x0,t460x1,t460x2] <;> decide
private theorem t461x2 : plane 2 t461x = 0x1000100000000000400040000000000004000400000000 := by simp only [t461x,plane_cat,List.length_append,t455xl,t460xl,t455x0,t455x1,t455x2,t460x0,t460x1,t460x2] <;> decide
private def t462x : List ℕ := t452x ++ t461x
private theorem t462xl : t462x.length = 403 := by simp only [t462x,plane_cat,List.length_append,t452xl,t461xl,t452x0,t452x1,t452x2,t461x0,t461x1,t461x2] <;> decide
private theorem t462x0 : plane 0 t462x = 0x15151115115151445454445441151514454544454415144545451145454545115151115104545451151511151151514454545 := by simp only [t462x,plane_cat,List.length_append,t452xl,t461xl,t452x0,t452x1,t452x2,t461x0,t461x1,t461x2] <;> decide
private theorem t462x1 : plane 1 t462x = 0x51444044411444514511011104514445145110111044451451114511145111451444044411451114514440444114445145111 := by simp only [t462x,plane_cat,List.length_append,t452xl,t461xl,t452x0,t452x1,t452x2,t461x0,t461x1,t461x2] <;> decide
private theorem t462x2 : plane 2 t462x = 0x400040000000000100010000000000001000100000000000000000000000000400040000000000004000400000000000 := by simp only [t462x,plane_cat,List.length_append,t452xl,t461xl,t452x0,t452x1,t452x2,t461x0,t461x1,t461x2] <;> decide
private def t463x : List ℕ := [0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 4, 0, 1]
private theorem t463xl : t463x.length = 26 := by decide
private theorem t463x0 : plane 0 t463x = 0x228a8a2 := by decide
private theorem t463x1 : plane 1 t463x = 0xa2228 := by decide
private theorem t463x2 : plane 2 t463x = 0x800000 := by decide
private def t464x : List ℕ := t463x ++ t281x
private theorem t464xl : t464x.length = 51 := by simp only [t464x,plane_cat,List.length_append,t463xl,t281xl,t463x0,t463x1,t463x2,t281x0,t281x1,t281x2] <;> decide
private theorem t464x0 : plane 0 t464x = 0x2a222a228a8a2 := by simp only [t464x,plane_cat,List.length_append,t463xl,t281xl,t463x0,t463x1,t463x2,t281x0,t281x1,t281x2] <;> decide
private theorem t464x1 : plane 1 t464x = 0x8808880a2228 := by simp only [t464x,plane_cat,List.length_append,t463xl,t281xl,t463x0,t463x1,t463x2,t281x0,t281x1,t281x2] <;> decide
private theorem t464x2 : plane 2 t464x = 0x8000800000 := by simp only [t464x,plane_cat,List.length_append,t463xl,t281xl,t463x0,t463x1,t463x2,t281x0,t281x1,t281x2] <;> decide
private def t465x : List ℕ := [4, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 4]
private theorem t465xl : t465x.length = 25 := by decide
private theorem t465x0 : plane 0 t465x = 0x545444 := by decide
private theorem t465x1 : plane 1 t465x = 0x111010 := by decide
private theorem t465x2 : plane 2 t465x = 0x1000101 := by decide
private def t466x : List ℕ := [0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0]
private theorem t466xl : t466x.length = 25 := by decide
private theorem t466x0 : plane 0 t466x = 0xa222a2 := by decide
private theorem t466x1 : plane 1 t466x = 0x880888 := by decide
private theorem t466x2 : plane 2 t466x = 0x8000 := by decide
private def t467x : List ℕ := t465x ++ t466x
private theorem t467xl : t467x.length = 50 := by simp only [t467x,plane_cat,List.length_append,t465xl,t466xl,t465x0,t465x1,t465x2,t466x0,t466x1,t466x2] <;> decide
private theorem t467x0 : plane 0 t467x = 0x1444544545444 := by simp only [t467x,plane_cat,List.length_append,t465xl,t466xl,t465x0,t465x1,t465x2,t466x0,t466x1,t466x2] <;> decide
private theorem t467x1 : plane 1 t467x = 0x1101110111010 := by simp only [t467x,plane_cat,List.length_append,t465xl,t466xl,t465x0,t465x1,t465x2,t466x0,t466x1,t466x2] <;> decide
private theorem t467x2 : plane 2 t467x = 0x10001000101 := by simp only [t467x,plane_cat,List.length_append,t465xl,t466xl,t465x0,t465x1,t465x2,t466x0,t466x1,t466x2] <;> decide
private def t468x : List ℕ := t464x ++ t467x
private theorem t468xl : t468x.length = 101 := by simp only [t468x,plane_cat,List.length_append,t464xl,t467xl,t464x0,t464x1,t464x2,t467x0,t467x1,t467x2] <;> decide
private theorem t468x0 : plane 0 t468x = 0xa222a22a2a222a222a228a8a2 := by simp only [t468x,plane_cat,List.length_append,t464xl,t467xl,t464x0,t464x1,t464x2,t467x0,t467x1,t467x2] <;> decide
private theorem t468x1 : plane 1 t468x = 0x88088808880808808880a2228 := by simp only [t468x,plane_cat,List.length_append,t464xl,t467xl,t464x0,t464x1,t464x2,t467x0,t467x1,t467x2] <;> decide
private theorem t468x2 : plane 2 t468x = 0x80008000808008000800000 := by simp only [t468x,plane_cat,List.length_append,t464xl,t467xl,t464x0,t464x1,t464x2,t467x0,t467x1,t467x2] <;> decide
private def t469x : List ℕ := [1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0]
private theorem t469xl : t469x.length = 26 := by decide
private theorem t469x0 : plane 0 t469x = 0x1515111 := by decide
private theorem t469x1 : plane 1 t469x = 0x1144040 := by decide
private theorem t469x2 : plane 2 t469x = 0x404 := by decide
private def t470x : List ℕ := t469x ++ t54x
private theorem t470xl : t470x.length = 51 := by simp only [t470x,plane_cat,List.length_append,t469xl,t54xl,t469x0,t469x1,t469x2,t54x0,t54x1,t54x2] <;> decide
private theorem t470x0 : plane 0 t470x = 0x5454511515111 := by simp only [t470x,plane_cat,List.length_append,t469xl,t54xl,t469x0,t469x1,t469x2,t54x0,t54x1,t54x2] <;> decide
private theorem t470x1 : plane 1 t470x = 0x4511145144040 := by simp only [t470x,plane_cat,List.length_append,t469xl,t54xl,t469x0,t469x1,t469x2,t54x0,t54x1,t54x2] <;> decide
private theorem t470x2 : plane 2 t470x = 0x404 := by simp only [t470x,plane_cat,List.length_append,t469xl,t54xl,t469x0,t469x1,t469x2,t54x0,t54x1,t54x2] <;> decide
private def t471x : List ℕ := [0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0]
private theorem t471xl : t471x.length = 25 := by decide
private theorem t471x0 : plane 0 t471x = 0xa88a88 := by decide
private theorem t471x1 : plane 1 t471x = 0x2208a2 := by decide
private theorem t471x2 : plane 2 t471x = 0x2000 := by decide
private def t472x : List ℕ := t471x ++ t458x
private theorem t472xl : t472x.length = 50 := by simp only [t472x,plane_cat,List.length_append,t471xl,t458xl,t471x0,t471x1,t471x2,t458x0,t458x1,t458x2] <;> decide
private theorem t472x0 : plane 0 t472x = 0xa8a888a88a88 := by simp only [t472x,plane_cat,List.length_append,t471xl,t458xl,t471x0,t471x1,t471x2,t458x0,t458x1,t458x2] <;> decide
private theorem t472x1 : plane 1 t472x = 0x28a22022208a2 := by simp only [t472x,plane_cat,List.length_append,t471xl,t458xl,t471x0,t471x1,t471x2,t458x0,t458x1,t458x2] <;> decide
private theorem t472x2 : plane 2 t472x = 0x20002000 := by simp only [t472x,plane_cat,List.length_append,t471xl,t458xl,t471x0,t471x1,t471x2,t458x0,t458x1,t458x2] <;> decide
private def t473x : List ℕ := t470x ++ t472x
private theorem t473xl : t473x.length = 101 := by simp only [t473x,plane_cat,List.length_append,t470xl,t472xl,t470x0,t470x1,t470x2,t472x0,t472x1,t472x2] <;> decide
private theorem t473x0 : plane 0 t473x = 0x5454445445445454511515111 := by simp only [t473x,plane_cat,List.length_append,t470xl,t472xl,t470x0,t470x1,t470x2,t472x0,t472x1,t472x2] <;> decide
private theorem t473x1 : plane 1 t473x = 0x14511011104514511145144040 := by simp only [t473x,plane_cat,List.length_append,t470xl,t472xl,t470x0,t470x1,t470x2,t472x0,t472x1,t472x2] <;> decide
private theorem t473x2 : plane 2 t473x = 0x100010000000000000404 := by simp only [t473x,plane_cat,List.length_append,t470xl,t472xl,t470x0,t470x1,t470x2,t472x0,t472x1,t472x2] <;> decide
private def t474x : List ℕ := t468x ++ t473x
private theorem t474xl : t474x.length = 202 := by simp only [t474x,plane_cat,List.length_append,t468xl,t473xl,t468x0,t468x1,t468x2,t473x0,t473x1,t473x2] <;> decide
private theorem t474x0 : plane 0 t474x = 0xa8a888a88a88a8a8a22a2a222a222a22a2a222a222a228a8a2 := by simp only [t474x,plane_cat,List.length_append,t468xl,t473xl,t468x0,t468x1,t468x2,t473x0,t473x1,t473x2] <;> decide
private theorem t474x1 : plane 1 t474x = 0x28a22022208a28a2228a28808088088808880808808880a2228 := by simp only [t474x,plane_cat,List.length_append,t468xl,t473xl,t468x0,t468x1,t468x2,t473x0,t473x1,t473x2] <;> decide
private theorem t474x2 : plane 2 t474x = 0x2000200000000000008080080008000808008000800000 := by simp only [t474x,plane_cat,List.length_append,t468xl,t473xl,t468x0,t468x1,t468x2,t473x0,t473x1,t473x2] <;> decide
private def t475x : List ℕ := [0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2]
private theorem t475xl : t475x.length = 26 := by decide
private theorem t475x0 : plane 0 t475x = 0xa8a8a2 := by decide
private theorem t475x1 : plane 1 t475x = 0x28a2228 := by decide
private theorem t475x2 : plane 2 t475x = 0x0 := by decide
private def t476x : List ℕ := [0, 1, 0, 2, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0]
private theorem t476xl : t476x.length = 25 := by decide
private theorem t476x0 : plane 0 t476x = 0x88a882 := by decide
private theorem t476x1 : plane 1 t476x = 0x22208 := by decide
private theorem t476x2 : plane 2 t476x = 0x200020 := by decide
private def t477x : List ℕ := t475x ++ t476x
private theorem t477xl : t477x.length = 51 := by simp only [t477x,plane_cat,List.length_append,t475xl,t476xl,t475x0,t475x1,t475x2,t476x0,t476x1,t476x2] <;> decide
private theorem t477x0 : plane 0 t477x = 0x222a208a8a8a2 := by simp only [t477x,plane_cat,List.length_append,t475xl,t476xl,t475x0,t475x1,t475x2,t476x0,t476x1,t476x2] <;> decide
private theorem t477x1 : plane 1 t477x = 0x888228a2228 := by simp only [t477x,plane_cat,List.length_append,t475xl,t476xl,t475x0,t475x1,t475x2,t476x0,t476x1,t476x2] <;> decide
private theorem t477x2 : plane 2 t477x = 0x800080000000 := by simp only [t477x,plane_cat,List.length_append,t475xl,t476xl,t475x0,t475x1,t475x2,t476x0,t476x1,t476x2] <;> decide
private def t478x : List ℕ := [2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1]
private theorem t478xl : t478x.length = 25 := by decide
private theorem t478x0 : plane 0 t478x = 0x1445454 := by decide
private theorem t478x1 : plane 1 t478x = 0x514511 := by decide
private theorem t478x2 : plane 2 t478x = 0x0 := by decide
private def t479x : List ℕ := [0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 3, 0, 1, 0]
private theorem t479xl : t479x.length = 25 := by decide
private theorem t479x0 : plane 0 t479x = 0xa8a8a8 := by decide
private theorem t479x1 : plane 1 t479x = 0x228a22 := by decide
private theorem t479x2 : plane 2 t479x = 0x0 := by decide
private def t480x : List ℕ := t478x ++ t479x
private theorem t480xl : t480x.length = 50 := by simp only [t480x,plane_cat,List.length_append,t478xl,t479xl,t478x0,t478x1,t478x2,t479x0,t479x1,t479x2] <;> decide
private theorem t480x0 : plane 0 t480x = 0x1515151445454 := by simp only [t480x,plane_cat,List.length_append,t478xl,t479xl,t478x0,t478x1,t478x2,t479x0,t479x1,t479x2] <;> decide
private theorem t480x1 : plane 1 t480x = 0x451444514511 := by simp only [t480x,plane_cat,List.length_append,t478xl,t479xl,t478x0,t478x1,t478x2,t479x0,t479x1,t479x2] <;> decide
private theorem t480x2 : plane 2 t480x = 0x0 := by simp only [t480x,plane_cat,List.length_append,t478xl,t479xl,t478x0,t478x1,t478x2,t479x0,t479x1,t479x2] <;> decide
private def t481x : List ℕ := t477x ++ t480x
private theorem t481xl : t481x.length = 101 := by simp only [t481x,plane_cat,List.length_append,t477xl,t480xl,t477x0,t477x1,t477x2,t480x0,t480x1,t480x2] <;> decide
private theorem t481x0 : plane 0 t481x = 0xa8a8a8a22a2a222a208a8a8a2 := by simp only [t481x,plane_cat,List.length_append,t477xl,t480xl,t477x0,t477x1,t477x2,t480x0,t480x1,t480x2] <;> decide
private theorem t481x1 : plane 1 t481x = 0x228a2228a28880888228a2228 := by simp only [t481x,plane_cat,List.length_append,t477xl,t480xl,t477x0,t477x1,t477x2,t480x0,t480x1,t480x2] <;> decide
private theorem t481x2 : plane 2 t481x = 0x800080000000 := by simp only [t481x,plane_cat,List.length_append,t477xl,t480xl,t477x0,t477x1,t477x2,t480x0,t480x1,t480x2] <;> decide
private def t482x : List ℕ := [2, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2]
private theorem t482xl : t482x.length = 25 := by decide
private theorem t482x0 : plane 0 t482x = 0x545114 := by decide
private theorem t482x1 : plane 1 t482x = 0x1111451 := by decide
private theorem t482x2 : plane 2 t482x = 0x0 := by decide
private def t483x : List ℕ := t482x ++ t254x
private theorem t483xl : t483x.length = 50 := by simp only [t483x,plane_cat,List.length_append,t482xl,t254xl,t482x0,t482x1,t482x2,t254x0,t254x1,t254x2] <;> decide
private theorem t483x0 : plane 0 t483x = 0x1514454545114 := by simp only [t483x,plane_cat,List.length_append,t482xl,t254xl,t482x0,t482x1,t482x2,t254x0,t254x1,t254x2] <;> decide
private theorem t483x1 : plane 1 t483x = 0x445145111451 := by simp only [t483x,plane_cat,List.length_append,t482xl,t254xl,t482x0,t482x1,t482x2,t254x0,t254x1,t254x2] <;> decide
private theorem t483x2 : plane 2 t483x = 0x0 := by simp only [t483x,plane_cat,List.length_append,t482xl,t254xl,t482x0,t482x1,t482x2,t254x0,t254x1,t254x2] <;> decide
private def t484x : List ℕ := [2, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1]
private theorem t484xl : t484x.length = 25 := by decide
private theorem t484x0 : plane 0 t484x = 0x1111510 := by decide
private theorem t484x1 : plane 1 t484x = 0x404441 := by decide
private theorem t484x2 : plane 2 t484x = 0x40004 := by decide
private def t485x : List ℕ := t484x ++ t16x
private theorem t485xl : t485x.length = 50 := by simp only [t485x,plane_cat,List.length_append,t484xl,t16xl,t484x0,t484x1,t484x2,t16x0,t16x1,t16x2] <;> decide
private theorem t485x0 : plane 0 t485x = 0x511515111510 := by simp only [t485x,plane_cat,List.length_append,t484xl,t16xl,t484x0,t484x1,t484x2,t16x0,t16x1,t16x2] <;> decide
private theorem t485x1 : plane 1 t485x = 0x1145144404441 := by simp only [t485x,plane_cat,List.length_append,t484xl,t16xl,t484x0,t484x1,t484x2,t16x0,t16x1,t16x2] <;> decide
private theorem t485x2 : plane 2 t485x = 0x40004 := by simp only [t485x,plane_cat,List.length_append,t484xl,t16xl,t484x0,t484x1,t484x2,t16x0,t16x1,t16x2] <;> decide
private def t486x : List ℕ := t483x ++ t485x
private theorem t486xl : t486x.length = 100 := by simp only [t486x,plane_cat,List.length_append,t483xl,t485xl,t483x0,t483x1,t483x2,t485x0,t485x1,t485x2] <;> decide
private theorem t486x0 : plane 0 t486x = 0x1445454445441514454545114 := by simp only [t486x,plane_cat,List.length_append,t483xl,t485xl,t483x0,t483x1,t483x2,t485x0,t485x1,t485x2] <;> decide
private theorem t486x1 : plane 1 t486x = 0x4514511011104445145111451 := by simp only [t486x,plane_cat,List.length_append,t483xl,t485xl,t483x0,t483x1,t483x2,t485x0,t485x1,t485x2] <;> decide
private theorem t486x2 : plane 2 t486x = 0x100010000000000000 := by simp only [t486x,plane_cat,List.length_append,t483xl,t485xl,t483x0,t483x1,t483x2,t485x0,t485x1,t485x2] <;> decide
private def t487x : List ℕ := t481x ++ t486x
private theorem t487xl : t487x.length = 201 := by simp only [t487x,plane_cat,List.length_append,t481xl,t486xl,t481x0,t481x1,t481x2,t486x0,t486x1,t486x2] <;> decide
private theorem t487x0 : plane 0 t487x = 0x288a8a888a882a288a8a8a228a8a8a8a22a2a222a208a8a8a2 := by simp only [t487x,plane_cat,List.length_append,t481xl,t486xl,t481x0,t481x1,t481x2,t486x0,t486x1,t486x2] <;> decide
private theorem t487x1 : plane 1 t487x = 0x8a28a2202220888a28a2228a2228a2228a28880888228a2228 := by simp only [t487x,plane_cat,List.length_append,t481xl,t486xl,t481x0,t481x1,t481x2,t486x0,t486x1,t486x2] <;> decide
private theorem t487x2 : plane 2 t487x = 0x2000200000000000000000000000000800080000000 := by simp only [t487x,plane_cat,List.length_append,t481xl,t486xl,t481x0,t481x1,t481x2,t486x0,t486x1,t486x2] <;> decide
private def t488x : List ℕ := t474x ++ t487x
private theorem t488xl : t488x.length = 403 := by simp only [t488x,plane_cat,List.length_append,t474xl,t487xl,t474x0,t474x1,t474x2,t487x0,t487x1,t487x2] <;> decide
private theorem t488x0 : plane 0 t488x = 0xa22a2a222a20a8a22a2a288a2a2a2a288a8a888a8822a2a288a8a888a88a88a8a8a22a2a222a222a22a2a222a222a228a8a2 := by simp only [t488x,plane_cat,List.length_append,t474xl,t487xl,t474x0,t474x1,t474x2,t487x0,t487x1,t487x2] <;> decide
private theorem t488x1 : plane 1 t488x = 0x228a2888088822228a2888a2888a2888a28a22022208a2888a28a22022208a28a2228a28808088088808880808808880a2228 := by simp only [t488x,plane_cat,List.length_append,t474xl,t487xl,t474x0,t474x1,t474x2,t487x0,t487x1,t487x2] <;> decide
private theorem t488x2 : plane 2 t488x = 0x800080000000000000000000000000200020000000000002000200000000000008080080008000808008000800000 := by simp only [t488x,plane_cat,List.length_append,t474xl,t487xl,t474x0,t474x1,t474x2,t487x0,t487x1,t487x2] <;> decide
private def t489x : List ℕ := t462x ++ t488x
private theorem t489xl : t489x.length = 806 := by simp only [t489x,plane_cat,List.length_append,t462xl,t488xl,t462x0,t462x1,t462x2,t488x0,t488x1,t488x2] <;> decide
private theorem t489x0 : plane 0 t489x = 0x511515111510545115151445151515144545444544115151445454445445445454511515111511151151511151115114545115151115115151445454445441151514454544454415144545451145454545115151115104545451151511151151514454545 := by simp only [t489x,plane_cat,List.length_append,t462xl,t488xl,t462x0,t462x1,t462x2,t488x0,t488x1,t488x2] <;> decide
private theorem t489x1 : plane 1 t489x = 0x1145144404441111451444514445144451451101110451444514511011104514511145144040440444044404044044405111451444044411444514511011104514445145110111044451451114511145111451444044411451114514440444114445145111 := by simp only [t489x,plane_cat,List.length_append,t462xl,t488xl,t462x0,t462x1,t462x2,t488x0,t488x1,t488x2] <;> decide
private theorem t489x2 : plane 2 t489x = 0x40004000000000000000000000000010001000000000000100010000000000000404004000400040400400040000000000400040000000000100010000000000001000100000000000000000000000000400040000000000004000400000000000 := by simp only [t489x,plane_cat,List.length_append,t462xl,t488xl,t462x0,t462x1,t462x2,t488x0,t488x1,t488x2] <;> decide
private def t490x : List ℕ := [1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 4, 0, 1, 0, 2, 0]
private theorem t490xl : t490x.length = 26 := by decide
private theorem t490x0 : plane 0 t490x = 0x411515 := by decide
private theorem t490x1 : plane 1 t490x = 0x1045144 := by decide
private theorem t490x2 : plane 2 t490x = 0x100000 := by decide
private def t491x : List ℕ := t490x ++ t361x
private theorem t491xl : t491x.length = 51 := by simp only [t491x,plane_cat,List.length_append,t490xl,t361xl,t490x0,t490x1,t490x2,t361x0,t361x1,t361x2] <;> decide
private theorem t491x0 : plane 0 t491x = 0x4544454411515 := by simp only [t491x,plane_cat,List.length_append,t490xl,t361xl,t490x0,t490x1,t490x2,t361x0,t361x1,t361x2] <;> decide
private theorem t491x1 : plane 1 t491x = 0x5110111045144 := by simp only [t491x,plane_cat,List.length_append,t490xl,t361xl,t490x0,t490x1,t490x2,t361x0,t361x1,t361x2] <;> decide
private theorem t491x2 : plane 2 t491x = 0x1000100000 := by simp only [t491x,plane_cat,List.length_append,t490xl,t361xl,t490x0,t490x1,t490x2,t361x0,t361x1,t361x2] <;> decide
private def t492x : List ℕ := [3, 0, 1, 0, 3, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1]
private theorem t492xl : t492x.length = 25 := by decide
private theorem t492x0 : plane 0 t492x = 0x1115115 := by decide
private theorem t492x1 : plane 1 t492x = 0x44411 := by decide
private theorem t492x2 : plane 2 t492x = 0x400040 := by decide
private def t493x : List ℕ := t74x ++ t492x
private theorem t493xl : t493x.length = 50 := by simp only [t493x,plane_cat,List.length_append,t74xl,t492xl,t74x0,t74x1,t74x2,t492x0,t492x1,t492x2] <;> decide
private theorem t493x0 : plane 0 t493x = 0x222a22a2a288a := by simp only [t493x,plane_cat,List.length_append,t74xl,t492xl,t74x0,t74x1,t74x2,t492x0,t492x1,t492x2] <;> decide
private theorem t493x1 : plane 1 t493x = 0x88822888a28 := by simp only [t493x,plane_cat,List.length_append,t74xl,t492xl,t74x0,t74x1,t74x2,t492x0,t492x1,t492x2] <;> decide
private theorem t493x2 : plane 2 t493x = 0x800080000000 := by simp only [t493x,plane_cat,List.length_append,t74xl,t492xl,t74x0,t74x1,t74x2,t492x0,t492x1,t492x2] <;> decide
private def t494x : List ℕ := t491x ++ t493x
private theorem t494xl : t494x.length = 101 := by simp only [t494x,plane_cat,List.length_append,t491xl,t493xl,t491x0,t491x1,t491x2,t493x0,t493x1,t493x2] <;> decide
private theorem t494x0 : plane 0 t494x = 0x11151151514454544454411515 := by simp only [t494x,plane_cat,List.length_append,t491xl,t493xl,t491x0,t491x1,t491x2,t493x0,t493x1,t493x2] <;> decide
private theorem t494x1 : plane 1 t494x = 0x444114445145110111045144 := by simp only [t494x,plane_cat,List.length_append,t491xl,t493xl,t491x0,t491x1,t491x2,t493x0,t493x1,t493x2] <;> decide
private theorem t494x2 : plane 2 t494x = 0x4000400000000001000100000 := by simp only [t494x,plane_cat,List.length_append,t491xl,t493xl,t491x0,t491x1,t491x2,t493x0,t493x1,t493x2] <;> decide
private def t495x : List ℕ := [0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1]
private theorem t495xl : t495x.length = 26 := by decide
private theorem t495x0 : plane 0 t495x = 0x288a8a8 := by decide
private theorem t495x1 : plane 1 t495x = 0xa28a22 := by decide
private theorem t495x2 : plane 2 t495x = 0x0 := by decide
private def t496x : List ℕ := [0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0]
private theorem t496xl : t496x.length = 25 := by decide
private theorem t496x0 : plane 0 t496x = 0xa228a8 := by decide
private theorem t496x1 : plane 1 t496x = 0x880a22 := by decide
private theorem t496x2 : plane 2 t496x = 0x8000 := by decide
private def t497x : List ℕ := t495x ++ t496x
private theorem t497xl : t497x.length = 51 := by simp only [t497x,plane_cat,List.length_append,t495xl,t496xl,t495x0,t495x1,t495x2,t496x0,t496x1,t496x2] <;> decide
private theorem t497x0 : plane 0 t497x = 0x288a2a288a8a8 := by simp only [t497x,plane_cat,List.length_append,t495xl,t496xl,t495x0,t495x1,t495x2,t496x0,t496x1,t496x2] <;> decide
private theorem t497x1 : plane 1 t497x = 0x2202888a28a22 := by simp only [t497x,plane_cat,List.length_append,t495xl,t496xl,t495x0,t495x1,t495x2,t496x0,t496x1,t496x2] <;> decide
private theorem t497x2 : plane 2 t497x = 0x20000000000 := by simp only [t497x,plane_cat,List.length_append,t495xl,t496xl,t495x0,t495x1,t495x2,t496x0,t496x1,t496x2] <;> decide
private def t498x : List ℕ := [1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1]
private theorem t498xl : t498x.length = 25 := by decide
private theorem t498x0 : plane 0 t498x = 0x1115111 := by decide
private theorem t498x1 : plane 1 t498x = 0x404404 := by decide
private theorem t498x2 : plane 2 t498x = 0x40040 := by decide
private def t499x : List ℕ := [0, 4, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0]
private theorem t499xl : t499x.length = 25 := by decide
private theorem t499x0 : plane 0 t499x = 0x88a8a8 := by decide
private theorem t499x1 : plane 1 t499x = 0x202220 := by decide
private theorem t499x2 : plane 2 t499x = 0x20002 := by decide
private def t500x : List ℕ := t498x ++ t499x
private theorem t500xl : t500x.length = 50 := by simp only [t500x,plane_cat,List.length_append,t498xl,t499xl,t498x0,t498x1,t498x2,t499x0,t499x1,t499x2] <;> decide
private theorem t500x0 : plane 0 t500x = 0x1115151115111 := by simp only [t500x,plane_cat,List.length_append,t498xl,t499xl,t498x0,t498x1,t498x2,t499x0,t499x1,t499x2] <;> decide
private theorem t500x1 : plane 1 t500x = 0x404440404404 := by simp only [t500x,plane_cat,List.length_append,t498xl,t499xl,t498x0,t498x1,t498x2,t499x0,t499x1,t499x2] <;> decide
private theorem t500x2 : plane 2 t500x = 0x40004040040 := by simp only [t500x,plane_cat,List.length_append,t498xl,t499xl,t498x0,t498x1,t498x2,t499x0,t499x1,t499x2] <;> decide
private def t501x : List ℕ := t497x ++ t500x
private theorem t501xl : t501x.length = 101 := by simp only [t501x,plane_cat,List.length_append,t497xl,t500xl,t497x0,t497x1,t497x2,t500x0,t500x1,t500x2] <;> decide
private theorem t501x0 : plane 0 t501x = 0x88a8a888a888a88a2a288a8a8 := by simp only [t501x,plane_cat,List.length_append,t497xl,t500xl,t497x0,t497x1,t497x2,t500x0,t500x1,t500x2] <;> decide
private theorem t501x1 : plane 1 t501x = 0x2022202022022202888a28a22 := by simp only [t501x,plane_cat,List.length_append,t497xl,t500xl,t497x0,t497x1,t497x2,t500x0,t500x1,t500x2] <;> decide
private theorem t501x2 : plane 2 t501x = 0x200020200200020000000000 := by simp only [t501x,plane_cat,List.length_append,t497xl,t500xl,t497x0,t497x1,t497x2,t500x0,t500x1,t500x2] <;> decide
private def t502x : List ℕ := t494x ++ t501x
private theorem t502xl : t502x.length = 202 := by simp only [t502x,plane_cat,List.length_append,t494xl,t501xl,t494x0,t494x1,t494x2,t501x0,t501x1,t501x2] <;> decide
private theorem t502x0 : plane 0 t502x = 0x111515111511151145451151511151151514454544454411515 := by simp only [t502x,plane_cat,List.length_append,t494xl,t501xl,t494x0,t494x1,t494x2,t501x0,t501x1,t501x2] <;> decide
private theorem t502x1 : plane 1 t502x = 0x40444040440444051114514440444114445145110111045144 := by simp only [t502x,plane_cat,List.length_append,t494xl,t501xl,t494x0,t494x1,t494x2,t501x0,t501x1,t501x2] <;> decide
private theorem t502x2 : plane 2 t502x = 0x4000404004000400000000004000400000000001000100000 := by simp only [t502x,plane_cat,List.length_append,t494xl,t501xl,t494x0,t494x1,t494x2,t501x0,t501x1,t501x2] <;> decide
private def t503x : List ℕ := [3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 4, 0, 1, 0, 2, 0]
private theorem t503xl : t503x.length = 26 := by decide
private theorem t503x0 : plane 0 t503x = 0x454445 := by decide
private theorem t503x1 : plane 1 t503x = 0x1011011 := by decide
private theorem t503x2 : plane 2 t503x = 0x100100 := by decide
private def t504x : List ℕ := [1, 0, 4, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3]
private theorem t504xl : t504x.length = 25 := by decide
private theorem t504x0 : plane 0 t504x = 0x1115151 := by decide
private theorem t504x1 : plane 1 t504x = 0x1451440 := by decide
private theorem t504x2 : plane 2 t504x = 0x4 := by decide
private def t505x : List ℕ := t503x ++ t504x
private theorem t505xl : t505x.length = 51 := by simp only [t505x,plane_cat,List.length_append,t503xl,t504xl,t503x0,t503x1,t503x2,t504x0,t504x1,t504x2] <;> decide
private theorem t505x0 : plane 0 t505x = 0x4454544454445 := by simp only [t505x,plane_cat,List.length_append,t503xl,t504xl,t503x0,t503x1,t503x2,t504x0,t504x1,t504x2] <;> decide
private theorem t505x1 : plane 1 t505x = 0x5145101011011 := by simp only [t505x,plane_cat,List.length_append,t503xl,t504xl,t503x0,t503x1,t503x2,t504x0,t504x1,t504x2] <;> decide
private theorem t505x2 : plane 2 t505x = 0x10100100 := by simp only [t505x,plane_cat,List.length_append,t503xl,t504xl,t503x0,t503x1,t503x2,t504x0,t504x1,t504x2] <;> decide
private def t506x : List ℕ := t505x ++ t423x
private theorem t506xl : t506x.length = 101 := by simp only [t506x,plane_cat,List.length_append,t505xl,t423xl,t505x0,t505x1,t505x2,t423x0,t423x1,t423x2] <;> decide
private theorem t506x0 : plane 0 t506x = 0x11511151151514454544454445 := by simp only [t506x,plane_cat,List.length_append,t505xl,t423xl,t505x0,t505x1,t505x2,t423x0,t423x1,t423x2] <;> decide
private theorem t506x1 : plane 1 t506x = 0x14440444114445145101011011 := by simp only [t506x,plane_cat,List.length_append,t505xl,t423xl,t505x0,t505x1,t505x2,t423x0,t423x1,t423x2] <;> decide
private theorem t506x2 : plane 2 t506x = 0x4000400000000010100100 := by simp only [t506x,plane_cat,List.length_append,t505xl,t423xl,t505x0,t505x1,t505x2,t423x0,t423x1,t423x2] <;> decide
private def t507x : List ℕ := [3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2]
private theorem t507xl : t507x.length = 25 := by decide
private theorem t507x0 : plane 0 t507x = 0x544115 := by decide
private theorem t507x1 : plane 1 t507x = 0x1110451 := by decide
private theorem t507x2 : plane 2 t507x = 0x1000 := by decide
private def t508x : List ℕ := t74x ++ t507x
private theorem t508xl : t508x.length = 50 := by simp only [t508x,plane_cat,List.length_append,t74xl,t507xl,t74x0,t74x1,t74x2,t507x0,t507x1,t507x2] <;> decide
private theorem t508x0 : plane 0 t508x = 0xa8822a2a288a := by simp only [t508x,plane_cat,List.length_append,t74xl,t507xl,t74x0,t74x1,t74x2,t507x0,t507x1,t507x2] <;> decide
private theorem t508x1 : plane 1 t508x = 0x22208a2888a28 := by simp only [t508x,plane_cat,List.length_append,t74xl,t507xl,t74x0,t74x1,t74x2,t507x0,t507x1,t507x2] <;> decide
private theorem t508x2 : plane 2 t508x = 0x2000000000 := by simp only [t508x,plane_cat,List.length_append,t74xl,t507xl,t74x0,t74x1,t74x2,t507x0,t507x1,t507x2] <;> decide
private def t509x : List ℕ := t395x ++ t448x
private theorem t509xl : t509x.length = 50 := by simp only [t509x,plane_cat,List.length_append,t395xl,t448xl,t395x0,t395x1,t395x2,t448x0,t448x1,t448x2] <;> decide
private theorem t509x0 : plane 0 t509x = 0xa8a8a22a2a22 := by simp only [t509x,plane_cat,List.length_append,t395xl,t448xl,t395x0,t395x1,t395x2,t448x0,t448x1,t448x2] <;> decide
private theorem t509x1 : plane 1 t509x = 0x28a2228a28880 := by simp only [t509x,plane_cat,List.length_append,t395xl,t448xl,t395x0,t395x1,t395x2,t448x0,t448x1,t448x2] <;> decide
private theorem t509x2 : plane 2 t509x = 0x8 := by simp only [t509x,plane_cat,List.length_append,t395xl,t448xl,t395x0,t395x1,t395x2,t448x0,t448x1,t448x2] <;> decide
private def t510x : List ℕ := t508x ++ t509x
private theorem t510xl : t510x.length = 100 := by simp only [t510x,plane_cat,List.length_append,t508xl,t509xl,t508x0,t508x1,t508x2,t509x0,t509x1,t509x2] <;> decide
private theorem t510x0 : plane 0 t510x = 0x2a2a288a8a888a8822a2a288a := by simp only [t510x,plane_cat,List.length_append,t508xl,t509xl,t508x0,t508x1,t508x2,t509x0,t509x1,t509x2] <;> decide
private theorem t510x1 : plane 1 t510x = 0xa2888a28a22022208a2888a28 := by simp only [t510x,plane_cat,List.length_append,t508xl,t509xl,t508x0,t508x1,t508x2,t509x0,t509x1,t509x2] <;> decide
private theorem t510x2 : plane 2 t510x = 0x20002000000000 := by simp only [t510x,plane_cat,List.length_append,t508xl,t509xl,t508x0,t508x1,t508x2,t509x0,t509x1,t509x2] <;> decide
private def t511x : List ℕ := t506x ++ t510x
private theorem t511xl : t511x.length = 201 := by simp only [t511x,plane_cat,List.length_append,t506xl,t510xl,t506x0,t506x1,t506x2,t510x0,t510x1,t510x2] <;> decide
private theorem t511x0 : plane 0 t511x = 0x54545115151115104545451151511151151514454544454445 := by simp only [t511x,plane_cat,List.length_append,t506xl,t510xl,t506x0,t506x1,t506x2,t510x0,t510x1,t510x2] <;> decide
private theorem t511x1 : plane 1 t511x = 0x145111451444044411451114514440444114445145101011011 := by simp only [t511x,plane_cat,List.length_append,t506xl,t510xl,t506x0,t506x1,t506x2,t510x0,t510x1,t510x2] <;> decide
private theorem t511x2 : plane 2 t511x = 0x400040000000000004000400000000010100100 := by simp only [t511x,plane_cat,List.length_append,t506xl,t510xl,t506x0,t506x1,t506x2,t510x0,t510x1,t510x2] <;> decide
private def t512x : List ℕ := t502x ++ t511x
private theorem t512xl : t512x.length = 403 := by simp only [t512x,plane_cat,List.length_append,t502xl,t511xl,t502x0,t502x1,t502x2,t511x0,t511x1,t511x2] <;> decide
private theorem t512x0 : plane 0 t512x = 0x15151445454445441151514454544454454545115151115111511515111511151145451151511151151514454544454411515 := by simp only [t512x,plane_cat,List.length_append,t502xl,t511xl,t502x0,t502x1,t502x2,t511x0,t511x1,t511x2] <;> decide
private theorem t512x1 : plane 1 t512x = 0x51444514511011104514445145110111045111451440404404440444040440444051114514440444114445145110111045144 := by simp only [t512x,plane_cat,List.length_append,t502xl,t511xl,t502x0,t502x1,t502x2,t511x0,t511x1,t511x2] <;> decide
private theorem t512x2 : plane 2 t512x = 0x100010000000000001000100000000004040040004000404004000400000000004000400000000001000100000 := by simp only [t512x,plane_cat,List.length_append,t502xl,t511xl,t502x0,t502x1,t502x2,t511x0,t511x1,t511x2] <;> decide
private def t513x : List ℕ := [0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1]
private theorem t513xl : t513x.length = 26 := by decide
private theorem t513x0 : plane 0 t513x = 0x2288a2a := by decide
private theorem t513x1 : plane 1 t513x = 0x8a2888 := by decide
private theorem t513x2 : plane 2 t513x = 0x0 := by decide
private def t514x : List ℕ := t513x ++ t16x
private theorem t514xl : t514x.length = 51 := by simp only [t514x,plane_cat,List.length_append,t513xl,t16xl,t513x0,t513x1,t513x2,t16x0,t16x1,t16x2] <;> decide
private theorem t514x0 : plane 0 t514x = 0xa22a2a288a2a := by simp only [t514x,plane_cat,List.length_append,t513xl,t16xl,t513x0,t513x1,t513x2,t16x0,t16x1,t16x2] <;> decide
private theorem t514x1 : plane 1 t514x = 0x228a2888a2888 := by simp only [t514x,plane_cat,List.length_append,t513xl,t16xl,t513x0,t513x1,t513x2,t16x0,t16x1,t16x2] <;> decide
private theorem t514x2 : plane 2 t514x = 0x0 := by simp only [t514x,plane_cat,List.length_append,t513xl,t16xl,t513x0,t513x1,t513x2,t16x0,t16x1,t16x2] <;> decide
private def t515x : List ℕ := t385x ++ t257x
private theorem t515xl : t515x.length = 50 := by simp only [t515x,plane_cat,List.length_append,t385xl,t257xl,t385x0,t385x1,t385x2,t257x0,t257x1,t257x2] <;> decide
private theorem t515x0 : plane 0 t515x = 0x454544454415 := by simp only [t515x,plane_cat,List.length_append,t385xl,t257xl,t385x0,t385x1,t385x2,t257x0,t257x1,t257x2] <;> decide
private theorem t515x1 : plane 1 t515x = 0x1145110111044 := by simp only [t515x,plane_cat,List.length_append,t385xl,t257xl,t385x0,t385x1,t385x2,t257x0,t257x1,t257x2] <;> decide
private theorem t515x2 : plane 2 t515x = 0x1000100 := by simp only [t515x,plane_cat,List.length_append,t385xl,t257xl,t385x0,t385x1,t385x2,t257x0,t257x1,t257x2] <;> decide
private def t516x : List ℕ := t514x ++ t515x
private theorem t516xl : t516x.length = 101 := by simp only [t516x,plane_cat,List.length_append,t514xl,t515xl,t514x0,t514x1,t514x2,t515x0,t515x1,t515x2] <;> decide
private theorem t516x0 : plane 0 t516x = 0x22a2a222a20a8a22a2a288a2a := by simp only [t516x,plane_cat,List.length_append,t514xl,t515xl,t514x0,t514x1,t514x2,t515x0,t515x1,t515x2] <;> decide
private theorem t516x1 : plane 1 t516x = 0x8a2888088822228a2888a2888 := by simp only [t516x,plane_cat,List.length_append,t514xl,t515xl,t514x0,t514x1,t514x2,t515x0,t515x1,t515x2] <;> decide
private theorem t516x2 : plane 2 t516x = 0x8000800000000000000 := by simp only [t516x,plane_cat,List.length_append,t514xl,t515xl,t514x0,t514x1,t514x2,t515x0,t515x1,t515x2] <;> decide
private def t517x : List ℕ := t275x ++ t394x
private theorem t517xl : t517x.length = 50 := by simp only [t517x,plane_cat,List.length_append,t275xl,t394xl,t275x0,t275x1,t275x2,t394x0,t394x1,t394x2] <;> decide
private theorem t517x0 : plane 0 t517x = 0xa88a8a8a22a2 := by simp only [t517x,plane_cat,List.length_append,t275xl,t394xl,t275x0,t275x1,t275x2,t394x0,t394x1,t394x2] <;> decide
private theorem t517x1 : plane 1 t517x = 0x22208a2228a28 := by simp only [t517x,plane_cat,List.length_append,t275xl,t394xl,t275x0,t275x1,t275x2,t394x0,t394x1,t394x2] <;> decide
private theorem t517x2 : plane 2 t517x = 0x2000000000 := by simp only [t517x,plane_cat,List.length_append,t275xl,t394xl,t275x0,t275x1,t275x2,t394x0,t394x1,t394x2] <;> decide
private def t518x : List ℕ := t274x ++ t517x
private theorem t518xl : t518x.length = 101 := by simp only [t518x,plane_cat,List.length_append,t274xl,t517xl,t274x0,t274x1,t274x2,t517x0,t517x1,t517x2] <;> decide
private theorem t518x0 : plane 0 t518x = 0x5445454511515111510454545 := by simp only [t518x,plane_cat,List.length_append,t274xl,t517xl,t274x0,t274x1,t274x2,t517x0,t517x1,t517x2] <;> decide
private theorem t518x1 : plane 1 t518x = 0x11104511145144404441145111 := by simp only [t518x,plane_cat,List.length_append,t274xl,t517xl,t274x0,t274x1,t274x2,t517x0,t517x1,t517x2] <;> decide
private theorem t518x2 : plane 2 t518x = 0x10000000000040004000000 := by simp only [t518x,plane_cat,List.length_append,t274xl,t517xl,t274x0,t274x1,t274x2,t517x0,t517x1,t517x2] <;> decide
private def t519x : List ℕ := t516x ++ t518x
private theorem t519xl : t519x.length = 202 := by simp only [t519x,plane_cat,List.length_append,t516xl,t518xl,t516x0,t516x1,t516x2,t518x0,t518x1,t518x2] <;> decide
private theorem t519x0 : plane 0 t519x = 0xa88a8a8a22a2a222a208a8a8a22a2a222a20a8a22a2a288a2a := by simp only [t519x,plane_cat,List.length_append,t516xl,t518xl,t516x0,t516x1,t516x2,t518x0,t518x1,t518x2] <;> decide
private theorem t519x1 : plane 1 t519x = 0x22208a2228a28880888228a2228a2888088822228a2888a2888 := by simp only [t519x,plane_cat,List.length_append,t516xl,t518xl,t516x0,t516x1,t516x2,t518x0,t518x1,t518x2] <;> decide
private theorem t519x2 : plane 2 t519x = 0x200000000000800080000000000008000800000000000000 := by simp only [t519x,plane_cat,List.length_append,t516xl,t518xl,t516x0,t516x1,t516x2,t518x0,t518x1,t518x2] <;> decide
private def t520x : List ℕ := [0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1]
private theorem t520xl : t520x.length = 26 := by decide
private theorem t520x0 : plane 0 t520x = 0x22a2a22 := by decide
private theorem t520x1 : plane 1 t520x = 0xa28880 := by decide
private theorem t520x2 : plane 2 t520x = 0x8 := by decide
private def t521x : List ℕ := [0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 4, 0, 1, 0]
private theorem t521xl : t521x.length = 25 := by decide
private theorem t521x0 : plane 0 t521x = 0x8a2a28 := by decide
private theorem t521x1 : plane 1 t521x = 0x2888a := by decide
private theorem t521x2 : plane 2 t521x = 0x200000 := by decide
private def t522x : List ℕ := t520x ++ t521x
private theorem t522xl : t522x.length = 51 := by simp only [t522x,plane_cat,List.length_append,t520xl,t521xl,t520x0,t520x1,t520x2,t521x0,t521x1,t521x2] <;> decide
private theorem t522x0 : plane 0 t522x = 0x228a8a22a2a22 := by simp only [t522x,plane_cat,List.length_append,t520xl,t521xl,t520x0,t520x1,t520x2,t521x0,t521x1,t521x2] <;> decide
private theorem t522x1 : plane 1 t522x = 0xa2228a28880 := by simp only [t522x,plane_cat,List.length_append,t520xl,t521xl,t520x0,t520x1,t520x2,t521x0,t521x1,t521x2] <;> decide
private theorem t522x2 : plane 2 t522x = 0x800000000008 := by simp only [t522x,plane_cat,List.length_append,t520xl,t521xl,t520x0,t520x1,t520x2,t521x0,t521x1,t521x2] <;> decide
private def t523x : List ℕ := t399x ++ t401x
private theorem t523xl : t523x.length = 50 := by simp only [t523x,plane_cat,List.length_append,t399xl,t401xl,t399x0,t399x1,t399x2,t401x0,t401x1,t401x2] <;> decide
private theorem t523x0 : plane 0 t523x = 0x545444544454 := by simp only [t523x,plane_cat,List.length_append,t399xl,t401xl,t399x0,t399x1,t399x2,t401x0,t401x1,t401x2] <;> decide
private theorem t523x1 : plane 1 t523x = 0x111010110111 := by simp only [t523x,plane_cat,List.length_append,t399xl,t401xl,t399x0,t399x1,t399x2,t401x0,t401x1,t401x2] <;> decide
private theorem t523x2 : plane 2 t523x = 0x1000101001000 := by simp only [t523x,plane_cat,List.length_append,t399xl,t401xl,t399x0,t399x1,t399x2,t401x0,t401x1,t401x2] <;> decide
private def t524x : List ℕ := t522x ++ t523x
private theorem t524xl : t524x.length = 101 := by simp only [t524x,plane_cat,List.length_append,t522xl,t523xl,t522x0,t522x1,t522x2,t523x0,t523x1,t523x2] <;> decide
private theorem t524x0 : plane 0 t524x = 0x2a2a222a222a228a8a22a2a22 := by simp only [t524x,plane_cat,List.length_append,t522xl,t523xl,t522x0,t522x1,t522x2,t523x0,t523x1,t523x2] <;> decide
private theorem t524x1 : plane 1 t524x = 0x8880808808880a2228a28880 := by simp only [t524x,plane_cat,List.length_append,t522xl,t523xl,t522x0,t522x1,t522x2,t523x0,t523x1,t523x2] <;> decide
private theorem t524x2 : plane 2 t524x = 0x8000808008000800000000008 := by simp only [t524x,plane_cat,List.length_append,t522xl,t523xl,t522x0,t522x1,t522x2,t523x0,t523x1,t523x2] <;> decide
private def t525x : List ℕ := [0, 4, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0]
private theorem t525xl : t525x.length = 25 := by decide
private theorem t525x0 : plane 0 t525x = 0xa8a888 := by decide
private theorem t525x1 : plane 1 t525x = 0x8a2020 := by decide
private theorem t525x2 : plane 2 t525x = 0x202 := by decide
private def t526x : List ℕ := t402x ++ t525x
private theorem t526xl : t526x.length = 50 := by simp only [t526x,plane_cat,List.length_append,t402xl,t525xl,t402x0,t402x1,t402x2,t525x0,t525x1,t525x2] <;> decide
private theorem t526x0 : plane 0 t526x = 0x1515111511151 := by simp only [t526x,plane_cat,List.length_append,t402xl,t525xl,t402x0,t402x1,t402x2,t525x0,t525x1,t525x2] <;> decide
private theorem t526x1 : plane 1 t526x = 0x1144040440444 := by simp only [t526x,plane_cat,List.length_append,t402xl,t525xl,t402x0,t402x1,t402x2,t525x0,t525x1,t525x2] <;> decide
private theorem t526x2 : plane 2 t526x = 0x404004000 := by simp only [t526x,plane_cat,List.length_append,t402xl,t525xl,t402x0,t402x1,t402x2,t525x0,t525x1,t525x2] <;> decide
private def t527x : List ℕ := [2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1]
private theorem t527xl : t527x.length = 25 := by decide
private theorem t527x0 : plane 0 t527x = 0x1511144 := by decide
private theorem t527x1 : plane 1 t527x = 0x440451 := by decide
private theorem t527x2 : plane 2 t527x = 0x4000 := by decide
private def t528x : List ℕ := [0, 2, 0, 1, 0, 4, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0]
private theorem t528xl : t528x.length = 25 := by decide
private theorem t528x0 : plane 0 t528x = 0x2a2888 := by decide
private theorem t528x1 : plane 1 t528x = 0x888a02 := by decide
private theorem t528x2 : plane 2 t528x = 0x20 := by decide
private def t529x : List ℕ := t527x ++ t528x
private theorem t529xl : t529x.length = 50 := by simp only [t529x,plane_cat,List.length_append,t527xl,t528xl,t527x0,t527x1,t527x2,t528x0,t528x1,t528x2] <;> decide
private theorem t529x0 : plane 0 t529x = 0x545111511144 := by simp only [t529x,plane_cat,List.length_append,t527xl,t528xl,t527x0,t527x1,t527x2,t528x0,t528x1,t528x2] <;> decide
private theorem t529x1 : plane 1 t529x = 0x1111404440451 := by simp only [t529x,plane_cat,List.length_append,t527xl,t528xl,t527x0,t527x1,t527x2,t528x0,t528x1,t528x2] <;> decide
private theorem t529x2 : plane 2 t529x = 0x40004000 := by simp only [t529x,plane_cat,List.length_append,t527xl,t528xl,t527x0,t527x1,t527x2,t528x0,t528x1,t528x2] <;> decide
private def t530x : List ℕ := t526x ++ t529x
private theorem t530xl : t530x.length = 100 := by simp only [t530x,plane_cat,List.length_append,t526xl,t529xl,t526x0,t526x1,t526x2,t529x0,t529x1,t529x2] <;> decide
private theorem t530x0 : plane 0 t530x = 0x1514445444511515111511151 := by simp only [t530x,plane_cat,List.length_append,t526xl,t529xl,t526x0,t526x1,t526x2,t529x0,t529x1,t529x2] <;> decide
private theorem t530x1 : plane 1 t530x = 0x4445011101145144040440444 := by simp only [t530x,plane_cat,List.length_append,t526xl,t529xl,t526x0,t526x1,t526x2,t529x0,t529x1,t529x2] <;> decide
private theorem t530x2 : plane 2 t530x = 0x100010000000404004000 := by simp only [t530x,plane_cat,List.length_append,t526xl,t529xl,t526x0,t526x1,t526x2,t529x0,t529x1,t529x2] <;> decide
private def t531x : List ℕ := t524x ++ t530x
private theorem t531xl : t531x.length = 201 := by simp only [t531x,plane_cat,List.length_append,t524xl,t530xl,t524x0,t524x1,t524x2,t530x0,t530x1,t530x2] <;> decide
private theorem t531x0 : plane 0 t531x = 0x2a2888a888a22a2a222a222a22a2a222a222a228a8a22a2a22 := by simp only [t531x,plane_cat,List.length_append,t524xl,t530xl,t524x0,t524x1,t524x2,t530x0,t530x1,t530x2] <;> decide
private theorem t531x1 : plane 1 t531x = 0x888a02220228a28808088088808880808808880a2228a28880 := by simp only [t531x,plane_cat,List.length_append,t524xl,t530xl,t524x0,t524x1,t524x2,t530x0,t530x1,t530x2] <;> decide
private theorem t531x2 : plane 2 t531x = 0x2000200000008080080008000808008000800000000008 := by simp only [t531x,plane_cat,List.length_append,t524xl,t530xl,t524x0,t524x1,t524x2,t530x0,t530x1,t530x2] <;> decide
private def t532x : List ℕ := t519x ++ t531x
private theorem t532xl : t532x.length = 403 := by simp only [t532x,plane_cat,List.length_append,t519xl,t531xl,t519x0,t519x1,t519x2,t531x0,t531x1,t531x2] <;> decide
private theorem t532x0 : plane 0 t532x = 0xa8a222a22288a8a888a888a88a8a888a888a88a2a288a8a888a88a8a8a22a2a222a208a8a8a22a2a222a20a8a22a2a288a2a := by simp only [t532x,plane_cat,List.length_append,t519xl,t531xl,t519x0,t519x1,t519x2,t531x0,t531x1,t531x2] <;> decide
private theorem t532x1 : plane 1 t532x = 0x22228088808a28a2020220222022202022022202888a28a22022208a2228a28880888228a2228a2888088822228a2888a2888 := by simp only [t532x,plane_cat,List.length_append,t519xl,t531xl,t519x0,t519x1,t519x2,t531x0,t531x1,t531x2] <;> decide
private theorem t532x2 : plane 2 t532x = 0x800080000002020020002000202002000200000000002000200000000000800080000000000008000800000000000000 := by simp only [t532x,plane_cat,List.length_append,t519xl,t531xl,t519x0,t519x1,t519x2,t531x0,t531x1,t531x2] <;> decide
private def t533x : List ℕ := t512x ++ t532x
private theorem t533xl : t533x.length = 806 := by simp only [t533x,plane_cat,List.length_append,t512xl,t532xl,t512x0,t512x1,t512x2,t532x0,t532x1,t532x2] <;> decide
private theorem t533x0 : plane 0 t533x = 0x545111511144545444544454454544454445445151445454445445454511515111510454545115151115105451151514451515151445454445441151514454544454454545115151115111511515111511151145451151511151151514454544454411515 := by simp only [t533x,plane_cat,List.length_append,t512xl,t532xl,t512x0,t512x1,t512x2,t532x0,t532x1,t532x2] <;> decide
private theorem t533x1 : plane 1 t533x = 0x1111404440451451010110111011101011011101444514511011104511145144404441145111451444044411114514445144451444514511011104514445145110111045111451440404404440444040440444051114514440444114445145110111045144 := by simp only [t533x,plane_cat,List.length_append,t512xl,t532xl,t512x0,t512x1,t512x2,t532x0,t532x1,t532x2] <;> decide
private theorem t533x2 : plane 2 t533x = 0x40004000000101001000100010100100010000000000100010000000000040004000000000000400040000000000000000000000000100010000000000001000100000000004040040004000404004000400000000004000400000000001000100000 := by simp only [t533x,plane_cat,List.length_append,t512xl,t532xl,t512x0,t512x1,t512x2,t532x0,t532x1,t532x2] <;> decide
private def t534x : List ℕ := t489x ++ t533x
private theorem t534xl : t534x.length = 1612 := by simp only [t534x,plane_cat,List.length_append,t489xl,t533xl,t489x0,t489x1,t489x2,t533x0,t533x1,t533x2] <;> decide
private theorem t534x0 : plane 0 t534x = 0x1514445444511515111511151151511151115114545115151115115151445454445441151514454544454415144545451145454545115151115104545451151511151151514454544454445445454445444544515144545444544545451151511151045454511515111510545115151445151515144545444544115151445454445445445454511515111511151151511151115114545115151115115151445454445441151514454544454415144545451145454545115151115104545451151511151151514454545 := by simp only [t534x,plane_cat,List.length_append,t489xl,t533xl,t489x0,t489x1,t489x2,t533x0,t533x1,t533x2] <;> decide
private theorem t534x1 : plane 1 t534x = 0x4445011101145144040440444044404044044405111451444044411444514511011104514445145110111044451451114511145111451444044411451114514440444114445145101011011101110101101110144451451101110451114514440444114511145144404441111451444514445144451451101110451444514511011104514511145144040440444044404044044405111451444044411444514511011104514445145110111044451451114511145111451444044411451114514440444114445145111 := by simp only [t534x,plane_cat,List.length_append,t489xl,t533xl,t489x0,t489x1,t489x2,t533x0,t533x1,t533x2] <;> decide
private theorem t534x2 : plane 2 t534x = 0x100010000000404004000400040400400040000000000400040000000000100010000000000001000100000000000000000000000000400040000000000004000400000000010100100010001010010001000000000010001000000000004000400000000000040004000000000000000000000000010001000000000000100010000000000000404004000400040400400040000000000400040000000000100010000000000001000100000000000000000000000000400040000000000004000400000000000 := by simp only [t534x,plane_cat,List.length_append,t489xl,t533xl,t489x0,t489x1,t489x2,t533x0,t533x1,t533x2] <;> decide
private def t535x : List ℕ := [3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0]
private theorem t535xl : t535x.length = 26 := by decide
private theorem t535x0 : plane 0 t535x = 0x545115 := by decide
private theorem t535x1 : plane 1 t535x = 0x1111451 := by decide
private theorem t535x2 : plane 2 t535x = 0x0 := by decide
private def t536x : List ℕ := t535x ++ t492x
private theorem t536xl : t536x.length = 51 := by simp only [t536x,plane_cat,List.length_append,t535xl,t492xl,t535x0,t535x1,t535x2,t492x0,t492x1,t492x2] <;> decide
private theorem t536x0 : plane 0 t536x = 0x4454454545115 := by simp only [t536x,plane_cat,List.length_append,t535xl,t492xl,t535x0,t535x1,t535x2,t492x0,t492x1,t492x2] <;> decide
private theorem t536x1 : plane 1 t536x = 0x111045111451 := by simp only [t536x,plane_cat,List.length_append,t535xl,t492xl,t535x0,t535x1,t535x2,t492x0,t492x1,t492x2] <;> decide
private theorem t536x2 : plane 2 t536x = 0x1000100000000 := by simp only [t536x,plane_cat,List.length_append,t535xl,t492xl,t535x0,t535x1,t535x2,t492x0,t492x1,t492x2] <;> decide
private def t537x : List ℕ := [0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0]
private theorem t537xl : t537x.length = 25 := by decide
private theorem t537x0 : plane 0 t537x = 0x88a8a8 := by decide
private theorem t537x1 : plane 1 t537x = 0xa28a22 := by decide
private theorem t537x2 : plane 2 t537x = 0x0 := by decide
private def t538x : List ℕ := [1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 4]
private theorem t538xl : t538x.length = 25 := by decide
private theorem t538x0 : plane 0 t538x = 0x115151 := by decide
private theorem t538x1 : plane 1 t538x = 0x451444 := by decide
private theorem t538x2 : plane 2 t538x = 0x1000000 := by decide
private def t539x : List ℕ := t537x ++ t538x
private theorem t539xl : t539x.length = 50 := by simp only [t539x,plane_cat,List.length_append,t537xl,t538xl,t537x0,t537x1,t537x2,t538x0,t538x1,t538x2] <;> decide
private theorem t539x0 : plane 0 t539x = 0x22a2a288a8a8 := by simp only [t539x,plane_cat,List.length_append,t537xl,t538xl,t537x0,t537x1,t537x2,t538x0,t538x1,t538x2] <;> decide
private theorem t539x1 : plane 1 t539x = 0x8a2888a28a22 := by simp only [t539x,plane_cat,List.length_append,t537xl,t538xl,t537x0,t537x1,t537x2,t538x0,t538x1,t538x2] <;> decide
private theorem t539x2 : plane 2 t539x = 0x2000000000000 := by simp only [t539x,plane_cat,List.length_append,t537xl,t538xl,t537x0,t537x1,t537x2,t538x0,t538x1,t538x2] <;> decide
private def t540x : List ℕ := t536x ++ t539x
private theorem t540xl : t540x.length = 101 := by simp only [t540x,plane_cat,List.length_append,t536xl,t539xl,t536x0,t536x1,t536x2,t539x0,t539x1,t539x2] <;> decide
private theorem t540x0 : plane 0 t540x = 0x1151514454544454454545115 := by simp only [t540x,plane_cat,List.length_append,t536xl,t539xl,t536x0,t536x1,t536x2,t539x0,t539x1,t539x2] <;> decide
private theorem t540x1 : plane 1 t540x = 0x4514445145110111045111451 := by simp only [t540x,plane_cat,List.length_append,t536xl,t539xl,t536x0,t536x1,t536x2,t539x0,t539x1,t539x2] <;> decide
private theorem t540x2 : plane 2 t540x = 0x10000000000001000100000000 := by simp only [t540x,plane_cat,List.length_append,t536xl,t539xl,t536x0,t536x1,t536x2,t539x0,t539x1,t539x2] <;> decide
private def t541x : List ℕ := [0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1]
private theorem t541xl : t541x.length = 26 := by decide
private theorem t541x0 : plane 0 t541x = 0x2a222a2 := by decide
private theorem t541x1 : plane 1 t541x = 0x880888 := by decide
private theorem t541x2 : plane 2 t541x = 0x8000 := by decide
private def t542x : List ℕ := t541x ++ t140x
private theorem t542xl : t542x.length = 51 := by simp only [t542x,plane_cat,List.length_append,t541xl,t140xl,t541x0,t541x1,t541x2,t140x0,t140x1,t140x2] <;> decide
private theorem t542x0 : plane 0 t542x = 0x28a22a2a222a2 := by simp only [t542x,plane_cat,List.length_append,t541xl,t140xl,t541x0,t541x1,t541x2,t140x0,t140x1,t140x2] <;> decide
private theorem t542x1 : plane 1 t542x = 0x2228a28880888 := by simp only [t542x,plane_cat,List.length_append,t541xl,t140xl,t541x0,t541x1,t541x2,t140x0,t140x1,t140x2] <;> decide
private theorem t542x2 : plane 2 t542x = 0x8000 := by simp only [t542x,plane_cat,List.length_append,t541xl,t140xl,t541x0,t541x1,t541x2,t140x0,t140x1,t140x2] <;> decide
private def t543x : List ℕ := [1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 2]
private theorem t543xl : t543x.length = 25 := by decide
private theorem t543x0 : plane 0 t543x = 0x515151 := by decide
private theorem t543x1 : plane 1 t543x = 0x1444514 := by decide
private theorem t543x2 : plane 2 t543x = 0x0 := by decide
private def t544x : List ℕ := t543x ++ t407x
private theorem t544xl : t544x.length = 50 := by simp only [t544x,plane_cat,List.length_append,t543xl,t407xl,t543x0,t543x1,t543x2,t407x0,t407x1,t407x2] <;> decide
private theorem t544x0 : plane 0 t544x = 0x1515144515151 := by simp only [t544x,plane_cat,List.length_append,t543xl,t407xl,t543x0,t543x1,t543x2,t407x0,t407x1,t407x2] <;> decide
private theorem t544x1 : plane 1 t544x = 0x1144451444514 := by simp only [t544x,plane_cat,List.length_append,t543xl,t407xl,t543x0,t543x1,t543x2,t407x0,t407x1,t407x2] <;> decide
private theorem t544x2 : plane 2 t544x = 0x0 := by simp only [t544x,plane_cat,List.length_append,t543xl,t407xl,t543x0,t543x1,t543x2,t407x0,t407x1,t407x2] <;> decide
private def t545x : List ℕ := t542x ++ t544x
private theorem t545xl : t545x.length = 101 := by simp only [t545x,plane_cat,List.length_append,t542xl,t544xl,t542x0,t542x1,t542x2,t544x0,t544x1,t544x2] <;> decide
private theorem t545x0 : plane 0 t545x = 0xa8a8a228a8a8a8a22a2a222a2 := by simp only [t545x,plane_cat,List.length_append,t542xl,t544xl,t542x0,t542x1,t542x2,t544x0,t544x1,t544x2] <;> decide
private theorem t545x1 : plane 1 t545x = 0x8a2228a2228a2228a28880888 := by simp only [t545x,plane_cat,List.length_append,t542xl,t544xl,t542x0,t542x1,t542x2,t544x0,t544x1,t544x2] <;> decide
private theorem t545x2 : plane 2 t545x = 0x8000 := by simp only [t545x,plane_cat,List.length_append,t542xl,t544xl,t542x0,t542x1,t542x2,t544x0,t544x1,t544x2] <;> decide
private def t546x : List ℕ := t540x ++ t545x
private theorem t546xl : t546x.length = 202 := by simp only [t546x,plane_cat,List.length_append,t540xl,t545xl,t540x0,t540x1,t540x2,t545x0,t545x1,t545x2] <;> decide
private theorem t546x0 : plane 0 t546x = 0x151514451515151445454445441151514454544454454545115 := by simp only [t546x,plane_cat,List.length_append,t540xl,t545xl,t540x0,t540x1,t540x2,t545x0,t545x1,t545x2] <;> decide
private theorem t546x1 : plane 1 t546x = 0x114445144451444514511011104514445145110111045111451 := by simp only [t546x,plane_cat,List.length_append,t540xl,t545xl,t540x0,t540x1,t540x2,t545x0,t545x1,t545x2] <;> decide
private theorem t546x2 : plane 2 t546x = 0x100010000000000001000100000000 := by simp only [t546x,plane_cat,List.length_append,t540xl,t545xl,t540x0,t540x1,t540x2,t545x0,t545x1,t545x2] <;> decide
private def t547x : List ℕ := [2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 4, 0, 1, 0, 2, 0]
private theorem t547xl : t547x.length = 26 := by decide
private theorem t547x0 : plane 0 t547x = 0x415144 := by decide
private theorem t547x1 : plane 1 t547x = 0x1044451 := by decide
private theorem t547x2 : plane 2 t547x = 0x100000 := by decide
private def t548x : List ℕ := t547x ++ t361x
private theorem t548xl : t548x.length = 51 := by simp only [t548x,plane_cat,List.length_append,t547xl,t361xl,t547x0,t547x1,t547x2,t361x0,t361x1,t361x2] <;> decide
private theorem t548x0 : plane 0 t548x = 0x4544454415144 := by simp only [t548x,plane_cat,List.length_append,t547xl,t361xl,t547x0,t547x1,t547x2,t361x0,t361x1,t361x2] <;> decide
private theorem t548x1 : plane 1 t548x = 0x5110111044451 := by simp only [t548x,plane_cat,List.length_append,t547xl,t361xl,t547x0,t547x1,t547x2,t361x0,t361x1,t361x2] <;> decide
private theorem t548x2 : plane 2 t548x = 0x1000100000 := by simp only [t548x,plane_cat,List.length_append,t547xl,t361xl,t547x0,t547x1,t547x2,t361x0,t361x1,t361x2] <;> decide
private def t549x : List ℕ := t548x ++ t508x
private theorem t549xl : t549x.length = 101 := by simp only [t549x,plane_cat,List.length_append,t548xl,t508xl,t548x0,t548x1,t548x2,t508x0,t508x1,t508x2] <;> decide
private theorem t549x0 : plane 0 t549x = 0x5441151514454544454415144 := by simp only [t549x,plane_cat,List.length_append,t548xl,t508xl,t548x0,t548x1,t548x2,t508x0,t508x1,t508x2] <;> decide
private theorem t549x1 : plane 1 t549x = 0x11104514445145110111044451 := by simp only [t549x,plane_cat,List.length_append,t548xl,t508xl,t548x0,t548x1,t548x2,t508x0,t508x1,t508x2] <;> decide
private theorem t549x2 : plane 2 t549x = 0x10000000000001000100000 := by simp only [t549x,plane_cat,List.length_append,t548xl,t508xl,t548x0,t548x1,t548x2,t508x0,t508x1,t508x2] <;> decide
private def t550x : List ℕ := [1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 4]
private theorem t550xl : t550x.length = 25 := by decide
private theorem t550x0 : plane 0 t550x = 0x545451 := by decide
private theorem t550x1 : plane 1 t550x = 0x451114 := by decide
private theorem t550x2 : plane 2 t550x = 0x1000000 := by decide
private def t551x : List ℕ := t395x ++ t550x
private theorem t551xl : t551x.length = 50 := by simp only [t551x,plane_cat,List.length_append,t395xl,t550xl,t395x0,t395x1,t395x2,t550x0,t550x1,t550x2] <;> decide
private theorem t551x0 : plane 0 t551x = 0xa8a8a22a2a22 := by simp only [t551x,plane_cat,List.length_append,t395xl,t550xl,t395x0,t395x1,t395x2,t550x0,t550x1,t550x2] <;> decide
private theorem t551x1 : plane 1 t551x = 0x8a2228a28880 := by simp only [t551x,plane_cat,List.length_append,t395xl,t550xl,t395x0,t395x1,t395x2,t550x0,t550x1,t550x2] <;> decide
private theorem t551x2 : plane 2 t551x = 0x2000000000008 := by simp only [t551x,plane_cat,List.length_append,t395xl,t550xl,t395x0,t395x1,t395x2,t550x0,t550x1,t550x2] <;> decide
private def t552x : List ℕ := [1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3]
private theorem t552xl : t552x.length = 25 := by decide
private theorem t552x0 : plane 0 t552x = 0x1451151 := by decide
private theorem t552x1 : plane 1 t552x = 0x1114514 := by decide
private theorem t552x2 : plane 2 t552x = 0x0 := by decide
private def t553x : List ℕ := t466x ++ t552x
private theorem t553xl : t553x.length = 50 := by simp only [t553x,plane_cat,List.length_append,t466xl,t552xl,t466x0,t466x1,t466x2,t552x0,t552x1,t552x2] <;> decide
private theorem t553x0 : plane 0 t553x = 0x28a22a2a222a2 := by simp only [t553x,plane_cat,List.length_append,t466xl,t552xl,t466x0,t466x1,t466x2,t552x0,t552x1,t552x2] <;> decide
private theorem t553x1 : plane 1 t553x = 0x2228a28880888 := by simp only [t553x,plane_cat,List.length_append,t466xl,t552xl,t466x0,t466x1,t466x2,t552x0,t552x1,t552x2] <;> decide
private theorem t553x2 : plane 2 t553x = 0x8000 := by simp only [t553x,plane_cat,List.length_append,t466xl,t552xl,t466x0,t466x1,t466x2,t552x0,t552x1,t552x2] <;> decide
private def t554x : List ℕ := t551x ++ t553x
private theorem t554xl : t554x.length = 100 := by simp only [t554x,plane_cat,List.length_append,t551xl,t553xl,t551x0,t551x1,t551x2,t553x0,t553x1,t553x2] <;> decide
private theorem t554x0 : plane 0 t554x = 0xa288a8a888a88a8a8a22a2a22 := by simp only [t554x,plane_cat,List.length_append,t551xl,t553xl,t551x0,t551x1,t551x2,t553x0,t553x1,t553x2] <;> decide
private theorem t554x1 : plane 1 t554x = 0x88a28a22022208a2228a28880 := by simp only [t554x,plane_cat,List.length_append,t551xl,t553xl,t551x0,t551x1,t551x2,t553x0,t553x1,t553x2] <;> decide
private theorem t554x2 : plane 2 t554x = 0x20002000000000008 := by simp only [t554x,plane_cat,List.length_append,t551xl,t553xl,t551x0,t551x1,t551x2,t553x0,t553x1,t553x2] <;> decide
private def t555x : List ℕ := t549x ++ t554x
private theorem t555xl : t555x.length = 201 := by simp only [t555x,plane_cat,List.length_append,t549xl,t554xl,t549x0,t549x1,t549x2,t554x0,t554x1,t554x2] <;> decide
private theorem t555x0 : plane 0 t555x = 0x145115151115115151445454445441151514454544454415144 := by simp only [t555x,plane_cat,List.length_append,t549xl,t554xl,t549x0,t549x1,t549x2,t554x0,t554x1,t554x2] <;> decide
private theorem t555x1 : plane 1 t555x = 0x111451444044411444514511011104514445145110111044451 := by simp only [t555x,plane_cat,List.length_append,t549xl,t554xl,t549x0,t549x1,t549x2,t554x0,t554x1,t554x2] <;> decide
private theorem t555x2 : plane 2 t555x = 0x400040000000000100010000000000001000100000 := by simp only [t555x,plane_cat,List.length_append,t549xl,t554xl,t549x0,t549x1,t549x2,t554x0,t554x1,t554x2] <;> decide
private def t556x : List ℕ := t546x ++ t555x
private theorem t556xl : t556x.length = 403 := by simp only [t556x,plane_cat,List.length_append,t546xl,t555xl,t546x0,t546x1,t546x2,t555x0,t555x1,t555x2] <;> decide
private theorem t556x0 : plane 0 t556x = 0x51445454445445454511515111510454545115151115105451151514451515151445454445441151514454544454454545115 := by simp only [t556x,plane_cat,List.length_append,t546xl,t555xl,t546x0,t546x1,t546x2,t555x0,t555x1,t555x2] <;> decide
private theorem t556x1 : plane 1 t556x = 0x44514511011104511145144404441145111451444044411114514445144451444514511011104514445145110111045111451 := by simp only [t556x,plane_cat,List.length_append,t546xl,t555xl,t546x0,t546x1,t546x2,t555x0,t555x1,t555x2] <;> decide
private theorem t556x2 : plane 2 t556x = 0x100010000000000040004000000000000400040000000000000000000000000100010000000000001000100000000 := by simp only [t556x,plane_cat,List.length_append,t546xl,t555xl,t546x0,t546x1,t546x2,t555x0,t555x1,t555x2] <;> decide
private def t557x : List ℕ := [0, 1, 0, 2, 0, 3, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4]
private theorem t557xl : t557x.length = 26 := by decide
private theorem t557x0 : plane 0 t557x = 0x8a88a2 := by decide
private theorem t557x1 : plane 1 t557x = 0x222028 := by decide
private theorem t557x2 : plane 2 t557x = 0x2000200 := by decide
private def t558x : List ℕ := [0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 3, 0]
private theorem t558xl : t558x.length = 25 := by decide
private theorem t558x0 : plane 0 t558x = 0xa222a2 := by decide
private theorem t558x1 : plane 1 t558x = 0x808088 := by decide
private theorem t558x2 : plane 2 t558x = 0x80800 := by decide
private def t559x : List ℕ := t557x ++ t558x
private theorem t559xl : t559x.length = 51 := by simp only [t559x,plane_cat,List.length_append,t557xl,t558xl,t557x0,t557x1,t557x2,t558x0,t558x1,t558x2] <;> decide
private theorem t559x0 : plane 0 t559x = 0x2888a888a88a2 := by simp only [t559x,plane_cat,List.length_append,t557xl,t558xl,t557x0,t557x1,t557x2,t558x0,t558x1,t558x2] <;> decide
private theorem t559x1 : plane 1 t559x = 0x2020220222028 := by simp only [t559x,plane_cat,List.length_append,t557xl,t558xl,t557x0,t557x1,t557x2,t558x0,t558x1,t558x2] <;> decide
private theorem t559x2 : plane 2 t559x = 0x202002000200 := by simp only [t559x,plane_cat,List.length_append,t557xl,t558xl,t557x0,t557x1,t557x2,t558x0,t558x1,t558x2] <;> decide
private def t560x : List ℕ := [1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1]
private theorem t560xl : t560x.length = 25 := by decide
private theorem t560x0 : plane 0 t560x = 0x1151151 := by decide
private theorem t560x1 : plane 1 t560x = 0x444044 := by decide
private theorem t560x2 : plane 2 t560x = 0x400 := by decide
private def t561x : List ℕ := t560x ++ t297x
private theorem t561xl : t561x.length = 50 := by simp only [t561x,plane_cat,List.length_append,t560xl,t297xl,t560x0,t560x1,t560x2,t297x0,t297x1,t297x2] <;> decide
private theorem t561x0 : plane 0 t561x = 0x1111511151151 := by simp only [t561x,plane_cat,List.length_append,t560xl,t297xl,t560x0,t560x1,t560x2,t297x0,t297x1,t297x2] <;> decide
private theorem t561x1 : plane 1 t561x = 0x40440444044 := by simp only [t561x,plane_cat,List.length_append,t560xl,t297xl,t560x0,t560x1,t560x2,t297x0,t297x1,t297x2] <;> decide
private theorem t561x2 : plane 2 t561x = 0x404004000400 := by simp only [t561x,plane_cat,List.length_append,t560xl,t297xl,t560x0,t560x1,t560x2,t297x0,t297x1,t297x2] <;> decide
private def t562x : List ℕ := t559x ++ t561x
private theorem t562xl : t562x.length = 101 := by simp only [t562x,plane_cat,List.length_append,t559xl,t561xl,t559x0,t559x1,t559x2,t561x0,t561x1,t561x2] <;> decide
private theorem t562x0 : plane 0 t562x = 0x888a888a88a8a888a888a88a2 := by simp only [t562x,plane_cat,List.length_append,t559xl,t561xl,t559x0,t559x1,t559x2,t561x0,t561x1,t561x2] <;> decide
private theorem t562x1 : plane 1 t562x = 0x202202220222020220222028 := by simp only [t562x,plane_cat,List.length_append,t559xl,t561xl,t559x0,t559x1,t559x2,t561x0,t561x1,t561x2] <;> decide
private theorem t562x2 : plane 2 t562x = 0x2020020002000202002000200 := by simp only [t562x,plane_cat,List.length_append,t559xl,t561xl,t559x0,t559x1,t559x2,t561x0,t561x1,t561x2] <;> decide
private def t563x : List ℕ := [3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 4]
private theorem t563xl : t563x.length = 25 := by decide
private theorem t563x0 : plane 0 t563x = 0x544545 := by decide
private theorem t563x1 : plane 1 t563x = 0x451451 := by decide
private theorem t563x2 : plane 2 t563x = 0x1000000 := by decide
private def t564x : List ℕ := t294x ++ t563x
private theorem t564xl : t564x.length = 51 := by simp only [t564x,plane_cat,List.length_append,t294xl,t563xl,t294x0,t294x1,t294x2,t563x0,t563x1,t563x2] <;> decide
private theorem t564x0 : plane 0 t564x = 0x1511515144545 := by simp only [t564x,plane_cat,List.length_append,t294xl,t563xl,t294x0,t294x1,t294x2,t563x0,t563x1,t563x2] <;> decide
private theorem t564x1 : plane 1 t564x = 0x1145144451451 := by simp only [t564x,plane_cat,List.length_append,t294xl,t563xl,t294x0,t294x1,t294x2,t563x0,t563x1,t563x2] <;> decide
private theorem t564x2 : plane 2 t564x = 0x4000000000000 := by simp only [t564x,plane_cat,List.length_append,t294xl,t563xl,t294x0,t294x1,t294x2,t563x0,t563x1,t563x2] <;> decide
private def t565x : List ℕ := t564x ++ t553x
private theorem t565xl : t565x.length = 101 := by simp only [t565x,plane_cat,List.length_append,t564xl,t553xl,t564x0,t564x1,t564x2,t553x0,t553x1,t553x2] <;> decide
private theorem t565x0 : plane 0 t565x = 0x14511515111511511515144545 := by simp only [t565x,plane_cat,List.length_append,t564xl,t553xl,t564x0,t564x1,t564x2,t553x0,t553x1,t553x2] <;> decide
private theorem t565x1 : plane 1 t565x = 0x11145144404441145144451451 := by simp only [t565x,plane_cat,List.length_append,t564xl,t553xl,t564x0,t564x1,t564x2,t553x0,t553x1,t553x2] <;> decide
private theorem t565x2 : plane 2 t565x = 0x40004000000000000 := by simp only [t565x,plane_cat,List.length_append,t564xl,t553xl,t564x0,t564x1,t564x2,t553x0,t553x1,t553x2] <;> decide
private def t566x : List ℕ := t562x ++ t565x
private theorem t566xl : t566x.length = 202 := by simp only [t566x,plane_cat,List.length_append,t562xl,t565xl,t562x0,t562x1,t562x2,t565x0,t565x1,t565x2] <;> decide
private theorem t566x0 : plane 0 t566x = 0x28a22a2a222a22a22a2a288a8a888a888a88a8a888a888a88a2 := by simp only [t566x,plane_cat,List.length_append,t562xl,t565xl,t562x0,t562x1,t562x2,t565x0,t565x1,t565x2] <;> decide
private theorem t566x1 : plane 1 t566x = 0x2228a28880888228a2888a28a20202202220222020220222028 := by simp only [t566x,plane_cat,List.length_append,t562xl,t565xl,t562x0,t562x1,t562x2,t565x0,t565x1,t565x2] <;> decide
private theorem t566x2 : plane 2 t566x = 0x800080000000000002020020002000202002000200 := by simp only [t566x,plane_cat,List.length_append,t562xl,t565xl,t562x0,t562x1,t562x2,t565x0,t565x1,t565x2] <;> decide
private def t567x : List ℕ := [0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3]
private theorem t567xl : t567x.length = 26 := by decide
private theorem t567x0 : plane 0 t567x = 0x28822a2 := by decide
private theorem t567x1 : plane 1 t567x = 0x2208a28 := by decide
private theorem t567x2 : plane 2 t567x = 0x20000 := by decide
private def t568x : List ℕ := [0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0]
private theorem t568xl : t568x.length = 25 := by decide
private theorem t568x0 : plane 0 t568x = 0xa2a222 := by decide
private theorem t568x1 : plane 1 t568x = 0x288808 := by decide
private theorem t568x2 : plane 2 t568x = 0x80 := by decide
private def t569x : List ℕ := t567x ++ t568x
private theorem t569xl : t569x.length = 51 := by simp only [t569x,plane_cat,List.length_append,t567xl,t568xl,t567x0,t567x1,t567x2,t568x0,t568x1,t568x2] <;> decide
private theorem t569x0 : plane 0 t569x = 0x28a888a8822a2 := by simp only [t569x,plane_cat,List.length_append,t567xl,t568xl,t567x0,t567x1,t567x2,t568x0,t568x1,t568x2] <;> decide
private theorem t569x1 : plane 1 t569x = 0xa22022208a28 := by simp only [t569x,plane_cat,List.length_append,t567xl,t568xl,t567x0,t567x1,t567x2,t568x0,t568x1,t568x2] <;> decide
private theorem t569x2 : plane 2 t569x = 0x200020000 := by simp only [t569x,plane_cat,List.length_append,t567xl,t568xl,t567x0,t567x1,t567x2,t568x0,t568x1,t568x2] <;> decide
private def t570x : List ℕ := [3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1]
private theorem t570xl : t570x.length = 25 := by decide
private theorem t570x0 : plane 0 t570x = 0x1454511 := by decide
private theorem t570x1 : plane 1 t570x = 0x511145 := by decide
private theorem t570x2 : plane 2 t570x = 0x0 := by decide
private def t571x : List ℕ := [0, 3, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0]
private theorem t571xl : t571x.length = 25 := by decide
private theorem t571x0 : plane 0 t571x = 0x88a2a2 := by decide
private theorem t571x1 : plane 1 t571x = 0xa2888a := by decide
private theorem t571x2 : plane 2 t571x = 0x0 := by decide
private def t572x : List ℕ := t570x ++ t571x
private theorem t572xl : t572x.length = 50 := by simp only [t572x,plane_cat,List.length_append,t570xl,t571xl,t570x0,t570x1,t570x2,t571x0,t571x1,t571x2] <;> decide
private theorem t572x0 : plane 0 t572x = 0x1114545454511 := by simp only [t572x,plane_cat,List.length_append,t570xl,t571xl,t570x0,t570x1,t570x2,t571x0,t571x1,t571x2] <;> decide
private theorem t572x1 : plane 1 t572x = 0x1451114511145 := by simp only [t572x,plane_cat,List.length_append,t570xl,t571xl,t570x0,t570x1,t570x2,t571x0,t571x1,t571x2] <;> decide
private theorem t572x2 : plane 2 t572x = 0x0 := by simp only [t572x,plane_cat,List.length_append,t570xl,t571xl,t570x0,t570x1,t570x2,t571x0,t571x1,t571x2] <;> decide
private def t573x : List ℕ := t569x ++ t572x
private theorem t573xl : t573x.length = 101 := by simp only [t573x,plane_cat,List.length_append,t569xl,t572xl,t569x0,t569x1,t569x2,t572x0,t572x1,t572x2] <;> decide
private theorem t573x0 : plane 0 t573x = 0x88a2a2a2a288a8a888a8822a2 := by simp only [t573x,plane_cat,List.length_append,t569xl,t572xl,t569x0,t569x1,t569x2,t572x0,t572x1,t572x2] <;> decide
private theorem t573x1 : plane 1 t573x = 0xa2888a2888a28a22022208a28 := by simp only [t573x,plane_cat,List.length_append,t569xl,t572xl,t569x0,t569x1,t569x2,t572x0,t572x1,t572x2] <;> decide
private theorem t573x2 : plane 2 t573x = 0x200020000 := by simp only [t573x,plane_cat,List.length_append,t569xl,t572xl,t569x0,t569x1,t569x2,t572x0,t572x1,t572x2] <;> decide
private def t574x : List ℕ := [0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0]
private theorem t574xl : t574x.length = 25 := by decide
private theorem t574x0 : plane 0 t574x = 0xa882a2 := by decide
private theorem t574x1 : plane 1 t574x = 0x220888 := by decide
private theorem t574x2 : plane 2 t574x = 0x2000 := by decide
private def t575x : List ℕ := t112x ++ t574x
private theorem t575xl : t575x.length = 50 := by simp only [t575x,plane_cat,List.length_append,t112xl,t574xl,t112x0,t112x1,t112x2,t574x0,t574x1,t574x2] <;> decide
private theorem t575x0 : plane 0 t575x = 0x1510545115151 := by simp only [t575x,plane_cat,List.length_append,t112xl,t574xl,t112x0,t112x1,t112x2,t574x0,t574x1,t574x2] <;> decide
private theorem t575x1 : plane 1 t575x = 0x441111451444 := by simp only [t575x,plane_cat,List.length_append,t112xl,t574xl,t112x0,t112x1,t112x2,t574x0,t574x1,t574x2] <;> decide
private theorem t575x2 : plane 2 t575x = 0x4000000000 := by simp only [t575x,plane_cat,List.length_append,t112xl,t574xl,t112x0,t112x1,t112x2,t574x0,t574x1,t574x2] <;> decide
private def t576x : List ℕ := t458x ++ t407x
private theorem t576xl : t576x.length = 50 := by simp only [t576x,plane_cat,List.length_append,t458xl,t407xl,t458x0,t458x1,t458x2,t407x0,t407x1,t407x2] <;> decide
private theorem t576x0 : plane 0 t576x = 0x1515144545444 := by simp only [t576x,plane_cat,List.length_append,t458xl,t407xl,t458x0,t458x1,t458x2,t407x0,t407x1,t407x2] <;> decide
private theorem t576x1 : plane 1 t576x = 0x1144451451101 := by simp only [t576x,plane_cat,List.length_append,t458xl,t407xl,t458x0,t458x1,t458x2,t407x0,t407x1,t407x2] <;> decide
private theorem t576x2 : plane 2 t576x = 0x10 := by simp only [t576x,plane_cat,List.length_append,t458xl,t407xl,t458x0,t458x1,t458x2,t407x0,t407x1,t407x2] <;> decide
private def t577x : List ℕ := t575x ++ t576x
private theorem t577xl : t577x.length = 100 := by simp only [t577x,plane_cat,List.length_append,t575xl,t576xl,t575x0,t575x1,t575x2,t576x0,t576x1,t576x2] <;> decide
private theorem t577x0 : plane 0 t577x = 0x5454511515111510545115151 := by simp only [t577x,plane_cat,List.length_append,t575xl,t576xl,t575x0,t575x1,t575x2,t576x0,t576x1,t576x2] <;> decide
private theorem t577x1 : plane 1 t577x = 0x4511145144404441111451444 := by simp only [t577x,plane_cat,List.length_append,t575xl,t576xl,t575x0,t575x1,t575x2,t576x0,t576x1,t576x2] <;> decide
private theorem t577x2 : plane 2 t577x = 0x40004000000000 := by simp only [t577x,plane_cat,List.length_append,t575xl,t576xl,t575x0,t575x1,t575x2,t576x0,t576x1,t576x2] <;> decide
private def t578x : List ℕ := t573x ++ t577x
private theorem t578xl : t578x.length = 201 := by simp only [t578x,plane_cat,List.length_append,t573xl,t577xl,t573x0,t573x1,t573x2,t577x0,t577x1,t577x2] <;> decide
private theorem t578x0 : plane 0 t578x = 0xa8a8a22a2a222a20a8a22a2a288a2a2a2a288a8a888a8822a2 := by simp only [t578x,plane_cat,List.length_append,t573xl,t577xl,t573x0,t573x1,t573x2,t577x0,t577x1,t577x2] <;> decide
private theorem t578x1 : plane 1 t578x = 0x8a2228a2888088822228a2888a2888a2888a28a22022208a28 := by simp only [t578x,plane_cat,List.length_append,t573xl,t577xl,t573x0,t573x1,t573x2,t577x0,t577x1,t577x2] <;> decide
private theorem t578x2 : plane 2 t578x = 0x800080000000000000000000000000200020000 := by simp only [t578x,plane_cat,List.length_append,t573xl,t577xl,t573x0,t573x1,t573x2,t577x0,t577x1,t577x2] <;> decide
private def t579x : List ℕ := t566x ++ t578x
private theorem t579xl : t579x.length = 403 := by simp only [t579x,plane_cat,List.length_append,t566xl,t578xl,t566x0,t566x1,t566x2,t578x0,t578x1,t578x2] <;> decide
private theorem t579x0 : plane 0 t579x = 0x2a2a288a8a888a882a288a8a8a228a8a8a8a22a2a222a208a8a8a22a2a222a22a22a2a288a8a888a888a88a8a888a888a88a2 := by simp only [t579x,plane_cat,List.length_append,t566xl,t578xl,t566x0,t566x1,t566x2,t578x0,t578x1,t578x2] <;> decide
private theorem t579x1 : plane 1 t579x = 0x22888a28a2202220888a28a2228a2228a2228a28880888228a2228a28880888228a2888a28a20202202220222020220222028 := by simp only [t579x,plane_cat,List.length_append,t566xl,t578xl,t566x0,t566x1,t566x2,t578x0,t578x1,t578x2] <;> decide
private theorem t579x2 : plane 2 t579x = 0x200020000000000000000000000000080008000000000000800080000000000002020020002000202002000200 := by simp only [t579x,plane_cat,List.length_append,t566xl,t578xl,t566x0,t566x1,t566x2,t578x0,t578x1,t578x2] <;> decide
private def t580x : List ℕ := t556x ++ t579x
private theorem t580xl : t580x.length = 806 := by simp only [t580x,plane_cat,List.length_append,t556xl,t579xl,t556x0,t556x1,t556x2,t579x0,t579x1,t579x2] <;> decide
private theorem t580x0 : plane 0 t580x = 0x1515144545444544151445454511454545451151511151045454511515111511511515144545444544454454544454445445151445454445445454511515111510454545115151115105451151514451515151445454445441151514454544454454545115 := by simp only [t580x,plane_cat,List.length_append,t556xl,t579xl,t556x0,t556x1,t556x2,t579x0,t579x1,t579x2] <;> decide
private theorem t580x1 : plane 1 t580x = 0x1144451451101110444514511145111451114514440444114511145144404441145144451451010110111011101011011101444514511011104511145144404441145111451444044411114514445144451444514511011104514445145110111045111451 := by simp only [t580x,plane_cat,List.length_append,t556xl,t579xl,t556x0,t556x1,t556x2,t579x0,t579x1,t579x2] <;> decide
private theorem t580x2 : plane 2 t580x = 0x10001000000000000000000000000004000400000000000040004000000000000101001000100010100100010000000000100010000000000040004000000000000400040000000000000000000000000100010000000000001000100000000 := by simp only [t580x,plane_cat,List.length_append,t556xl,t579xl,t556x0,t556x1,t556x2,t579x0,t579x1,t579x2] <;> decide
private def t581x : List ℕ := [2, 0, 1, 0, 2, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0]
private theorem t581xl : t581x.length = 26 := by decide
private theorem t581x0 : plane 0 t581x = 0x1115104 := by decide
private theorem t581x1 : plane 1 t581x = 0x44411 := by decide
private theorem t581x2 : plane 2 t581x = 0x400040 := by decide
private def t582x : List ℕ := t581x ++ t478x
private theorem t582xl : t582x.length = 51 := by simp only [t582x,plane_cat,List.length_append,t581xl,t478xl,t581x0,t581x1,t581x2,t478x0,t478x1,t478x2] <;> decide
private theorem t582x0 : plane 0 t582x = 0x5115151115104 := by simp only [t582x,plane_cat,List.length_append,t581xl,t478xl,t581x0,t581x1,t581x2,t478x0,t478x1,t478x2] <;> decide
private theorem t582x1 : plane 1 t582x = 0x1451444044411 := by simp only [t582x,plane_cat,List.length_append,t581xl,t478xl,t581x0,t581x1,t581x2,t478x0,t478x1,t478x2] <;> decide
private theorem t582x2 : plane 2 t582x = 0x400040 := by simp only [t582x,plane_cat,List.length_append,t581xl,t478xl,t581x0,t581x1,t581x2,t478x0,t478x1,t478x2] <;> decide
private def t583x : List ℕ := [0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 4, 0, 1, 0, 2, 0, 1, 0]
private theorem t583xl : t583x.length = 25 := by decide
private theorem t583x0 : plane 0 t583x = 0x88a8a8 := by decide
private theorem t583x1 : plane 1 t583x = 0x208a22 := by decide
private theorem t583x2 : plane 2 t583x = 0x20000 := by decide
private def t584x : List ℕ := [3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1]
private theorem t584xl : t584x.length = 25 := by decide
private theorem t584x0 : plane 0 t584x = 0x1454445 := by decide
private theorem t584x1 : plane 1 t584x = 0x511011 := by decide
private theorem t584x2 : plane 2 t584x = 0x100 := by decide
private def t585x : List ℕ := t583x ++ t584x
private theorem t585xl : t585x.length = 50 := by simp only [t585x,plane_cat,List.length_append,t583xl,t584xl,t583x0,t583x1,t583x2,t584x0,t584x1,t584x2] <;> decide
private theorem t585x0 : plane 0 t585x = 0x28a888a88a8a8 := by simp only [t585x,plane_cat,List.length_append,t583xl,t584xl,t583x0,t583x1,t583x2,t584x0,t584x1,t584x2] <;> decide
private theorem t585x1 : plane 1 t585x = 0xa22022208a22 := by simp only [t585x,plane_cat,List.length_append,t583xl,t584xl,t583x0,t583x1,t583x2,t584x0,t584x1,t584x2] <;> decide
private theorem t585x2 : plane 2 t585x = 0x200020000 := by simp only [t585x,plane_cat,List.length_append,t583xl,t584xl,t583x0,t583x1,t583x2,t584x0,t584x1,t584x2] <;> decide
private def t586x : List ℕ := t582x ++ t585x
private theorem t586xl : t586x.length = 101 := by simp only [t586x,plane_cat,List.length_append,t582xl,t585xl,t582x0,t582x1,t582x2,t585x0,t585x1,t585x2] <;> decide
private theorem t586x0 : plane 0 t586x = 0x14544454454545115151115104 := by simp only [t586x,plane_cat,List.length_append,t582xl,t585xl,t582x0,t582x1,t582x2,t585x0,t585x1,t585x2] <;> decide
private theorem t586x1 : plane 1 t586x = 0x5110111045111451444044411 := by simp only [t586x,plane_cat,List.length_append,t582xl,t585xl,t582x0,t582x1,t582x2,t585x0,t585x1,t585x2] <;> decide
private theorem t586x2 : plane 2 t586x = 0x1000100000000000400040 := by simp only [t586x,plane_cat,List.length_append,t582xl,t585xl,t582x0,t582x1,t582x2,t585x0,t585x1,t585x2] <;> decide
private def t587x : List ℕ := [0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1]
private theorem t587xl : t587x.length = 26 := by decide
private theorem t587x0 : plane 0 t587x = 0x28a8a22 := by decide
private theorem t587x1 : plane 1 t587x = 0xa2228a := by decide
private theorem t587x2 : plane 2 t587x = 0x0 := by decide
private def t588x : List ℕ := t587x ++ t291x
private theorem t588xl : t588x.length = 51 := by simp only [t588x,plane_cat,List.length_append,t587xl,t291xl,t587x0,t587x1,t587x2,t291x0,t291x1,t291x2] <;> decide
private theorem t588x0 : plane 0 t588x = 0x2222a228a8a22 := by simp only [t588x,plane_cat,List.length_append,t587xl,t291xl,t587x0,t587x1,t587x2,t291x0,t291x1,t291x2] <;> decide
private theorem t588x1 : plane 1 t588x = 0x808880a2228a := by simp only [t588x,plane_cat,List.length_append,t587xl,t291xl,t587x0,t587x1,t587x2,t291x0,t291x1,t291x2] <;> decide
private theorem t588x2 : plane 2 t588x = 0x80008000000 := by simp only [t588x,plane_cat,List.length_append,t587xl,t291xl,t587x0,t587x1,t587x2,t291x0,t291x1,t291x2] <;> decide
private def t589x : List ℕ := [3, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3]
private theorem t589xl : t589x.length = 25 := by decide
private theorem t589x0 : plane 0 t589x = 0x1454445 := by decide
private theorem t589x1 : plane 1 t589x = 0x1110101 := by decide
private theorem t589x2 : plane 2 t589x = 0x1010 := by decide
private def t590x : List ℕ := t589x ++ t427x
private theorem t590xl : t590x.length = 50 := by simp only [t590x,plane_cat,List.length_append,t589xl,t427xl,t589x0,t589x1,t589x2,t427x0,t427x1,t427x2] <;> decide
private theorem t590x0 : plane 0 t590x = 0x445445454445 := by simp only [t590x,plane_cat,List.length_append,t589xl,t427xl,t589x0,t589x1,t589x2,t427x0,t427x1,t427x2] <;> decide
private theorem t590x1 : plane 1 t590x = 0x1011101110101 := by simp only [t590x,plane_cat,List.length_append,t589xl,t427xl,t589x0,t589x1,t589x2,t427x0,t427x1,t427x2] <;> decide
private theorem t590x2 : plane 2 t590x = 0x100010001010 := by simp only [t590x,plane_cat,List.length_append,t589xl,t427xl,t589x0,t589x1,t589x2,t427x0,t427x1,t427x2] <;> decide
private def t591x : List ℕ := t588x ++ t590x
private theorem t591xl : t591x.length = 101 := by simp only [t591x,plane_cat,List.length_append,t588xl,t590xl,t588x0,t588x1,t588x2,t590x0,t590x1,t590x2] <;> decide
private theorem t591x0 : plane 0 t591x = 0x222a22a2a222a222a228a8a22 := by simp only [t591x,plane_cat,List.length_append,t588xl,t590xl,t588x0,t588x1,t588x2,t590x0,t590x1,t590x2] <;> decide
private theorem t591x1 : plane 1 t591x = 0x8088808880808808880a2228a := by simp only [t591x,plane_cat,List.length_append,t588xl,t590xl,t588x0,t588x1,t588x2,t590x0,t590x1,t590x2] <;> decide
private theorem t591x2 : plane 2 t591x = 0x800080008080080008000000 := by simp only [t591x,plane_cat,List.length_append,t588xl,t590xl,t588x0,t588x1,t588x2,t590x0,t590x1,t590x2] <;> decide
private def t592x : List ℕ := t586x ++ t591x
private theorem t592xl : t592x.length = 202 := by simp only [t592x,plane_cat,List.length_append,t586xl,t591xl,t586x0,t586x1,t586x2,t591x0,t591x1,t591x2] <;> decide
private theorem t592x0 : plane 0 t592x = 0x44544545444544454451514454544454454545115151115104 := by simp only [t592x,plane_cat,List.length_append,t586xl,t591xl,t586x0,t586x1,t586x2,t591x0,t591x1,t591x2] <;> decide
private theorem t592x1 : plane 1 t592x = 0x101110111010110111014445145110111045111451444044411 := by simp only [t592x,plane_cat,List.length_append,t586xl,t591xl,t586x0,t586x1,t586x2,t591x0,t591x1,t591x2] <;> decide
private theorem t592x2 : plane 2 t592x = 0x10001000101001000100000000001000100000000000400040 := by simp only [t592x,plane_cat,List.length_append,t586xl,t591xl,t586x0,t586x1,t586x2,t591x0,t591x1,t591x2] <;> decide
private def t593x : List ℕ := [1, 0, 3, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0]
private theorem t593xl : t593x.length = 26 := by decide
private theorem t593x0 : plane 0 t593x = 0x1151115 := by decide
private theorem t593x1 : plane 1 t593x = 0x1440404 := by decide
private theorem t593x2 : plane 2 t593x = 0x4040 := by decide
private def t594x : List ℕ := t593x ++ t349x
private theorem t594xl : t594x.length = 51 := by simp only [t594x,plane_cat,List.length_append,t593xl,t349xl,t593x0,t593x1,t593x2,t349x0,t349x1,t349x2] <;> decide
private theorem t594x0 : plane 0 t594x = 0x4545115151115 := by simp only [t594x,plane_cat,List.length_append,t593xl,t349xl,t593x0,t593x1,t593x2,t349x0,t349x1,t349x2] <;> decide
private theorem t594x1 : plane 1 t594x = 0x5111451440404 := by simp only [t594x,plane_cat,List.length_append,t593xl,t349xl,t593x0,t593x1,t593x2,t349x0,t349x1,t349x2] <;> decide
private theorem t594x2 : plane 2 t594x = 0x4040 := by simp only [t594x,plane_cat,List.length_append,t593xl,t349xl,t593x0,t593x1,t593x2,t349x0,t349x1,t349x2] <;> decide
private def t595x : List ℕ := [0, 1, 0, 3, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0]
private theorem t595xl : t595x.length = 25 := by decide
private theorem t595x0 : plane 0 t595x = 0x88a88a := by decide
private theorem t595x1 : plane 1 t595x = 0x22208 := by decide
private theorem t595x2 : plane 2 t595x = 0x200020 := by decide
private def t596x : List ℕ := t595x ++ t478x
private theorem t596xl : t596x.length = 50 := by simp only [t596x,plane_cat,List.length_append,t595xl,t478xl,t595x0,t595x1,t595x2,t478x0,t478x1,t478x2] <;> decide
private theorem t596x0 : plane 0 t596x = 0x288a8a888a88a := by simp only [t596x,plane_cat,List.length_append,t595xl,t478xl,t595x0,t595x1,t595x2,t478x0,t478x1,t478x2] <;> decide
private theorem t596x1 : plane 1 t596x = 0xa28a22022208 := by simp only [t596x,plane_cat,List.length_append,t595xl,t478xl,t595x0,t595x1,t595x2,t478x0,t478x1,t478x2] <;> decide
private theorem t596x2 : plane 2 t596x = 0x200020 := by simp only [t596x,plane_cat,List.length_append,t595xl,t478xl,t595x0,t595x1,t595x2,t478x0,t478x1,t478x2] <;> decide
private def t597x : List ℕ := t594x ++ t596x
private theorem t597xl : t597x.length = 101 := by simp only [t597x,plane_cat,List.length_append,t594xl,t596xl,t594x0,t594x1,t594x2,t596x0,t596x1,t596x2] <;> decide
private theorem t597x0 : plane 0 t597x = 0x14454544454454545115151115 := by simp only [t597x,plane_cat,List.length_append,t594xl,t596xl,t594x0,t594x1,t594x2,t596x0,t596x1,t596x2] <;> decide
private theorem t597x1 : plane 1 t597x = 0x5145110111045111451440404 := by simp only [t597x,plane_cat,List.length_append,t594xl,t596xl,t594x0,t594x1,t594x2,t596x0,t596x1,t596x2] <;> decide
private theorem t597x2 : plane 2 t597x = 0x1000100000000004040 := by simp only [t597x,plane_cat,List.length_append,t594xl,t596xl,t594x0,t594x1,t594x2,t596x0,t596x1,t596x2] <;> decide
private def t598x : List ℕ := [0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 4, 0]
private theorem t598xl : t598x.length = 25 := by decide
private theorem t598x0 : plane 0 t598x = 0x8a8a8 := by decide
private theorem t598x1 : plane 1 t598x = 0x228a22 := by decide
private theorem t598x2 : plane 2 t598x = 0x800000 := by decide
private def t599x : List ℕ := t598x ++ t402x
private theorem t599xl : t599x.length = 50 := by simp only [t599x,plane_cat,List.length_append,t598xl,t402xl,t598x0,t598x1,t598x2,t402x0,t402x1,t402x2] <;> decide
private theorem t599x0 : plane 0 t599x = 0x2a222a208a8a8 := by simp only [t599x,plane_cat,List.length_append,t598xl,t402xl,t598x0,t598x1,t598x2,t402x0,t402x1,t402x2] <;> decide
private theorem t599x1 : plane 1 t599x = 0x880888228a22 := by simp only [t599x,plane_cat,List.length_append,t598xl,t402xl,t598x0,t598x1,t598x2,t402x0,t402x1,t402x2] <;> decide
private theorem t599x2 : plane 2 t599x = 0x8000800000 := by simp only [t599x,plane_cat,List.length_append,t598xl,t402xl,t598x0,t598x1,t598x2,t402x0,t402x1,t402x2] <;> decide
private def t600x : List ℕ := t140x ++ t543x
private theorem t600xl : t600x.length = 50 := by simp only [t600x,plane_cat,List.length_append,t140xl,t543xl,t140x0,t140x1,t140x2,t543x0,t543x1,t543x2] <;> decide
private theorem t600x0 : plane 0 t600x = 0xa2a2a2a288a8 := by simp only [t600x,plane_cat,List.length_append,t140xl,t543xl,t140x0,t140x1,t140x2,t543x0,t543x1,t543x2] <;> decide
private theorem t600x1 : plane 1 t600x = 0x2888a2888a28a := by simp only [t600x,plane_cat,List.length_append,t140xl,t543xl,t140x0,t140x1,t140x2,t543x0,t543x1,t543x2] <;> decide
private theorem t600x2 : plane 2 t600x = 0x0 := by simp only [t600x,plane_cat,List.length_append,t140xl,t543xl,t140x0,t140x1,t140x2,t543x0,t543x1,t543x2] <;> decide
private def t601x : List ℕ := t599x ++ t600x
private theorem t601xl : t601x.length = 100 := by simp only [t601x,plane_cat,List.length_append,t599xl,t600xl,t599x0,t599x1,t599x2,t600x0,t600x1,t600x2] <;> decide
private theorem t601x0 : plane 0 t601x = 0x28a8a8a8a22a2a222a208a8a8 := by simp only [t601x,plane_cat,List.length_append,t599xl,t600xl,t599x0,t599x1,t599x2,t600x0,t600x1,t600x2] <;> decide
private theorem t601x1 : plane 1 t601x = 0xa2228a2228a28880888228a22 := by simp only [t601x,plane_cat,List.length_append,t599xl,t600xl,t599x0,t599x1,t599x2,t600x0,t600x1,t600x2] <;> decide
private theorem t601x2 : plane 2 t601x = 0x8000800000 := by simp only [t601x,plane_cat,List.length_append,t599xl,t600xl,t599x0,t599x1,t599x2,t600x0,t600x1,t600x2] <;> decide
private def t602x : List ℕ := t597x ++ t601x
private theorem t602xl : t602x.length = 201 := by simp only [t602x,plane_cat,List.length_append,t597xl,t601xl,t597x0,t597x1,t597x2,t601x0,t601x1,t601x2] <;> decide
private theorem t602x0 : plane 0 t602x = 0x51515151445454445441151514454544454454545115151115 := by simp only [t602x,plane_cat,List.length_append,t597xl,t601xl,t597x0,t597x1,t597x2,t601x0,t601x1,t601x2] <;> decide
private theorem t602x1 : plane 1 t602x = 0x144451444514511011104514445145110111045111451440404 := by simp only [t602x,plane_cat,List.length_append,t597xl,t601xl,t597x0,t597x1,t597x2,t601x0,t601x1,t601x2] <;> decide
private theorem t602x2 : plane 2 t602x = 0x100010000000000001000100000000004040 := by simp only [t602x,plane_cat,List.length_append,t597xl,t601xl,t597x0,t597x1,t597x2,t601x0,t601x1,t601x2] <;> decide
private def t603x : List ℕ := t592x ++ t602x
private theorem t603xl : t603x.length = 403 := by simp only [t603x,plane_cat,List.length_append,t592xl,t602xl,t592x0,t592x1,t592x2,t602x0,t602x1,t602x2] <;> decide
private theorem t603x0 : plane 0 t603x = 0x14545454511515111510454545115151115115151445454445444544545444544454451514454544454454545115151115104 := by simp only [t603x,plane_cat,List.length_append,t592xl,t602xl,t592x0,t592x1,t592x2,t602x0,t602x1,t602x2] <;> decide
private theorem t603x1 : plane 1 t603x = 0x51114511145144404441145111451444044411444514510101101110111010110111014445145110111045111451444044411 := by simp only [t603x,plane_cat,List.length_append,t592xl,t602xl,t592x0,t592x1,t592x2,t602x0,t602x1,t602x2] <;> decide
private theorem t603x2 : plane 2 t603x = 0x40004000000000000400040000000001010010001000101001000100000000001000100000000000400040 := by simp only [t603x,plane_cat,List.length_append,t592xl,t602xl,t592x0,t592x1,t592x2,t602x0,t602x1,t602x2] <;> decide
private def t604x : List ℕ := [0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 4, 0, 1, 0, 2, 0]
private theorem t604xl : t604x.length = 25 := by decide
private theorem t604x0 : plane 0 t604x = 0x20a8a2 := by decide
private theorem t604x1 : plane 1 t604x = 0x822228 := by decide
private theorem t604x2 : plane 2 t604x = 0x80000 := by decide
private def t605x : List ℕ := t475x ++ t604x
private theorem t605xl : t605x.length = 51 := by simp only [t605x,plane_cat,List.length_append,t475xl,t604xl,t475x0,t475x1,t475x2,t604x0,t604x1,t604x2] <;> decide
private theorem t605x0 : plane 0 t605x = 0x82a288a8a8a2 := by simp only [t605x,plane_cat,List.length_append,t475xl,t604xl,t475x0,t475x1,t475x2,t604x0,t604x1,t604x2] <;> decide
private theorem t605x1 : plane 1 t605x = 0x20888a28a2228 := by simp only [t605x,plane_cat,List.length_append,t475xl,t604xl,t475x0,t475x1,t475x2,t604x0,t604x1,t604x2] <;> decide
private theorem t605x2 : plane 2 t605x = 0x200000000000 := by simp only [t605x,plane_cat,List.length_append,t475xl,t604xl,t475x0,t475x1,t475x2,t604x0,t604x1,t604x2] <;> decide
private def t606x : List ℕ := t605x ++ t362x
private theorem t606xl : t606x.length = 101 := by simp only [t606x,plane_cat,List.length_append,t605xl,t362xl,t605x0,t605x1,t605x2,t362x0,t362x1,t362x2] <;> decide
private theorem t606x0 : plane 0 t606x = 0x2a288a8a888a882a288a8a8a2 := by simp only [t606x,plane_cat,List.length_append,t605xl,t362xl,t605x0,t605x1,t605x2,t362x0,t362x1,t362x2] <;> decide
private theorem t606x1 : plane 1 t606x = 0x888a28a2202220888a28a2228 := by simp only [t606x,plane_cat,List.length_append,t605xl,t362xl,t605x0,t605x1,t605x2,t362x0,t362x1,t362x2] <;> decide
private theorem t606x2 : plane 2 t606x = 0x2000200000000000 := by simp only [t606x,plane_cat,List.length_append,t605xl,t362xl,t605x0,t605x1,t605x2,t362x0,t362x1,t362x2] <;> decide
private def t607x : List ℕ := t507x ++ t395x
private theorem t607xl : t607x.length = 50 := by simp only [t607x,plane_cat,List.length_append,t507xl,t395xl,t507x0,t507x1,t507x2,t395x0,t395x1,t395x2] <;> decide
private theorem t607x0 : plane 0 t607x = 0x545444544115 := by simp only [t607x,plane_cat,List.length_append,t507xl,t395xl,t507x0,t507x1,t507x2,t395x0,t395x1,t395x2] <;> decide
private theorem t607x1 : plane 1 t607x = 0x1451101110451 := by simp only [t607x,plane_cat,List.length_append,t507xl,t395xl,t507x0,t507x1,t507x2,t395x0,t395x1,t395x2] <;> decide
private theorem t607x2 : plane 2 t607x = 0x10001000 := by simp only [t607x,plane_cat,List.length_append,t507xl,t395xl,t507x0,t507x1,t507x2,t395x0,t395x1,t395x2] <;> decide
private def t608x : List ℕ := t550x ++ t466x
private theorem t608xl : t608x.length = 50 := by simp only [t608x,plane_cat,List.length_append,t550xl,t466xl,t550x0,t550x1,t550x2,t466x0,t466x1,t466x2] <;> decide
private theorem t608x0 : plane 0 t608x = 0x1444544545451 := by simp only [t608x,plane_cat,List.length_append,t550xl,t466xl,t550x0,t550x1,t550x2,t466x0,t466x1,t466x2] <;> decide
private theorem t608x1 : plane 1 t608x = 0x1101110451114 := by simp only [t608x,plane_cat,List.length_append,t550xl,t466xl,t550x0,t550x1,t550x2,t466x0,t466x1,t466x2] <;> decide
private theorem t608x2 : plane 2 t608x = 0x10001000000 := by simp only [t608x,plane_cat,List.length_append,t550xl,t466xl,t550x0,t550x1,t550x2,t466x0,t466x1,t466x2] <;> decide
private def t609x : List ℕ := t607x ++ t608x
private theorem t609xl : t609x.length = 100 := by simp only [t609x,plane_cat,List.length_append,t607xl,t608xl,t607x0,t607x1,t607x2,t608x0,t608x1,t608x2] <;> decide
private theorem t609x0 : plane 0 t609x = 0x5111511515144545444544115 := by simp only [t609x,plane_cat,List.length_append,t607xl,t608xl,t607x0,t607x1,t607x2,t608x0,t608x1,t608x2] <;> decide
private theorem t609x1 : plane 1 t609x = 0x4404441144451451101110451 := by simp only [t609x,plane_cat,List.length_append,t607xl,t608xl,t607x0,t607x1,t607x2,t608x0,t608x1,t608x2] <;> decide
private theorem t609x2 : plane 2 t609x = 0x40004000000000010001000 := by simp only [t609x,plane_cat,List.length_append,t607xl,t608xl,t607x0,t607x1,t607x2,t608x0,t608x1,t608x2] <;> decide
private def t610x : List ℕ := t606x ++ t609x
private theorem t610xl : t610x.length = 201 := by simp only [t610x,plane_cat,List.length_append,t606xl,t609xl,t606x0,t606x1,t606x2,t609x0,t609x1,t609x2] <;> decide
private theorem t610x0 : plane 0 t610x = 0xa222a22a2a288a8a888a8822a2a288a8a888a882a288a8a8a2 := by simp only [t610x,plane_cat,List.length_append,t606xl,t609xl,t606x0,t606x1,t606x2,t609x0,t609x1,t609x2] <;> decide
private theorem t610x1 : plane 1 t610x = 0x88088822888a28a22022208a2888a28a2202220888a28a2228 := by simp only [t610x,plane_cat,List.length_append,t606xl,t609xl,t606x0,t606x1,t606x2,t609x0,t609x1,t609x2] <;> decide
private theorem t610x2 : plane 2 t610x = 0x800080000000000200020000000000002000200000000000 := by simp only [t610x,plane_cat,List.length_append,t606xl,t609xl,t606x0,t606x1,t606x2,t609x0,t609x1,t609x2] <;> decide
private def t611x : List ℕ := [1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0]
private theorem t611xl : t611x.length = 26 := by decide
private theorem t611x0 : plane 0 t611x = 0x1451151 := by decide
private theorem t611x1 : plane 1 t611x = 0x1114514 := by decide
private theorem t611x2 : plane 2 t611x = 0x0 := by decide
private def t612x : List ℕ := [1, 0, 2, 0, 3, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4]
private theorem t612xl : t612x.length = 25 := by decide
private theorem t612x0 : plane 0 t612x = 0x454451 := by decide
private theorem t612x1 : plane 1 t612x = 0x111014 := by decide
private theorem t612x2 : plane 2 t612x = 0x1000100 := by decide
private def t613x : List ℕ := t611x ++ t612x
private theorem t613xl : t613x.length = 51 := by simp only [t613x,plane_cat,List.length_append,t611xl,t612xl,t611x0,t611x1,t611x2,t612x0,t612x1,t612x2] <;> decide
private theorem t613x0 : plane 0 t613x = 0x1151145451151 := by simp only [t613x,plane_cat,List.length_append,t611xl,t612xl,t611x0,t611x1,t611x2,t612x0,t612x1,t612x2] <;> decide
private theorem t613x1 : plane 1 t613x = 0x444051114514 := by simp only [t613x,plane_cat,List.length_append,t611xl,t612xl,t611x0,t611x1,t611x2,t612x0,t612x1,t612x2] <;> decide
private theorem t613x2 : plane 2 t613x = 0x4000400000000 := by simp only [t613x,plane_cat,List.length_append,t611xl,t612xl,t611x0,t611x1,t611x2,t612x0,t612x1,t612x2] <;> decide
private def t614x : List ℕ := t558x ++ t560x
private theorem t614xl : t614x.length = 50 := by simp only [t614x,plane_cat,List.length_append,t558xl,t560xl,t558x0,t558x1,t558x2,t560x0,t560x1,t560x2] <;> decide
private theorem t614x0 : plane 0 t614x = 0x22a22a2a222a2 := by simp only [t614x,plane_cat,List.length_append,t558xl,t560xl,t558x0,t558x1,t558x2,t560x0,t560x1,t560x2] <;> decide
private theorem t614x1 : plane 1 t614x = 0x888088808088 := by simp only [t614x,plane_cat,List.length_append,t558xl,t560xl,t558x0,t558x1,t558x2,t560x0,t560x1,t560x2] <;> decide
private theorem t614x2 : plane 2 t614x = 0x800080800 := by simp only [t614x,plane_cat,List.length_append,t558xl,t560xl,t558x0,t558x1,t558x2,t560x0,t560x1,t560x2] <;> decide
private def t615x : List ℕ := t613x ++ t614x
private theorem t615xl : t615x.length = 101 := by simp only [t615x,plane_cat,List.length_append,t613xl,t614xl,t613x0,t613x1,t613x2,t614x0,t614x1,t614x2] <;> decide
private theorem t615x0 : plane 0 t615x = 0x11511515111511151145451151 := by simp only [t615x,plane_cat,List.length_append,t613xl,t614xl,t613x0,t613x1,t613x2,t614x0,t614x1,t614x2] <;> decide
private theorem t615x1 : plane 1 t615x = 0x4440444040440444051114514 := by simp only [t615x,plane_cat,List.length_append,t613xl,t614xl,t613x0,t613x1,t613x2,t614x0,t614x1,t614x2] <;> decide
private theorem t615x2 : plane 2 t615x = 0x4000404004000400000000 := by simp only [t615x,plane_cat,List.length_append,t613xl,t614xl,t613x0,t613x1,t613x2,t614x0,t614x1,t614x2] <;> decide
private def t616x : List ℕ := t297x ++ t344x
private theorem t616xl : t616x.length = 50 := by simp only [t616x,plane_cat,List.length_append,t297xl,t344xl,t297x0,t297x1,t297x2,t344x0,t344x1,t344x2] <;> decide
private theorem t616x0 : plane 0 t616x = 0x2288a8a888a88 := by simp only [t616x,plane_cat,List.length_append,t297xl,t344xl,t297x0,t297x1,t297x2,t344x0,t344x1,t344x2] <;> decide
private theorem t616x1 : plane 1 t616x = 0x8a28a2020220 := by simp only [t616x,plane_cat,List.length_append,t297xl,t344xl,t297x0,t297x1,t297x2,t344x0,t344x1,t344x2] <;> decide
private theorem t616x2 : plane 2 t616x = 0x202002 := by simp only [t616x,plane_cat,List.length_append,t297xl,t344xl,t297x0,t297x1,t297x2,t344x0,t344x1,t344x2] <;> decide
private def t617x : List ℕ := [0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 5, 0, 1, 0, 2, 0, 1, 0]
private theorem t617xl : t617x.length = 25 := by decide
private theorem t617x0 : plane 0 t617x = 0x8a8a88 := by decide
private theorem t617x1 : plane 1 t617x = 0x202220 := by decide
private theorem t617x2 : plane 2 t617x = 0x20002 := by decide
private def t618x : List ℕ := [3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 5]
private theorem t618xl : t618x.length = 25 := by decide
private theorem t618x0 : plane 0 t618x = 0x1454445 := by decide
private theorem t618x1 : plane 1 t618x = 0x111011 := by decide
private theorem t618x2 : plane 2 t618x = 0x1000100 := by decide
private def t619x : List ℕ := t617x ++ t618x
private theorem t619xl : t619x.length = 50 := by simp only [t619x,plane_cat,List.length_append,t617xl,t618xl,t617x0,t617x1,t617x2,t618x0,t618x1,t618x2] <;> decide
private theorem t619x0 : plane 0 t619x = 0x28a888a8a8a88 := by simp only [t619x,plane_cat,List.length_append,t617xl,t618xl,t617x0,t617x1,t617x2,t618x0,t618x1,t618x2] <;> decide
private theorem t619x1 : plane 1 t619x = 0x222022202220 := by simp only [t619x,plane_cat,List.length_append,t617xl,t618xl,t617x0,t617x1,t617x2,t618x0,t618x1,t618x2] <;> decide
private theorem t619x2 : plane 2 t619x = 0x2000200020002 := by simp only [t619x,plane_cat,List.length_append,t617xl,t618xl,t617x0,t617x1,t617x2,t618x0,t618x1,t618x2] <;> decide
private def t620x : List ℕ := t616x ++ t619x
private theorem t620xl : t620x.length = 100 := by simp only [t620x,plane_cat,List.length_append,t616xl,t619xl,t616x0,t616x1,t616x2,t619x0,t619x1,t619x2] <;> decide
private theorem t620x0 : plane 0 t620x = 0xa2a222a2a2a22288a8a888a88 := by simp only [t620x,plane_cat,List.length_append,t616xl,t619xl,t616x0,t616x1,t616x2,t619x0,t619x1,t619x2] <;> decide
private theorem t620x1 : plane 1 t620x = 0x8880888088808a28a2020220 := by simp only [t620x,plane_cat,List.length_append,t616xl,t619xl,t616x0,t616x1,t616x2,t619x0,t619x1,t619x2] <;> decide
private theorem t620x2 : plane 2 t620x = 0x8000800080008000000202002 := by simp only [t620x,plane_cat,List.length_append,t616xl,t619xl,t616x0,t616x1,t616x2,t619x0,t619x1,t619x2] <;> decide
private def t621x : List ℕ := t615x ++ t620x
private theorem t621xl : t621x.length = 201 := by simp only [t621x,plane_cat,List.length_append,t615xl,t620xl,t615x0,t615x1,t615x2,t620x0,t620x1,t620x2] <;> decide
private theorem t621x0 : plane 0 t621x = 0x145444545454445115151115111511515111511151145451151 := by simp only [t621x,plane_cat,List.length_append,t615xl,t620xl,t615x0,t615x1,t615x2,t620x0,t620x1,t620x2] <;> decide
private theorem t621x1 : plane 1 t621x = 0x11101110111011451440404404440444040440444051114514 := by simp only [t621x,plane_cat,List.length_append,t615xl,t620xl,t615x0,t615x1,t615x2,t620x0,t620x1,t620x2] <;> decide
private theorem t621x2 : plane 2 t621x = 0x100010001000100000004040040004000404004000400000000 := by simp only [t621x,plane_cat,List.length_append,t615xl,t620xl,t615x0,t615x1,t615x2,t620x0,t620x1,t620x2] <;> decide
private def t622x : List ℕ := t610x ++ t621x
private theorem t622xl : t622x.length = 402 := by simp only [t622x,plane_cat,List.length_append,t610xl,t621xl,t610x0,t610x1,t610x2,t621x0,t621x1,t621x2] <;> decide
private theorem t622x0 : plane 0 t622x = 0x28a888a8a8a888a22a2a222a222a22a2a222a222a228a8a22a2a222a22a2a288a8a888a8822a2a288a8a888a882a288a8a8a2 := by simp only [t622x,plane_cat,List.length_append,t610xl,t621xl,t610x0,t610x1,t610x2,t621x0,t621x1,t621x2] <;> decide
private theorem t622x1 : plane 1 t622x = 0x222022202220228a28808088088808880808808880a2228a2888088822888a28a22022208a2888a28a2202220888a28a2228 := by simp only [t622x,plane_cat,List.length_append,t610xl,t621xl,t610x0,t610x1,t610x2,t621x0,t621x1,t621x2] <;> decide
private theorem t622x2 : plane 2 t622x = 0x20002000200020000000808008000800080800800080000000000800080000000000200020000000000002000200000000000 := by simp only [t622x,plane_cat,List.length_append,t610xl,t621xl,t610x0,t610x1,t610x2,t621x0,t621x1,t621x2] <;> decide
private def t623x : List ℕ := t603x ++ t622x
private theorem t623xl : t623x.length = 805 := by simp only [t623x,plane_cat,List.length_append,t603xl,t622xl,t603x0,t603x1,t603x2,t622x0,t622x1,t622x2] <;> decide
private theorem t623x0 : plane 0 t623x = 0x1454445454544451151511151115115151115111511454511515111511515144545444544115151445454445441514454545114545454511515111510454545115151115115151445454445444544545444544454451514454544454454545115151115104 := by simp only [t623x,plane_cat,List.length_append,t603xl,t622xl,t603x0,t603x1,t603x2,t622x0,t622x1,t622x2] <;> decide
private theorem t623x1 : plane 1 t623x = 0x111011101110114514404044044404440404404440511145144404441144451451101110451444514511011104445145111451114511145144404441145111451444044411444514510101101110111010110111014445145110111045111451444044411 := by simp only [t623x,plane_cat,List.length_append,t603xl,t622xl,t603x0,t603x1,t603x2,t622x0,t622x1,t622x2] <;> decide
private theorem t623x2 : plane 2 t623x = 0x1000100010001000000040400400040004040040004000000000040004000000000010001000000000000100010000000000000000000000000040004000000000000400040000000001010010001000101001000100000000001000100000000000400040 := by simp only [t623x,plane_cat,List.length_append,t603xl,t622xl,t603x0,t603x1,t603x2,t622x0,t622x1,t622x2] <;> decide
private def t624x : List ℕ := t580x ++ t623x
private theorem t624xl : t624x.length = 1611 := by simp only [t624x,plane_cat,List.length_append,t580xl,t623xl,t580x0,t580x1,t580x2,t623x0,t623x1,t623x2] <;> decide
private theorem t624x0 : plane 0 t624x = 0x5151115151511144545444544454454544454445445151445454445445454511515111510454545115151115105451151514451515151445454445441151514454544454454545115151115111511515111511151145451151511151151514454544454411515144545444544151445454511454545451151511151045454511515111511511515144545444544454454544454445445151445454445445454511515111510454545115151115105451151514451515151445454445441151514454544454454545115 := by simp only [t624x,plane_cat,List.length_append,t580xl,t623xl,t580x0,t580x1,t580x2,t623x0,t623x1,t623x2] <;> decide
private theorem t624x1 : plane 1 t624x = 0x444044404440451451010110111011101011011101444514511011104511145144404441145111451444044411114514445144451444514511011104514445145110111045111451440404404440444040440444051114514440444114445145110111045144451451101110444514511145111451114514440444114511145144404441145144451451010110111011101011011101444514511011104511145144404441145111451444044411114514445144451444514511011104514445145110111045111451 := by simp only [t624x,plane_cat,List.length_append,t580xl,t623xl,t580x0,t580x1,t580x2,t623x0,t623x1,t623x2] <;> decide
private theorem t624x2 : plane 2 t624x = 0x4000400040004000000101001000100010100100010000000000100010000000000040004000000000000400040000000000000000000000000100010000000000001000100000000004040040004000404004000400000000004000400000000001000100000000000010001000000000000000000000000004000400000000000040004000000000000101001000100010100100010000000000100010000000000040004000000000000400040000000000000000000000000100010000000000001000100000000 := by simp only [t624x,plane_cat,List.length_append,t580xl,t623xl,t580x0,t580x1,t580x2,t623x0,t623x1,t623x2] <;> decide
private def t625x : List ℕ := t534x ++ t624x
private theorem t625xl : t625x.length = 3223 := by simp only [t625x,plane_cat,List.length_append,t534xl,t624xl,t534x0,t534x1,t534x2,t624x0,t624x1,t624x2] <;> decide
private theorem t625x0 : plane 0 t625x = 0x51511151515111445454445444544545444544454451514454544454454545115151115104545451151511151054511515144515151514454544454411515144545444544545451151511151115115151115111511454511515111511515144545444544115151445454445441514454545114545454511515111510454545115151115115115151445454445444544545444544454451514454544454454545115151115104545451151511151054511515144515151514454544454411515144545444544545451151514445444511515111511151151511151115114545115151115115151445454445441151514454544454415144545451145454545115151115104545451151511151151514454544454445445454445444544515144545444544545451151511151045454511515111510545115151445151515144545444544115151445454445445445454511515111511151151511151115114545115151115115151445454445441151514454544454415144545451145454545115151115104545451151511151151514454545 := by simp only [t625x,plane_cat,List.length_append,t534xl,t624xl,t534x0,t534x1,t534x2,t624x0,t624x1,t624x2] <;> decide
private theorem t625x1 : plane 1 t625x = 0x4440444044404514510101101110111010110111014445145110111045111451444044411451114514440444111145144451444514445145110111045144451451101110451114514404044044404440404404440511145144404441144451451101110451444514511011104445145111451114511145144404441145111451444044411451444514510101101110111010110111014445145110111045111451444044411451114514440444111145144451444514445145110111045144451451101110451114514445011101145144040440444044404044044405111451444044411444514511011104514445145110111044451451114511145111451444044411451114514440444114445145101011011101110101101110144451451101110451114514440444114511145144404441111451444514445144451451101110451444514511011104514511145144040440444044404044044405111451444044411444514511011104514445145110111044451451114511145111451444044411451114514440444114445145111 := by simp only [t625x,plane_cat,List.length_append,t534xl,t624xl,t534x0,t534x1,t534x2,t624x0,t624x1,t624x2] <;> decide
private theorem t625x2 : plane 2 t625x = 0x40004000400040000001010010001000101001000100000000001000100000000000400040000000000004000400000000000000000000000001000100000000000010001000000000040400400040004040040004000000000040004000000000010001000000000000100010000000000000000000000000040004000000000000400040000000000001010010001000101001000100000000001000100000000000400040000000000004000400000000000000000000000001000100000000000010001000000000000100010000000404004000400040400400040000000000400040000000000100010000000000001000100000000000000000000000000400040000000000004000400000000010100100010001010010001000000000010001000000000004000400000000000040004000000000000000000000000010001000000000000100010000000000000404004000400040400400040000000000400040000000000100010000000000001000100000000000000000000000000400040000000000004000400000000000 := by simp only [t625x,plane_cat,List.length_append,t534xl,t624xl,t534x0,t534x1,t534x2,t624x0,t624x1,t624x2] <;> decide
private def t626x : List ℕ := t441x ++ t625x
private theorem t626xl : t626x.length = 6446 := by simp only [t626x,plane_cat,List.length_append,t441xl,t625xl,t441x0,t441x1,t441x2,t625x0,t625x1,t625x2] <;> decide
private theorem t626x0 : plane 0 t626x = 0x28a888a8a8a888a22a2a222a222a22a2a222a222a228a8a22a2a222a22a2a288a8a888a8822a2a288a8a888a882a288a8a8a228a8a8a8a22a2a222a208a8a8a22a2a222a22a2a288a8a888a888a88a8a888a888a88a2a288a8a888a88a8a8a22a2a222a208a8a8a22a2a222a20a8a22a2a288a2a2a2a288a8a888a8822a2a288a8a888a88a88a8a8a22a2a222a222a22a2a222a222a228a8a22a2a222a22a2a288a8a888a8822a2a288a8a888a882a288a8a8a228a8a8a8a22a2a222a208a8a8a22a2a222a22a2a288a8a8a222a22288a8a888a888a88a8a888a888a88a2a288a8a888a88a8a8a22a2a222a208a8a8a22a2a222a20a8a22a2a288a2a2a2a288a8a888a8822a2a288a8a888a88a8a8a22a2a222a222a22a2a222a222a228a8a22a2a222a22a2a288a8a888a8822a2a288a8a888a882a288a8a8a228a8a8a8a22a2a222a208a8a8a22a2a222a22a22a2a288a8a888a888a88a8a888a888a88a2a288a8a888a88a8a8a22a2a222a208a8a8a22a2a222a20a8a22a2a288a2a2a2a288a8a888a8822a2a288a8a888a88a8a8a22a2a28a8a888a8a8a888a22a2a222a222a22a2a222a222a228a8a22a2a222a22a2a288a8a888a8822a2a288a8a888a882a288a8a8a228a8a8a8a22a2a222a208a8a8a22a2a222a22a2a288a8a888a888a88a8a888a888a88a2a288a8a888a88a8a8a22a2a222a208a8a8a22a2a222a20a8a22a2a288a2a2a2a288a8a888a8822a2a288a8a888a88a88a8a8a22a2a222a222a22a2a222a222a228a8a22a2a222a22a2a288a8a888a8822a2a288a8a888a882a288a8a8a228a8a8a8a22a2a222a208a8a8a22a2a222a22a2a288a8a8a222a22288a8a888a888a88a8a888a888a88a2a288a8a888a88a8a8a22a2a222a208a8a8a22a2a222a20a8a22a2a288a2a2a2a288a8a888a8822a2a288a8a888a88a8a8a22a2a222a222a22a2a222a222a228a8a22a2a222a22a2a288a8a888a8822a2a288a8a888a882a288a8a8a228a8a8a8a22a2a222a208a8a8a22a2a222a22a22a2a288a8a888a888a88a8a888a888a88a2a288a8a888a88a8a8a22a2a222a208a8a8a22a2a222a20a8a22a2a288a2a2a2a288a8a888a8822a2a288a8a888a88a8a8a22a2a := by simp only [t626x,plane_cat,List.length_append,t441xl,t625xl,t441x0,t441x1,t441x2,t625x0,t625x1,t625x2] <;> decide
private theorem t626x1 : plane 1 t626x = 0x222022202220228a28808088088808880808808880a2228a2888088822888a28a22022208a2888a28a2202220888a28a2228a2228a2228a28880888228a2228a2888088822888a28a2020220222022202022022202888a28a22022208a2228a28880888228a2228a2888088822228a2888a2888a2888a28a22022208a2888a28a22022208a28a2228a28808088088808880808808880a2228a2888088822888a28a22022208a2888a28a2202220888a28a2228a2228a2228a28880888228a2228a2888088822888a28a2228088808a28a2020220222022202022022202888a28a22022208a2228a28880888228a2228a2888088822228a2888a2888a2888a28a22022208a2888a28a22022208a2228a28808088088808880808808880a2228a2888088822888a28a22022208a2888a28a2202220888a28a2228a2228a2228a28880888228a2228a28880888228a2888a28a2020220222022202022022202888a28a22022208a2228a28880888228a2228a2888088822228a2888a2888a2888a28a22022208a2888a28a22022208a2228a2888a0222022202220228a28808088088808880808808880a2228a2888088822888a28a22022208a2888a28a2202220888a28a2228a2228a2228a28880888228a2228a2888088822888a28a2020220222022202022022202888a28a22022208a2228a28880888228a2228a2888088822228a2888a2888a2888a28a22022208a2888a28a22022208a28a2228a28808088088808880808808880a2228a2888088822888a28a22022208a2888a28a2202220888a28a2228a2228a2228a28880888228a2228a2888088822888a28a2228088808a28a2020220222022202022022202888a28a22022208a2228a28880888228a2228a2888088822228a2888a2888a2888a28a22022208a2888a28a22022208a2228a28808088088808880808808880a2228a2888088822888a28a22022208a2888a28a2202220888a28a2228a2228a2228a28880888228a2228a28880888228a2888a28a2020220222022202022022202888a28a22022208a2228a28880888228a2228a2888088822228a2888a2888a2888a28a22022208a2888a28a22022208a2228a288 := by simp only [t626x,plane_cat,List.length_append,t441xl,t625xl,t441x0,t441x1,t441x2,t625x0,t625x1,t625x2] <;> decide
private theorem t626x2 : plane 2 t626x = 0x2000200020002000000080800800080008080080008000000000080008000000000020002000000000000200020000000000000000000000000080008000000000000800080000000002020020002000202002000200000000002000200000000000800080000000000008000800000000000000000000000002000200000000000020002000000000000080800800080008080080008000000000080008000000000020002000000000000200020000000000000000000000000080008000000000000800080000000000008000800000020200200020002020020002000000000020002000000000008000800000000000080008000000000000000000000000020002000000000000200020000000000808008000800080800800080000000000800080000000000200020000000000002000200000000000000000000000000800080000000000008000800000000000020200200020002020020002000000000020002000000000008000800000000000080008000000000000000000000000020002000000000000200020000000000002000200020002000000080800800080008080080008000000000080008000000000020002000000000000200020000000000000000000000000080008000000000000800080000000002020020002000202002000200000000002000200000000000800080000000000008000800000000000000000000000002000200000000000020002000000000000080800800080008080080008000000000080008000000000020002000000000000200020000000000000000000000000080008000000000000800080000000000008000800000020200200020002020020002000000000020002000000000008000800000000000080008000000000000000000000000020002000000000000200020000000000808008000800080800800080000000000800080000000000200020000000000002000200000000000000000000000000800080000000000008000800000000000020200200020002020020002000000000020002000000000008000800000000000080008000000000000000000000000020002000000000000200020000000000 := by simp only [t626x,plane_cat,List.length_append,t441xl,t625xl,t441x0,t441x1,t441x2,t625x0,t625x1,t625x2] <;> decide
private def target := t233x ++ t626x ++ t233x
private def test (p : ℕ) := check37 0x144545451151514894454511288a8b444a22a2c4a22522225115168894454511288a8a8a22a2a291288a8a225115168894454589444a4444a22a2d11288a8a288944545451151514894454511288a8b444a22a2c4a225222251151688944545112889515288a8a8a22a2a291288a8a225115168894454589444a4444a22a2d11288a8a22511515144545452251151444a22a2d11288a8b128894888944545a22511514511288a8a8a22a2a291288a8a225115168894454589444a4444a22a2d11288a8a22511288a8a8a22a2a511515144545452251151444a22a2d11288a8b128894888944545a2251151444a22a2a288a8a8a44a22a288944545a22511516251129111288a8b444a22a28a22511515144545452251151444a22a2d11288a8b128894888944545a2251151444a225454a22a2a288a8a8a44a22a288944545a22511516251129111288a8b444a22a288944545451151514894454511288a8b444a22a2c4a2252222511516889445451444a22a2a288a8a8a44a22a288944545a22511516251129111288a8b444a22a2889444a2a2a222a2a2a22288a8a888a888a88a8a888a888a88a2a288a8a888a88a8a8a22a2a222a208a8a8a22a2a222a20a8a22a2a288a2a2a2a288a8a888a8822a2a288a8a888a88a8a8a22a2a222a222a22a2a222a222a228a8a22a2a222a22a2a288a8a888a8822a2a288a8a888a882a288a8a8a228a8a8a8a22a2a222a208a8a8a22a2a222a22a22a2a288a8a888a888a88a8a888a888a88a2a288a8a888a88a8a8a22a2a222a208a8a8a22a2a222a20a8a22a2a288a2a2a2a288a8a888a8822a2a288a8a888a88a8a8a22a2a2888a888a22a2a222a222a22a2a222a222a228a8a22a2a222a22a2a288a8a888a8822a2a288a8a888a882a288a8a8a228a8a8a8a22a2a222a208a8a8a22a2a222a22a2a288a8a888a888a88a8a888a888a88a2a288a8a888a88a8a8a22a2a222a208a8a8a22a2a222a20a8a22a2a288a2a2a2a288a8a888a8822a2a288a8a888a88a88a8a8a22a2a222a222a22a2a222a222a228a8a22a2a222a22a2a288a8a888a8822a2a288a8a888a882a288a8a8a228a8a8a8a22a2a222a208a8a8a22a2a222a22a2a288a8a8a2a2a222a2a2a22288a8a888a888a88a8a888a888a88a2a288a8a888a88a8a8a22a2a222a208a8a8a22a2a222a20a8a22a2a288a2a2a2a288a8a888a8822a2a288a8a888a88a8a8a22a2a222a222a22a2a222a222a228a8a22a2a222a22a2a288a8a888a8822a2a288a8a888a882a288a8a8a228a8a8a8a22a2a222a208a8a8a22a2a222a22a22a2a288a8a888a888a88a8a888a888a88a2a288a8a888a88a8a8a22a2a222a208a8a8a22a2a222a20a8a22a2a288a2a2a2a288a8a888a8822a2a288a8a888a88a8a8a22a2a2888a888a22a2a222a222a22a2a222a222a228a8a22a2a222a22a2a288a8a888a8822a2a288a8a888a882a288a8a8a228a8a8a8a22a2a222a208a8a8a22a2a222a22a2a288a8a888a888a88a8a888a888a88a2a288a8a888a88a8a8a22a2a222a208a8a8a22a2a222a20a8a22a2a288a2a2a2a288a8a888a8822a2a288a8a888a88a88a8a8a22a2a222a222a22a2a222a222a228a8a22a2a222a22a2a288a8a888a8822a2a288a8a888a882a288a8a8a228a8a8a8a22a2a222a208a8a8a22a2a222a22a2a288a8a944545451151514894454511288a8b444a22a2c4a22522225115168894454511288a8a8a22a2a291288a8a225115168894454589444a4444a22a2d11288a8a288944545451151514894454511288a8b444a22a2c4a225222251151688944545112889515288a8a8a22a2a291288a8a225115168894454589444a4444a22a2d11288a8a22511515144545452251151444a22a2d11288a8b128894888944545a22511514511288a8a8a22a2a291288a8a225115168894454589444a4444a22a2d11288a8a22511288a8a8a22a2a511515144545452251151444a22a2d11288a8b128894888944545a2251151444a22a2a288a8a8a44a22a288944545a22511516251129111288a8b444a22a28a22511515144545452251151444a22a2d11288a8b128894888944545a2251151444a225454a22a2a288a8a8a44a22a288944545a22511516251129111288a8b444a22a288944545451151514894454511288a8b444a22a2c4a2252222511516889445451444a22a2a288a8a8a44a22a288944545a22511516251129111288a8b444a22a2889444a2 0x2294511145144452229111a44522222911488891148889488a444452229111a44528a2228a2888a4452223488a4444522291112229111291148888a44522234522294511145144452229111a44522222911488891148889488a444452229111a445224444528a2228a2888a4452223488a4444522291112229111291148888a4452223488a514445145111488a444691148888a44522224452222522291111488a44468a44528a2228a2888a4452223488a4444522291112229111291148888a4452223488a44a28a2228a2888a514445145111488a444691148888a44522224452222522291111488a44469114a2888a28a2229114888d22291111488a444488a4444a445222229114888d1488a514445145111488a444691148888a44522224452222522291111488a444691148911114a2888a28a2229114888d22291111488a444488a4444a445222229114888d22294511145144452229111a44522222911488891148889488a444452229111a29114a2888a28a2229114888d22291111488a444488a4444a445222229114888d222912808880888088808a28a2020220222022202022022202888a28a22022208a2228a28880888228a2228a2888088822228a2888a2888a2888a28a22022208a2888a28a22022208a2228a28808088088808880808808880a2228a2888088822888a28a22022208a2888a28a2202220888a28a2228a2228a2228a28880888228a2228a28880888228a2888a28a2020220222022202022022202888a28a22022208a2228a28880888228a2228a2888088822228a2888a2888a2888a28a22022208a2888a28a22022208a2228a2888a02220228a28808088088808880808808880a2228a2888088822888a28a22022208a2888a28a2202220888a28a2228a2228a2228a28880888228a2228a2888088822888a28a2020220222022202022022202888a28a22022208a2228a28880888228a2228a2888088822228a2888a2888a2888a28a22022208a2888a28a22022208a28a2228a28808088088808880808808880a2228a2888088822888a28a22022208a2888a28a2202220888a28a2228a2228a2228a28880888228a2228a2888088822888a28a222808880888088808a28a2020220222022202022022202888a28a22022208a2228a28880888228a2228a2888088822228a2888a2888a2888a28a22022208a2888a28a22022208a2228a28808088088808880808808880a2228a2888088822888a28a22022208a2888a28a2202220888a28a2228a2228a2228a28880888228a2228a28880888228a2888a28a2020220222022202022022202888a28a22022208a2228a28880888228a2228a2888088822228a2888a2888a2888a28a22022208a2888a28a22022208a2228a2888a02220228a28808088088808880808808880a2228a2888088822888a28a22022208a2888a28a2202220888a28a2228a2228a2228a28880888228a2228a2888088822888a28a2020220222022202022022202888a28a22022208a2228a28880888228a2228a2888088822228a2888a2888a2888a28a22022208a2888a28a22022208a28a2228a28808088088808880808808880a2228a2888088822888a28a22022208a2888a28a2202220888a28a2228a2228a2228a28880888228a2228a2888088822888a28a22294511145144452229111a44522222911488891148889488a444452229111a44528a2228a2888a4452223488a4444522291112229111291148888a44522234522294511145144452229111a44522222911488891148889488a444452229111a445224444528a2228a2888a4452223488a4444522291112229111291148888a4452223488a514445145111488a444691148888a44522224452222522291111488a44468a44528a2228a2888a4452223488a4444522291112229111291148888a4452223488a44a28a2228a2888a514445145111488a444691148888a44522224452222522291111488a44469114a2888a28a2229114888d22291111488a444488a4444a445222229114888d1488a514445145111488a444691148888a44522224452222522291111488a444691148911114a2888a28a2229114888d22291111488a444488a4444a445222229114888d22294511145144452229111a44522222911488891148889488a444452229111a29114a2888a28a2229114888d22291111488a444488a4444a445222229114888d2229128 0x800080008000800000020200200020002020020002000000000020002000000000008000800000000000080008000000000000000000000000020002000000000000200020000000000808008000800080800800080000000000800080000000000200020000000000002000200000000000000000000000000800080000000000008000800000000000020200200020002020020002000000000020002000000000008000800000000000080008000000000000000000000000020002000000000000200020000000000002000200000008080080008000808008000800000000008000800000000002000200000000000020002000000000000000000000000008000800000000000080008000000000202002000200020200200020000000000200020000000000080008000000000000800080000000000000000000000000200020000000000002000200000000000008080080008000808008000800000000008000800000000002000200000000000020002000000000000000000000000008000800000000000080008000000000000800080008000800000020200200020002020020002000000000020002000000000008000800000000000080008000000000000000000000000020002000000000000200020000000000808008000800080800800080000000000800080000000000200020000000000002000200000000000000000000000000800080000000000008000800000000000020200200020002020020002000000000020002000000000008000800000000000080008000000000000000000000000020002000000000000200020000000000002000200000008080080008000808008000800000000008000800000000002000200000000000020002000000000000000000000000008000800000000000080008000000000202002000200020200200020000000000200020000000000080008000000000000800080000000000000000000000000200020000000000002000200000000000008080080008000808008000800000000008000800000000002000200000000000020002000000000000000000000000008000800000000000080008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 12898 p
private theorem pass0 : (List.range 64).all (fun i => test (1+i)) := by decide
private theorem pass64 : (List.range 64).all (fun i => test (65+i)) := by decide
private theorem pass128 : (List.range 64).all (fun i => test (129+i)) := by decide
private theorem pass192 : (List.range 64).all (fun i => test (193+i)) := by decide
private theorem pass256 : (List.range 64).all (fun i => test (257+i)) := by decide
private theorem pass320 : (List.range 64).all (fun i => test (321+i)) := by decide
private theorem pass384 : (List.range 64).all (fun i => test (385+i)) := by decide
private theorem pass448 : (List.range 64).all (fun i => test (449+i)) := by decide
private theorem pass512 : (List.range 64).all (fun i => test (513+i)) := by decide
private theorem pass576 : (List.range 64).all (fun i => test (577+i)) := by decide
private theorem pass640 : (List.range 64).all (fun i => test (641+i)) := by decide
private theorem pass704 : (List.range 64).all (fun i => test (705+i)) := by decide
private theorem pass768 : (List.range 64).all (fun i => test (769+i)) := by decide
private theorem pass832 : (List.range 64).all (fun i => test (833+i)) := by decide
private theorem pass896 : (List.range 64).all (fun i => test (897+i)) := by decide
private theorem pass960 : (List.range 64).all (fun i => test (961+i)) := by decide
private theorem pass1024 : (List.range 64).all (fun i => test (1025+i)) := by decide
private theorem pass1088 : (List.range 64).all (fun i => test (1089+i)) := by decide
private theorem pass1152 : (List.range 64).all (fun i => test (1153+i)) := by decide
private theorem pass1216 : (List.range 64).all (fun i => test (1217+i)) := by decide
private theorem pass1280 : (List.range 64).all (fun i => test (1281+i)) := by decide
private theorem pass1344 : (List.range 64).all (fun i => test (1345+i)) := by decide
private theorem pass1408 : (List.range 64).all (fun i => test (1409+i)) := by decide
private theorem pass1472 : (List.range 64).all (fun i => test (1473+i)) := by decide
private theorem pass1536 : (List.range 64).all (fun i => test (1537+i)) := by decide
private theorem pass1600 : (List.range 64).all (fun i => test (1601+i)) := by decide
private theorem pass1664 : (List.range 64).all (fun i => test (1665+i)) := by decide
private theorem pass1728 : (List.range 64).all (fun i => test (1729+i)) := by decide
private theorem pass1792 : (List.range 64).all (fun i => test (1793+i)) := by decide
private theorem pass1856 : (List.range 64).all (fun i => test (1857+i)) := by decide
private theorem pass1920 : (List.range 64).all (fun i => test (1921+i)) := by decide
private theorem pass1984 : (List.range 64).all (fun i => test (1985+i)) := by decide
private theorem pass2048 : (List.range 64).all (fun i => test (2049+i)) := by decide
private theorem pass2112 : (List.range 64).all (fun i => test (2113+i)) := by decide
private theorem pass2176 : (List.range 64).all (fun i => test (2177+i)) := by decide
private theorem pass2240 : (List.range 64).all (fun i => test (2241+i)) := by decide
private theorem pass2304 : (List.range 64).all (fun i => test (2305+i)) := by decide
private theorem pass2368 : (List.range 64).all (fun i => test (2369+i)) := by decide
private theorem pass2432 : (List.range 64).all (fun i => test (2433+i)) := by decide
private theorem pass2496 : (List.range 64).all (fun i => test (2497+i)) := by decide
private theorem pass2560 : (List.range 64).all (fun i => test (2561+i)) := by decide
private theorem pass2624 : (List.range 64).all (fun i => test (2625+i)) := by decide
private theorem pass2688 : (List.range 64).all (fun i => test (2689+i)) := by decide
private theorem pass2752 : (List.range 64).all (fun i => test (2753+i)) := by decide
private theorem pass2816 : (List.range 64).all (fun i => test (2817+i)) := by decide
private theorem pass2880 : (List.range 64).all (fun i => test (2881+i)) := by decide
private theorem pass2944 : (List.range 64).all (fun i => test (2945+i)) := by decide
private theorem pass3008 : (List.range 64).all (fun i => test (3009+i)) := by decide
private theorem pass3072 : (List.range 64).all (fun i => test (3073+i)) := by decide
private theorem pass3136 : (List.range 64).all (fun i => test (3137+i)) := by decide
private theorem pass3200 : (List.range 64).all (fun i => test (3201+i)) := by decide
private theorem pass3264 : (List.range 64).all (fun i => test (3265+i)) := by decide
private theorem pass3328 : (List.range 64).all (fun i => test (3329+i)) := by decide
private theorem pass3392 : (List.range 64).all (fun i => test (3393+i)) := by decide
private theorem pass3456 : (List.range 64).all (fun i => test (3457+i)) := by decide
private theorem pass3520 : (List.range 64).all (fun i => test (3521+i)) := by decide
private theorem pass3584 : (List.range 64).all (fun i => test (3585+i)) := by decide
private theorem pass3648 : (List.range 64).all (fun i => test (3649+i)) := by decide
private theorem pass3712 : (List.range 64).all (fun i => test (3713+i)) := by decide
private theorem pass3776 : (List.range 64).all (fun i => test (3777+i)) := by decide
private theorem pass3840 : (List.range 64).all (fun i => test (3841+i)) := by decide
private theorem pass3904 : (List.range 64).all (fun i => test (3905+i)) := by decide
private theorem pass3968 : (List.range 64).all (fun i => test (3969+i)) := by decide
private theorem pass4032 : (List.range 64).all (fun i => test (4033+i)) := by decide
private theorem pass4096 : (List.range 64).all (fun i => test (4097+i)) := by decide
private theorem pass4160 : (List.range 64).all (fun i => test (4161+i)) := by decide
private theorem pass4224 : (List.range 64).all (fun i => test (4225+i)) := by decide
private theorem pass4288 : (List.range 64).all (fun i => test (4289+i)) := by decide
private theorem pass4352 : (List.range 64).all (fun i => test (4353+i)) := by decide
private theorem pass4416 : (List.range 64).all (fun i => test (4417+i)) := by decide
private theorem pass4480 : (List.range 64).all (fun i => test (4481+i)) := by decide
private theorem pass4544 : (List.range 64).all (fun i => test (4545+i)) := by decide
private theorem pass4608 : (List.range 64).all (fun i => test (4609+i)) := by decide
private theorem pass4672 : (List.range 64).all (fun i => test (4673+i)) := by decide
private theorem pass4736 : (List.range 64).all (fun i => test (4737+i)) := by decide
private theorem pass4800 : (List.range 64).all (fun i => test (4801+i)) := by decide
private theorem pass4864 : (List.range 64).all (fun i => test (4865+i)) := by decide
private theorem pass4928 : (List.range 64).all (fun i => test (4929+i)) := by decide
private theorem pass4992 : (List.range 64).all (fun i => test (4993+i)) := by decide
private theorem pass5056 : (List.range 64).all (fun i => test (5057+i)) := by decide
private theorem pass5120 : (List.range 64).all (fun i => test (5121+i)) := by decide
private theorem pass5184 : (List.range 64).all (fun i => test (5185+i)) := by decide
private theorem pass5248 : (List.range 64).all (fun i => test (5249+i)) := by decide
private theorem pass5312 : (List.range 64).all (fun i => test (5313+i)) := by decide
private theorem pass5376 : (List.range 64).all (fun i => test (5377+i)) := by decide
private theorem pass5440 : (List.range 64).all (fun i => test (5441+i)) := by decide
private theorem pass5504 : (List.range 64).all (fun i => test (5505+i)) := by decide
private theorem pass5568 : (List.range 64).all (fun i => test (5569+i)) := by decide
private theorem pass5632 : (List.range 64).all (fun i => test (5633+i)) := by decide
private theorem pass5696 : (List.range 64).all (fun i => test (5697+i)) := by decide
private theorem pass5760 : (List.range 64).all (fun i => test (5761+i)) := by decide
private theorem pass5824 : (List.range 64).all (fun i => test (5825+i)) := by decide
private theorem pass5888 : (List.range 64).all (fun i => test (5889+i)) := by decide
private theorem pass5952 : (List.range 64).all (fun i => test (5953+i)) := by decide
private theorem pass6016 : (List.range 64).all (fun i => test (6017+i)) := by decide
private theorem pass6080 : (List.range 64).all (fun i => test (6081+i)) := by decide
private theorem pass6144 : (List.range 64).all (fun i => test (6145+i)) := by decide
private theorem pass6208 : (List.range 64).all (fun i => test (6209+i)) := by decide
private theorem pass6272 : (List.range 64).all (fun i => test (6273+i)) := by decide
private theorem pass6336 : (List.range 64).all (fun i => test (6337+i)) := by decide
private theorem pass6400 : (List.range 49).all (fun i => test (6401+i)) := by decide
private theorem cert : ∀ (a p : ℕ), 0<p → a+2*p ≤ target.length → (∀ i, a ≤ i → i < a+p → target[i]? = target[i+p]?) → False := by
 apply finite_sound;intro p hp hb
 simp only [target,plane_cat,List.length_append,t233xl,t626xl,t233xl,t233x0,t626x0,t233x0,t233x1,t626x1,t233x1,t233x2,t626x2,t233x2] at *
 change test p
 by_cases h0 : p ≤ 64
 · simpa only [show 1+(p-1)=p by omega] using List.all_eq_true.mp pass0 (p-1) (List.mem_range.mpr (by omega))
 by_cases h64 : p ≤ 128
 · simpa only [show 65+(p-65)=p by omega] using List.all_eq_true.mp pass64 (p-65) (List.mem_range.mpr (by omega))
 by_cases h128 : p ≤ 192
 · simpa only [show 129+(p-129)=p by omega] using List.all_eq_true.mp pass128 (p-129) (List.mem_range.mpr (by omega))
 by_cases h192 : p ≤ 256
 · simpa only [show 193+(p-193)=p by omega] using List.all_eq_true.mp pass192 (p-193) (List.mem_range.mpr (by omega))
 by_cases h256 : p ≤ 320
 · simpa only [show 257+(p-257)=p by omega] using List.all_eq_true.mp pass256 (p-257) (List.mem_range.mpr (by omega))
 by_cases h320 : p ≤ 384
 · simpa only [show 321+(p-321)=p by omega] using List.all_eq_true.mp pass320 (p-321) (List.mem_range.mpr (by omega))
 by_cases h384 : p ≤ 448
 · simpa only [show 385+(p-385)=p by omega] using List.all_eq_true.mp pass384 (p-385) (List.mem_range.mpr (by omega))
 by_cases h448 : p ≤ 512
 · simpa only [show 449+(p-449)=p by omega] using List.all_eq_true.mp pass448 (p-449) (List.mem_range.mpr (by omega))
 by_cases h512 : p ≤ 576
 · simpa only [show 513+(p-513)=p by omega] using List.all_eq_true.mp pass512 (p-513) (List.mem_range.mpr (by omega))
 by_cases h576 : p ≤ 640
 · simpa only [show 577+(p-577)=p by omega] using List.all_eq_true.mp pass576 (p-577) (List.mem_range.mpr (by omega))
 by_cases h640 : p ≤ 704
 · simpa only [show 641+(p-641)=p by omega] using List.all_eq_true.mp pass640 (p-641) (List.mem_range.mpr (by omega))
 by_cases h704 : p ≤ 768
 · simpa only [show 705+(p-705)=p by omega] using List.all_eq_true.mp pass704 (p-705) (List.mem_range.mpr (by omega))
 by_cases h768 : p ≤ 832
 · simpa only [show 769+(p-769)=p by omega] using List.all_eq_true.mp pass768 (p-769) (List.mem_range.mpr (by omega))
 by_cases h832 : p ≤ 896
 · simpa only [show 833+(p-833)=p by omega] using List.all_eq_true.mp pass832 (p-833) (List.mem_range.mpr (by omega))
 by_cases h896 : p ≤ 960
 · simpa only [show 897+(p-897)=p by omega] using List.all_eq_true.mp pass896 (p-897) (List.mem_range.mpr (by omega))
 by_cases h960 : p ≤ 1024
 · simpa only [show 961+(p-961)=p by omega] using List.all_eq_true.mp pass960 (p-961) (List.mem_range.mpr (by omega))
 by_cases h1024 : p ≤ 1088
 · simpa only [show 1025+(p-1025)=p by omega] using List.all_eq_true.mp pass1024 (p-1025) (List.mem_range.mpr (by omega))
 by_cases h1088 : p ≤ 1152
 · simpa only [show 1089+(p-1089)=p by omega] using List.all_eq_true.mp pass1088 (p-1089) (List.mem_range.mpr (by omega))
 by_cases h1152 : p ≤ 1216
 · simpa only [show 1153+(p-1153)=p by omega] using List.all_eq_true.mp pass1152 (p-1153) (List.mem_range.mpr (by omega))
 by_cases h1216 : p ≤ 1280
 · simpa only [show 1217+(p-1217)=p by omega] using List.all_eq_true.mp pass1216 (p-1217) (List.mem_range.mpr (by omega))
 by_cases h1280 : p ≤ 1344
 · simpa only [show 1281+(p-1281)=p by omega] using List.all_eq_true.mp pass1280 (p-1281) (List.mem_range.mpr (by omega))
 by_cases h1344 : p ≤ 1408
 · simpa only [show 1345+(p-1345)=p by omega] using List.all_eq_true.mp pass1344 (p-1345) (List.mem_range.mpr (by omega))
 by_cases h1408 : p ≤ 1472
 · simpa only [show 1409+(p-1409)=p by omega] using List.all_eq_true.mp pass1408 (p-1409) (List.mem_range.mpr (by omega))
 by_cases h1472 : p ≤ 1536
 · simpa only [show 1473+(p-1473)=p by omega] using List.all_eq_true.mp pass1472 (p-1473) (List.mem_range.mpr (by omega))
 by_cases h1536 : p ≤ 1600
 · simpa only [show 1537+(p-1537)=p by omega] using List.all_eq_true.mp pass1536 (p-1537) (List.mem_range.mpr (by omega))
 by_cases h1600 : p ≤ 1664
 · simpa only [show 1601+(p-1601)=p by omega] using List.all_eq_true.mp pass1600 (p-1601) (List.mem_range.mpr (by omega))
 by_cases h1664 : p ≤ 1728
 · simpa only [show 1665+(p-1665)=p by omega] using List.all_eq_true.mp pass1664 (p-1665) (List.mem_range.mpr (by omega))
 by_cases h1728 : p ≤ 1792
 · simpa only [show 1729+(p-1729)=p by omega] using List.all_eq_true.mp pass1728 (p-1729) (List.mem_range.mpr (by omega))
 by_cases h1792 : p ≤ 1856
 · simpa only [show 1793+(p-1793)=p by omega] using List.all_eq_true.mp pass1792 (p-1793) (List.mem_range.mpr (by omega))
 by_cases h1856 : p ≤ 1920
 · simpa only [show 1857+(p-1857)=p by omega] using List.all_eq_true.mp pass1856 (p-1857) (List.mem_range.mpr (by omega))
 by_cases h1920 : p ≤ 1984
 · simpa only [show 1921+(p-1921)=p by omega] using List.all_eq_true.mp pass1920 (p-1921) (List.mem_range.mpr (by omega))
 by_cases h1984 : p ≤ 2048
 · simpa only [show 1985+(p-1985)=p by omega] using List.all_eq_true.mp pass1984 (p-1985) (List.mem_range.mpr (by omega))
 by_cases h2048 : p ≤ 2112
 · simpa only [show 2049+(p-2049)=p by omega] using List.all_eq_true.mp pass2048 (p-2049) (List.mem_range.mpr (by omega))
 by_cases h2112 : p ≤ 2176
 · simpa only [show 2113+(p-2113)=p by omega] using List.all_eq_true.mp pass2112 (p-2113) (List.mem_range.mpr (by omega))
 by_cases h2176 : p ≤ 2240
 · simpa only [show 2177+(p-2177)=p by omega] using List.all_eq_true.mp pass2176 (p-2177) (List.mem_range.mpr (by omega))
 by_cases h2240 : p ≤ 2304
 · simpa only [show 2241+(p-2241)=p by omega] using List.all_eq_true.mp pass2240 (p-2241) (List.mem_range.mpr (by omega))
 by_cases h2304 : p ≤ 2368
 · simpa only [show 2305+(p-2305)=p by omega] using List.all_eq_true.mp pass2304 (p-2305) (List.mem_range.mpr (by omega))
 by_cases h2368 : p ≤ 2432
 · simpa only [show 2369+(p-2369)=p by omega] using List.all_eq_true.mp pass2368 (p-2369) (List.mem_range.mpr (by omega))
 by_cases h2432 : p ≤ 2496
 · simpa only [show 2433+(p-2433)=p by omega] using List.all_eq_true.mp pass2432 (p-2433) (List.mem_range.mpr (by omega))
 by_cases h2496 : p ≤ 2560
 · simpa only [show 2497+(p-2497)=p by omega] using List.all_eq_true.mp pass2496 (p-2497) (List.mem_range.mpr (by omega))
 by_cases h2560 : p ≤ 2624
 · simpa only [show 2561+(p-2561)=p by omega] using List.all_eq_true.mp pass2560 (p-2561) (List.mem_range.mpr (by omega))
 by_cases h2624 : p ≤ 2688
 · simpa only [show 2625+(p-2625)=p by omega] using List.all_eq_true.mp pass2624 (p-2625) (List.mem_range.mpr (by omega))
 by_cases h2688 : p ≤ 2752
 · simpa only [show 2689+(p-2689)=p by omega] using List.all_eq_true.mp pass2688 (p-2689) (List.mem_range.mpr (by omega))
 by_cases h2752 : p ≤ 2816
 · simpa only [show 2753+(p-2753)=p by omega] using List.all_eq_true.mp pass2752 (p-2753) (List.mem_range.mpr (by omega))
 by_cases h2816 : p ≤ 2880
 · simpa only [show 2817+(p-2817)=p by omega] using List.all_eq_true.mp pass2816 (p-2817) (List.mem_range.mpr (by omega))
 by_cases h2880 : p ≤ 2944
 · simpa only [show 2881+(p-2881)=p by omega] using List.all_eq_true.mp pass2880 (p-2881) (List.mem_range.mpr (by omega))
 by_cases h2944 : p ≤ 3008
 · simpa only [show 2945+(p-2945)=p by omega] using List.all_eq_true.mp pass2944 (p-2945) (List.mem_range.mpr (by omega))
 by_cases h3008 : p ≤ 3072
 · simpa only [show 3009+(p-3009)=p by omega] using List.all_eq_true.mp pass3008 (p-3009) (List.mem_range.mpr (by omega))
 by_cases h3072 : p ≤ 3136
 · simpa only [show 3073+(p-3073)=p by omega] using List.all_eq_true.mp pass3072 (p-3073) (List.mem_range.mpr (by omega))
 by_cases h3136 : p ≤ 3200
 · simpa only [show 3137+(p-3137)=p by omega] using List.all_eq_true.mp pass3136 (p-3137) (List.mem_range.mpr (by omega))
 by_cases h3200 : p ≤ 3264
 · simpa only [show 3201+(p-3201)=p by omega] using List.all_eq_true.mp pass3200 (p-3201) (List.mem_range.mpr (by omega))
 by_cases h3264 : p ≤ 3328
 · simpa only [show 3265+(p-3265)=p by omega] using List.all_eq_true.mp pass3264 (p-3265) (List.mem_range.mpr (by omega))
 by_cases h3328 : p ≤ 3392
 · simpa only [show 3329+(p-3329)=p by omega] using List.all_eq_true.mp pass3328 (p-3329) (List.mem_range.mpr (by omega))
 by_cases h3392 : p ≤ 3456
 · simpa only [show 3393+(p-3393)=p by omega] using List.all_eq_true.mp pass3392 (p-3393) (List.mem_range.mpr (by omega))
 by_cases h3456 : p ≤ 3520
 · simpa only [show 3457+(p-3457)=p by omega] using List.all_eq_true.mp pass3456 (p-3457) (List.mem_range.mpr (by omega))
 by_cases h3520 : p ≤ 3584
 · simpa only [show 3521+(p-3521)=p by omega] using List.all_eq_true.mp pass3520 (p-3521) (List.mem_range.mpr (by omega))
 by_cases h3584 : p ≤ 3648
 · simpa only [show 3585+(p-3585)=p by omega] using List.all_eq_true.mp pass3584 (p-3585) (List.mem_range.mpr (by omega))
 by_cases h3648 : p ≤ 3712
 · simpa only [show 3649+(p-3649)=p by omega] using List.all_eq_true.mp pass3648 (p-3649) (List.mem_range.mpr (by omega))
 by_cases h3712 : p ≤ 3776
 · simpa only [show 3713+(p-3713)=p by omega] using List.all_eq_true.mp pass3712 (p-3713) (List.mem_range.mpr (by omega))
 by_cases h3776 : p ≤ 3840
 · simpa only [show 3777+(p-3777)=p by omega] using List.all_eq_true.mp pass3776 (p-3777) (List.mem_range.mpr (by omega))
 by_cases h3840 : p ≤ 3904
 · simpa only [show 3841+(p-3841)=p by omega] using List.all_eq_true.mp pass3840 (p-3841) (List.mem_range.mpr (by omega))
 by_cases h3904 : p ≤ 3968
 · simpa only [show 3905+(p-3905)=p by omega] using List.all_eq_true.mp pass3904 (p-3905) (List.mem_range.mpr (by omega))
 by_cases h3968 : p ≤ 4032
 · simpa only [show 3969+(p-3969)=p by omega] using List.all_eq_true.mp pass3968 (p-3969) (List.mem_range.mpr (by omega))
 by_cases h4032 : p ≤ 4096
 · simpa only [show 4033+(p-4033)=p by omega] using List.all_eq_true.mp pass4032 (p-4033) (List.mem_range.mpr (by omega))
 by_cases h4096 : p ≤ 4160
 · simpa only [show 4097+(p-4097)=p by omega] using List.all_eq_true.mp pass4096 (p-4097) (List.mem_range.mpr (by omega))
 by_cases h4160 : p ≤ 4224
 · simpa only [show 4161+(p-4161)=p by omega] using List.all_eq_true.mp pass4160 (p-4161) (List.mem_range.mpr (by omega))
 by_cases h4224 : p ≤ 4288
 · simpa only [show 4225+(p-4225)=p by omega] using List.all_eq_true.mp pass4224 (p-4225) (List.mem_range.mpr (by omega))
 by_cases h4288 : p ≤ 4352
 · simpa only [show 4289+(p-4289)=p by omega] using List.all_eq_true.mp pass4288 (p-4289) (List.mem_range.mpr (by omega))
 by_cases h4352 : p ≤ 4416
 · simpa only [show 4353+(p-4353)=p by omega] using List.all_eq_true.mp pass4352 (p-4353) (List.mem_range.mpr (by omega))
 by_cases h4416 : p ≤ 4480
 · simpa only [show 4417+(p-4417)=p by omega] using List.all_eq_true.mp pass4416 (p-4417) (List.mem_range.mpr (by omega))
 by_cases h4480 : p ≤ 4544
 · simpa only [show 4481+(p-4481)=p by omega] using List.all_eq_true.mp pass4480 (p-4481) (List.mem_range.mpr (by omega))
 by_cases h4544 : p ≤ 4608
 · simpa only [show 4545+(p-4545)=p by omega] using List.all_eq_true.mp pass4544 (p-4545) (List.mem_range.mpr (by omega))
 by_cases h4608 : p ≤ 4672
 · simpa only [show 4609+(p-4609)=p by omega] using List.all_eq_true.mp pass4608 (p-4609) (List.mem_range.mpr (by omega))
 by_cases h4672 : p ≤ 4736
 · simpa only [show 4673+(p-4673)=p by omega] using List.all_eq_true.mp pass4672 (p-4673) (List.mem_range.mpr (by omega))
 by_cases h4736 : p ≤ 4800
 · simpa only [show 4737+(p-4737)=p by omega] using List.all_eq_true.mp pass4736 (p-4737) (List.mem_range.mpr (by omega))
 by_cases h4800 : p ≤ 4864
 · simpa only [show 4801+(p-4801)=p by omega] using List.all_eq_true.mp pass4800 (p-4801) (List.mem_range.mpr (by omega))
 by_cases h4864 : p ≤ 4928
 · simpa only [show 4865+(p-4865)=p by omega] using List.all_eq_true.mp pass4864 (p-4865) (List.mem_range.mpr (by omega))
 by_cases h4928 : p ≤ 4992
 · simpa only [show 4929+(p-4929)=p by omega] using List.all_eq_true.mp pass4928 (p-4929) (List.mem_range.mpr (by omega))
 by_cases h4992 : p ≤ 5056
 · simpa only [show 4993+(p-4993)=p by omega] using List.all_eq_true.mp pass4992 (p-4993) (List.mem_range.mpr (by omega))
 by_cases h5056 : p ≤ 5120
 · simpa only [show 5057+(p-5057)=p by omega] using List.all_eq_true.mp pass5056 (p-5057) (List.mem_range.mpr (by omega))
 by_cases h5120 : p ≤ 5184
 · simpa only [show 5121+(p-5121)=p by omega] using List.all_eq_true.mp pass5120 (p-5121) (List.mem_range.mpr (by omega))
 by_cases h5184 : p ≤ 5248
 · simpa only [show 5185+(p-5185)=p by omega] using List.all_eq_true.mp pass5184 (p-5185) (List.mem_range.mpr (by omega))
 by_cases h5248 : p ≤ 5312
 · simpa only [show 5249+(p-5249)=p by omega] using List.all_eq_true.mp pass5248 (p-5249) (List.mem_range.mpr (by omega))
 by_cases h5312 : p ≤ 5376
 · simpa only [show 5313+(p-5313)=p by omega] using List.all_eq_true.mp pass5312 (p-5313) (List.mem_range.mpr (by omega))
 by_cases h5376 : p ≤ 5440
 · simpa only [show 5377+(p-5377)=p by omega] using List.all_eq_true.mp pass5376 (p-5377) (List.mem_range.mpr (by omega))
 by_cases h5440 : p ≤ 5504
 · simpa only [show 5441+(p-5441)=p by omega] using List.all_eq_true.mp pass5440 (p-5441) (List.mem_range.mpr (by omega))
 by_cases h5504 : p ≤ 5568
 · simpa only [show 5505+(p-5505)=p by omega] using List.all_eq_true.mp pass5504 (p-5505) (List.mem_range.mpr (by omega))
 by_cases h5568 : p ≤ 5632
 · simpa only [show 5569+(p-5569)=p by omega] using List.all_eq_true.mp pass5568 (p-5569) (List.mem_range.mpr (by omega))
 by_cases h5632 : p ≤ 5696
 · simpa only [show 5633+(p-5633)=p by omega] using List.all_eq_true.mp pass5632 (p-5633) (List.mem_range.mpr (by omega))
 by_cases h5696 : p ≤ 5760
 · simpa only [show 5697+(p-5697)=p by omega] using List.all_eq_true.mp pass5696 (p-5697) (List.mem_range.mpr (by omega))
 by_cases h5760 : p ≤ 5824
 · simpa only [show 5761+(p-5761)=p by omega] using List.all_eq_true.mp pass5760 (p-5761) (List.mem_range.mpr (by omega))
 by_cases h5824 : p ≤ 5888
 · simpa only [show 5825+(p-5825)=p by omega] using List.all_eq_true.mp pass5824 (p-5825) (List.mem_range.mpr (by omega))
 by_cases h5888 : p ≤ 5952
 · simpa only [show 5889+(p-5889)=p by omega] using List.all_eq_true.mp pass5888 (p-5889) (List.mem_range.mpr (by omega))
 by_cases h5952 : p ≤ 6016
 · simpa only [show 5953+(p-5953)=p by omega] using List.all_eq_true.mp pass5952 (p-5953) (List.mem_range.mpr (by omega))
 by_cases h6016 : p ≤ 6080
 · simpa only [show 6017+(p-6017)=p by omega] using List.all_eq_true.mp pass6016 (p-6017) (List.mem_range.mpr (by omega))
 by_cases h6080 : p ≤ 6144
 · simpa only [show 6081+(p-6081)=p by omega] using List.all_eq_true.mp pass6080 (p-6081) (List.mem_range.mpr (by omega))
 by_cases h6144 : p ≤ 6208
 · simpa only [show 6145+(p-6145)=p by omega] using List.all_eq_true.mp pass6144 (p-6145) (List.mem_range.mpr (by omega))
 by_cases h6208 : p ≤ 6272
 · simpa only [show 6209+(p-6209)=p by omega] using List.all_eq_true.mp pass6208 (p-6209) (List.mem_range.mpr (by omega))
 by_cases h6272 : p ≤ 6336
 · simpa only [show 6273+(p-6273)=p by omega] using List.all_eq_true.mp pass6272 (p-6273) (List.mem_range.mpr (by omega))
 by_cases h6336 : p ≤ 6400
 · simpa only [show 6337+(p-6337)=p by omega] using List.all_eq_true.mp pass6336 (p-6337) (List.mem_range.mpr (by omega))
 by_cases h6400 : p ≤ 6449
 · simpa only [show 6401+(p-6401)=p by omega] using List.all_eq_true.mp pass6400 (p-6401) (List.mem_range.mpr (by omega))
 omega
#print axioms cert

