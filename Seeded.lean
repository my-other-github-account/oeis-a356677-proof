import SeedBound
import SeedShortCore
import PieceOne
import SmallLocal0
import RulerChain
namespace OMA.S_oeis_a356677
open private NoSq B Z big ruler ruler_double from UnitedLeft
open private chain from ChainLoc
open private seedBound from SeedBound
open private smallLocal0 from SmallLocal0
open private smallLocal1 from PieceOne
open private rulerChain from RulerChain
open private cert target t226x t226xl t460x t571x t460xl t571xl from SeedShortCore
set_option maxRecDepth 64000
set_option maxHeartbeats 900000
private def Y := t226x
private theorem initial (k : ℕ) : ∃ r, ruler k = 0::r := by
 induction k with
 | zero => exact ⟨[],rfl⟩
 | succ k ih => obtain ⟨r,h⟩:=ih;rw [ruler_double,h];exact ⟨_,rfl⟩
private theorem seedPre (k : ℕ) : target <+: Y++chain (ruler k) := by
 obtain ⟨r,h⟩:=initial k
 have hz : t460x=Z := rfl
 have hp : t571x = (big B 0).take 1967 := rfl
 rw [target,hz,hp,h,chain];unfold Y
 refine ⟨(big B 0).drop 1967 ++ chain r,?_⟩
 simp only [List.append_assoc];rw [←List.append_assoc ((big B 0).take 1967),List.take_append_drop]
private theorem seeded (k : ℕ) : NoSq (Y++chain (ruler k)) := by
 have chainOK:=rulerChain k smallLocal0 smallLocal1
 intro a p hp hb he
 by_cases hy : a<Y.length
 · have hylen : Y.length=5177 := t226xl
   have hy3 : Y[Y.length-1]?=some 3 := by rw [hylen];rfl
   have endpt:=seedBound Y hy3 _ a p hy he
   have len : target.length=10370 := by simp only [target,List.length_append,t226xl,t460xl,t571xl]
   obtain ⟨r,hr⟩:=seedPre k
   apply cert a p hp (by omega);intro i hi hj
   have eq:=he i hi hj;rw [←hr,List.getElem?_append_left (by omega),List.getElem?_append_left (by omega)] at eq;exact eq
 · apply chainOK (a-Y.length) p hp (by simp only [List.length_append] at hb;omega)
   intro i hi hj;have eq:=he (Y.length+i) (by omega) (by omega)
   rw [List.getElem?_append_right (by omega),List.getElem?_append_right (by omega),show Y.length+i-Y.length=i by omega,show Y.length+i+p-Y.length=i+p by omega] at eq;exact eq
#print axioms seeded
end OMA.S_oeis_a356677
