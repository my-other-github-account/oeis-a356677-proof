import ForcedSeedJoin
import ForceSequence
import ForceTail
import ForceBase
import ForceNine
import CofinalCoverage
namespace OMA.S_oeis_a356677
open private Z Q B big actualD gHead gBlocked force_pad force_cat Forced scan scan_cat scan_pairs ruler ruler_double lift_len38 from UnitedLeft
open private Y seeded from Seeded
open private seedStart from ForcedSeedJoin
open private chain from ChainLoc
open private extra forceRulerChain from ForceSequence
open private ForceNine from ForceNine
open private ForceBase from ForceBase
open private ForceTail from ForceTail
open private cofinal_coverage from CofinalCoverage
set_option maxRecDepth 64000
set_option maxHeartbeats 900000
private theorem zcut : (gHead++[2])++Z.drop 9 = Z := by
 change Z.take 9 ++ Z.drop 9 = Z;exact List.take_append_drop ..
private theorem zeroAppend (n : ℕ) : Forced (Z++big B n) Z := by
 have h : Forced (Z++big B n) (gHead++[2]) := by
  cases n with
  | zero => exact ForceNine
  | succ m => have e : B=actualD++[2,0,1,0,3] := rfl
              rw [e];exact gBlocked actualD m (Q++[1])
 conv_rhs => rw [←zcut]
 exact force_cat.mpr ⟨h,force_pad ForceTail _⟩
private theorem chainExtra (ns : List ℕ) : chain ns=Z++extra ns := by
 induction ns with
 | nil => simp [chain,extra]
 | cons n ns ih => simp [chain,extra,ih,List.append_assoc]
private theorem scanZ (q : ℕ) : scan q Z := by change (!(decide (2<q) && false)) && scan 0 (Z.drop 1) = true;simp;decide
private theorem chainScan (q) (ns : List ℕ) : scan q (chain ns) := by
 induction ns generalizing q with
 | nil => exact scanZ q
 | cons n ns ih => exact scan_cat (scanZ q) (fun p => scan_cat (scan_pairs p _) ih)
private theorem rulerLen (k : ℕ) : k+1 ≤ (ruler k).length := by
 induction k with
 | zero => decide
 | succ k ih => rw [ruler_double,List.length_append,lift_len38];omega
private theorem extraLen (ns : List ℕ) : ns.length ≤ (extra ns).length := by
 induction ns with
 | nil => decide
 | cons n ns ih => change ns.length+1 ≤ ((big B n ++ Z) ++ extra ns).length
                   simp only [List.length_append];have hz : Z.length=3226 := by decide
                   omega
private theorem completeRoot : ∀ k : ℕ, 2 < k → ∀ i, s [k,1] (i+1) = s [1] i := by
 apply cofinal_coverage 0;intro t
 let a:=Y.drop 1
 let b:=Z.drop 9
 let g:=gHead++[2]
 let e:=extra (ruler t)
 have ya : [1]++a = Y := by change Y.take 1 ++ Y.drop 1 = Y;exact List.take_append_drop ..
 have zg : g++b=Z := zcut
 have shape : [1] ++ (((a++g)++b)++e) = Y++chain (ruler t) := by
   rw [chainExtra];simp only [List.append_assoc] at ya zg ⊢;rw [←zg,←ya];simp only [List.append_assoc];rfl
 refine ⟨((a++g)++b)++e,?_,?_,?_,?_⟩
 · have h:=extraLen (ruler t);have hh:=rulerLen t;simp only [List.length_append,Nat.zero_add];change _ ≤ _+ (extra (ruler t)).length;omega
 · change Forced [1] _;apply force_cat.mpr;constructor
   · apply force_cat.mpr;exact ⟨seedStart,by
       change Forced ([1] ++ (a ++ g)) b
       rw [←List.append_assoc];exact force_pad ForceTail ([1]++a)⟩
   · have f:=force_pad (forceRulerChain t ForceBase zeroAppend) Y
     have eq : [1]++((a++g)++b)=Y++Z := by rw [←ya,←zg];simp only [List.append_assoc]
     rw [eq];exact f
 · change _;rw [show word [1] 0=[1] by rfl,shape];exact seeded t
 · rw [show word [1] 0=[1] by rfl,shape];exact scan_cat (by decide : scan 0 Y) (fun p => chainScan p _)
#print axioms completeRoot
end OMA.S_oeis_a356677
