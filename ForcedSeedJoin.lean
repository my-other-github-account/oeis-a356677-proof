import Seeded
namespace OMA.S_oeis_a356677
open private Forced force_cat certBlock block_sound gHead from UnitedLeft
open private Y from Seeded
set_option maxHeartbeats 4000000
set_option maxRecDepth 64000
private def past0 : List ℕ := [1]
private def hist0 : List ℕ := [1]
private theorem hrev0 : hist0.reverse = past0 := rfl
private def row0 : List (List ℕ) := [[], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3, 13], [], [1], [], [1, 2], [], [1], []]
private def v0 : List ℕ := [0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0]
private def past1 := past0 ++ v0
private def hist1 := v0.reverse ++ hist0
private theorem hrev1 : hist1.reverse = past1 := by simp only [hist1,List.reverse_append,List.reverse_reverse,hrev0,past1]
private theorem cert0 : certBlock hist0 row0 := by decide
private theorem f0 : Forced past0 v0 := by have e := block_sound cert0;rw [hrev0,show row0.map List.length=v0 by decide] at e;exact e
private def row1 : List (List ℕ) := [[1, 2, 4], [], [1], [], [1, 2], [], [1, 8, 2], [], [1], [], [1, 2, 6], [], [1, 4], [], [1], [], [1, 2], [], [1, 4, 2], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], []]
private def v1 : List ℕ := [3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0]
private def past2 := past1 ++ v1
private def hist2 := v1.reverse ++ hist1
private theorem hrev2 : hist2.reverse = past2 := by simp only [hist2,List.reverse_append,List.reverse_reverse,hrev1,past2]
private theorem cert1 : certBlock hist1 row1 := by decide
private theorem f1 : Forced past1 v1 := by have e := block_sound cert1;rw [hrev1,show row1.map List.length=v1 by decide] at e;exact e
private def row2 : List (List ℕ) := [[1, 8, 2], [], [1], [], [1, 2, 6], [], [1, 4], [], [1], [26, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1, 13], [2, 6, 1]]
private def v2 : List ℕ := [3, 0, 1, 0, 3, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 2, 3]
private def past3 := past2 ++ v2
private def hist3 := v2.reverse ++ hist2
private theorem hrev3 : hist3.reverse = past3 := by simp only [hist3,List.reverse_append,List.reverse_reverse,hrev2,past3]
private theorem cert2 : certBlock hist2 row2 := by decide
private theorem f2 : Forced past2 v2 := by have e := block_sound cert2;rw [hrev2,show row2.map List.length=v2 by decide] at e;exact e
private def row3 : List (List ℕ) := [[], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], []]
private def v3 : List ℕ := [0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0]
private def past4 := past3 ++ v3
private def hist4 := v3.reverse ++ hist3
private theorem hrev4 : hist4.reverse = past4 := by simp only [hist4,List.reverse_append,List.reverse_reverse,hrev3,past4]
private theorem cert3 : certBlock hist3 row3 := by decide
private theorem f3 : Forced past3 v3 := by have e := block_sound cert3;rw [hrev3,show row3.map List.length=v3 by decide] at e;exact e
private def row4 : List (List ℕ) := [[1], [2, 1, 13], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3]]
private def v4 : List ℕ := [1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2]
private def past5 := past4 ++ v4
private def hist5 := v4.reverse ++ hist4
private theorem hrev5 : hist5.reverse = past5 := by simp only [hist5,List.reverse_append,List.reverse_reverse,hrev4,past5]
private theorem cert4 : certBlock hist4 row4 := by decide
private theorem f4 : Forced past4 v4 := by have e := block_sound cert4;rw [hrev4,show row4.map List.length=v4 by decide] at e;exact e
private def row5 : List (List ℕ) := [[2], [], [1, 34], [], [1], [], [1, 2], [4], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1, 13], []]
private def v5 : List ℕ := [1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 3, 0]
private def past6 := past5 ++ v5
private def hist6 := v5.reverse ++ hist5
private theorem hrev6 : hist6.reverse = past6 := by simp only [hist6,List.reverse_append,List.reverse_reverse,hrev5,past6]
private theorem cert5 : certBlock hist5 row5 := by decide
private theorem f5 : Forced past5 v5 := by have e := block_sound cert5;rw [hrev5,show row5.map List.length=v5 by decide] at e;exact e
private def row6 : List (List ℕ) := [[1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1]]
private def v6 : List ℕ := [1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1]
private def past7 := past6 ++ v6
private def hist7 := v6.reverse ++ hist6
private theorem hrev7 : hist7.reverse = past7 := by simp only [hist7,List.reverse_append,List.reverse_reverse,hrev6,past7]
private theorem cert6 : certBlock hist6 row6 := by decide
private theorem f6 : Forced past6 v6 := by have e := block_sound cert6;rw [hrev6,show row6.map List.length=v6 by decide] at e;exact e
private def row7 : List (List ℕ) := [[2, 1, 13], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2, 34, 1]]
private def v7 : List ℕ := [3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 3]
private def past8 := past7 ++ v7
private def hist8 := v7.reverse ++ hist7
private theorem hrev8 : hist8.reverse = past8 := by simp only [hist8,List.reverse_append,List.reverse_reverse,hrev7,past8]
private theorem cert7 : certBlock hist7 row7 := by decide
private theorem f7 : Forced past7 v7 := by have e := block_sound cert7;rw [hrev7,show row7.map List.length=v7 by decide] at e;exact e
private def row8 : List (List ℕ) := [[], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3, 31], [], [1]]
private def v8 : List ℕ := [0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 3, 0, 1]
private def past9 := past8 ++ v8
private def hist9 := v8.reverse ++ hist8
private theorem hrev9 : hist9.reverse = past9 := by simp only [hist9,List.reverse_append,List.reverse_reverse,hrev8,past9]
private theorem cert8 : certBlock hist8 row8 := by decide
private theorem f8 : Forced past8 v8 := by have e := block_sound cert8;rw [hrev8,show row8.map List.length=v8 by decide] at e;exact e
private def row9 : List (List ℕ) := [[], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1, 8, 2], [], [1], [], [1, 2, 6], [], [1, 4], [], [1], [], [1, 2], [], [1, 4, 2], [], [1], [], [1, 2], [], [1], [], [1, 2, 4]]
private def v9 : List ℕ := [0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3]
private def past10 := past9 ++ v9
private def hist10 := v9.reverse ++ hist9
private theorem hrev10 : hist10.reverse = past10 := by simp only [hist10,List.reverse_append,List.reverse_reverse,hrev9,past10]
private theorem cert9 : certBlock hist9 row9 := by decide
private theorem f9 : Forced past9 v9 := by have e := block_sound cert9;rw [hrev9,show row9.map List.length=v9 by decide] at e;exact e
private def row10 : List (List ℕ) := [[], [1], [], [1, 2], [], [1, 8, 2], [], [1], [], [1, 2, 6], [], [1, 4], [], [1], [26, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], []]
private def v10 : List ℕ := [0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0]
private def past11 := past10 ++ v10
private def hist11 := v10.reverse ++ hist10
private theorem hrev11 : hist11.reverse = past11 := by simp only [hist11,List.reverse_append,List.reverse_reverse,hrev10,past11]
private theorem cert10 : certBlock hist10 row10 := by decide
private theorem f10 : Forced past10 v10 := by have e := block_sound cert10;rw [hrev10,show row10.map List.length=v10 by decide] at e;exact e
private def row11 : List (List ℕ) := [[1], [2, 1], [], [1, 13], [2, 6, 1], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1]]
private def v11 : List ℕ := [1, 2, 0, 2, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1]
private def past12 := past11 ++ v11
private def hist12 := v11.reverse ++ hist11
private theorem hrev12 : hist12.reverse = past12 := by simp only [hist12,List.reverse_append,List.reverse_reverse,hrev11,past12]
private theorem cert11 : certBlock hist11 row11 := by decide
private theorem f11 : Forced past11 v11 := by have e := block_sound cert11;rw [hrev11,show row11.map List.length=v11 by decide] at e;exact e
private def row12 : List (List ℕ) := [[4, 1], [], [1, 3], [2], [], [1], [2, 1, 13], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2]]
private def v12 : List ℕ := [2, 0, 2, 1, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2]
private def past13 := past12 ++ v12
private def hist13 := v12.reverse ++ hist12
private theorem hrev13 : hist13.reverse = past13 := by simp only [hist13,List.reverse_append,List.reverse_reverse,hrev12,past13]
private theorem cert12 : certBlock hist12 row12 := by decide
private theorem f12 : Forced past12 v12 := by have e := block_sound cert12;rw [hrev12,show row12.map List.length=v12 by decide] at e;exact e
private def row13 : List (List ℕ) := [[], [1], [4, 1], [], [1, 3], [2], [], [1, 34], [], [1], [], [1, 2], [4], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], []]
private def v13 : List ℕ := [0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0]
private def past14 := past13 ++ v13
private def hist14 := v13.reverse ++ hist13
private theorem hrev14 : hist14.reverse = past14 := by simp only [hist14,List.reverse_append,List.reverse_reverse,hrev13,past14]
private theorem cert13 : certBlock hist13 row13 := by decide
private theorem f13 : Forced past13 v13 := by have e := block_sound cert13;rw [hrev13,show row13.map List.length=v13 by decide] at e;exact e
private def row14 : List (List ℕ) := [[1, 2], [], [1], [4, 1, 13], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1]]
private def v14 : List ℕ := [2, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2]
private def past15 := past14 ++ v14
private def hist15 := v14.reverse ++ hist14
private theorem hrev15 : hist15.reverse = past15 := by simp only [hist15,List.reverse_append,List.reverse_reverse,hrev14,past15]
private theorem cert14 : certBlock hist14 row14 := by decide
private theorem f14 : Forced past14 v14 := by have e := block_sound cert14;rw [hrev14,show row14.map List.length=v14 by decide] at e;exact e
private def row15 : List (List ℕ) := [[], [1, 3], [2], [], [1], [2, 1, 13], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], []]
private def v15 : List ℕ := [0, 2, 1, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0]
private def past16 := past15 ++ v15
private def hist16 := v15.reverse ++ hist15
private theorem hrev16 : hist16.reverse = past16 := by simp only [hist16,List.reverse_append,List.reverse_reverse,hrev15,past16]
private theorem cert15 : certBlock hist15 row15 := by decide
private theorem f15 : Forced past15 v15 := by have e := block_sound cert15;rw [hrev15,show row15.map List.length=v15 by decide] at e;exact e
private def row16 : List (List ℕ) := [[1], [4, 1], [], [1, 3], [2, 34, 1], [], [1], [], [1, 2], [], [1], [], [1, 2, 4, 261], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [], [1, 2, 4, 8], [], [1], []]
private def v16 : List ℕ := [1, 2, 0, 2, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0]
private def past17 := past16 ++ v16
private def hist17 := v16.reverse ++ hist16
private theorem hrev17 : hist17.reverse = past17 := by simp only [hist17,List.reverse_append,List.reverse_reverse,hrev16,past17]
private theorem cert16 : certBlock hist16 row16 := by decide
private theorem f16 : Forced past16 v16 := by have e := block_sound cert16;rw [hrev16,show row16.map List.length=v16 by decide] at e;exact e
private def row17 : List (List ℕ) := [[1, 2], [], [1], [16, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1, 13], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], []]
private def v17 : List ℕ := [2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0]
private def past18 := past17 ++ v17
private def hist18 := v17.reverse ++ hist17
private theorem hrev18 : hist18.reverse = past18 := by simp only [hist18,List.reverse_append,List.reverse_reverse,hrev17,past18]
private theorem cert17 : certBlock hist17 row17 := by decide
private theorem f17 : Forced past17 v17 := by have e := block_sound cert17;rw [hrev17,show row17.map List.length=v17 by decide] at e;exact e
private def row18 : List (List ℕ) := [[1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1, 13], [], [1], [], [1, 2], [], [1], []]
private def v18 : List ℕ := [1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0]
private def past19 := past18 ++ v18
private def hist19 := v18.reverse ++ hist18
private theorem hrev19 : hist19.reverse = past19 := by simp only [hist19,List.reverse_append,List.reverse_reverse,hrev18,past19]
private theorem cert18 : certBlock hist18 row18 := by decide
private theorem f18 : Forced past18 v18 := by have e := block_sound cert18;rw [hrev18,show row18.map List.length=v18 by decide] at e;exact e
private def row19 : List (List ℕ) := [[1, 2, 4, 34], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [], [1, 2, 4, 8], [], [1], [], [1, 2], [], [1], [16, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1]]
private def v19 : List ℕ := [4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1]
private def past20 := past19 ++ v19
private def hist20 := v19.reverse ++ hist19
private theorem hrev20 : hist20.reverse = past20 := by simp only [hist20,List.reverse_append,List.reverse_reverse,hrev19,past20]
private theorem cert19 : certBlock hist19 row19 := by decide
private theorem f19 : Forced past19 v19 := by have e := block_sound cert19;rw [hrev19,show row19.map List.length=v19 by decide] at e;exact e
private def row20 : List (List ℕ) := [[], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1, 13], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1]]
private def v20 : List ℕ := [0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2]
private def past21 := past20 ++ v20
private def hist21 := v20.reverse ++ hist20
private theorem hrev21 : hist21.reverse = past21 := by simp only [hist21,List.reverse_append,List.reverse_reverse,hrev20,past21]
private theorem cert20 : certBlock hist20 row20 := by decide
private theorem f20 : Forced past20 v20 := by have e := block_sound cert20;rw [hrev20,show row20.map List.length=v20 by decide] at e;exact e
private def row21 : List (List ℕ) := [[], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1, 84], [], [1], [], [1, 2], [4], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1]]
private def v21 : List ℕ := [0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1]
private def past22 := past21 ++ v21
private def hist22 := v21.reverse ++ hist21
private theorem hrev22 : hist22.reverse = past22 := by simp only [hist22,List.reverse_append,List.reverse_reverse,hrev21,past22]
private theorem cert21 : certBlock hist21 row21 := by decide
private theorem f21 : Forced past21 v21 := by have e := block_sound cert21;rw [hrev21,show row21.map List.length=v21 by decide] at e;exact e
private def row22 : List (List ℕ) := [[2, 1], [], [1], [], [1, 2], [], [1], [4, 1, 13], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], []]
private def v22 : List ℕ := [2, 0, 1, 0, 2, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0]
private def past23 := past22 ++ v22
private def hist23 := v22.reverse ++ hist22
private theorem hrev23 : hist23.reverse = past23 := by simp only [hist23,List.reverse_append,List.reverse_reverse,hrev22,past23]
private theorem cert22 : certBlock hist22 row22 := by decide
private theorem f22 : Forced past22 v22 := by have e := block_sound cert22;rw [hrev22,show row22.map List.length=v22 by decide] at e;exact e
private def row23 : List (List ℕ) := [[1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1, 13], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], []]
private def v23 : List ℕ := [2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0]
private def past24 := past23 ++ v23
private def hist24 := v23.reverse ++ hist23
private theorem hrev24 : hist24.reverse = past24 := by simp only [hist24,List.reverse_append,List.reverse_reverse,hrev23,past24]
private theorem cert23 : certBlock hist23 row23 := by decide
private theorem f23 : Forced past23 v23 := by have e := block_sound cert23;rw [hrev23,show row23.map List.length=v23 by decide] at e;exact e
private def row24 : List (List ℕ) := [[1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2, 34, 1], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1]]
private def v24 : List ℕ := [1, 0, 2, 0, 1, 2, 0, 2, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1]
private def past25 := past24 ++ v24
private def hist25 := v24.reverse ++ hist24
private theorem hrev25 : hist25.reverse = past25 := by simp only [hist25,List.reverse_append,List.reverse_reverse,hrev24,past25]
private theorem cert24 : certBlock hist24 row24 := by decide
private theorem f24 : Forced past24 v24 := by have e := block_sound cert24;rw [hrev24,show row24.map List.length=v24 by decide] at e;exact e
private def row25 : List (List ℕ) := [[], [1, 2], [], [1], [4, 1], [], [1, 3, 31], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1, 8, 2], [], [1], [], [1, 2, 6], [], [1, 4], [], [1], [], [1, 2], []]
private def v25 : List ℕ := [0, 2, 0, 1, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0]
private def past26 := past25 ++ v25
private def hist26 := v25.reverse ++ hist25
private theorem hrev26 : hist26.reverse = past26 := by simp only [hist26,List.reverse_append,List.reverse_reverse,hrev25,past26]
private theorem cert25 : certBlock hist25 row25 := by decide
private theorem f25 : Forced past25 v25 := by have e := block_sound cert25;rw [hrev25,show row25.map List.length=v25 by decide] at e;exact e
private def row26 : List (List ℕ) := [[1, 4, 2], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1, 8, 2], [], [1], [], [1, 2, 6], [], [1, 4], [], [1], [26, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1]]
private def v26 : List ℕ := [3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1]
private def past27 := past26 ++ v26
private def hist27 := v26.reverse ++ hist26
private theorem hrev27 : hist27.reverse = past27 := by simp only [hist27,List.reverse_append,List.reverse_reverse,hrev26,past27]
private theorem cert26 : certBlock hist26 row26 := by decide
private theorem f26 : Forced past26 v26 := by have e := block_sound cert26;rw [hrev26,show row26.map List.length=v26 by decide] at e;exact e
private def row27 : List (List ℕ) := [[], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1, 13], [2, 6, 1], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2]]
private def v27 : List ℕ := [0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 2, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1]
private def past28 := past27 ++ v27
private def hist28 := v27.reverse ++ hist27
private theorem hrev28 : hist28.reverse = past28 := by simp only [hist28,List.reverse_append,List.reverse_reverse,hrev27,past28]
private theorem cert27 : certBlock hist27 row27 := by decide
private theorem f27 : Forced past27 v27 := by have e := block_sound cert27;rw [hrev27,show row27.map List.length=v27 by decide] at e;exact e
private def row28 : List (List ℕ) := [[], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1, 13], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], []]
private def v28 : List ℕ := [0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0]
private def past29 := past28 ++ v28
private def hist29 := v28.reverse ++ hist28
private theorem hrev29 : hist29.reverse = past29 := by simp only [hist29,List.reverse_append,List.reverse_reverse,hrev28,past29]
private theorem cert28 : certBlock hist28 row28 := by decide
private theorem f28 : Forced past28 v28 := by have e := block_sound cert28;rw [hrev28,show row28.map List.length=v28 by decide] at e;exact e
private def row29 : List (List ℕ) := [[1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1, 34], [], [1], [], [1, 2], [4], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1]]
private def v29 : List ℕ := [2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2]
private def past30 := past29 ++ v29
private def hist30 := v29.reverse ++ hist29
private theorem hrev30 : hist30.reverse = past30 := by simp only [hist30,List.reverse_append,List.reverse_reverse,hrev29,past30]
private theorem cert29 : certBlock hist29 row29 := by decide
private theorem f29 : Forced past29 v29 := by have e := block_sound cert29;rw [hrev29,show row29.map List.length=v29 by decide] at e;exact e
private def row30 : List (List ℕ) := [[], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1, 13], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], []]
private def v30 : List ℕ := [0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0]
private def past31 := past30 ++ v30
private def hist31 := v30.reverse ++ hist30
private theorem hrev31 : hist31.reverse = past31 := by simp only [hist31,List.reverse_append,List.reverse_reverse,hrev30,past31]
private theorem cert30 : certBlock hist30 row30 := by decide
private theorem f30 : Forced past30 v30 := by have e := block_sound cert30;rw [hrev30,show row30.map List.length=v30 by decide] at e;exact e
private def row31 : List (List ℕ) := [[1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1, 13], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3]]
private def v31 : List ℕ := [1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2]
private def past32 := past31 ++ v31
private def hist32 := v31.reverse ++ hist31
private theorem hrev32 : hist32.reverse = past32 := by simp only [hist32,List.reverse_append,List.reverse_reverse,hrev31,past32]
private theorem cert31 : certBlock hist31 row31 := by decide
private theorem f31 : Forced past31 v31 := by have e := block_sound cert31;rw [hrev31,show row31.map List.length=v31 by decide] at e;exact e
private def row32 : List (List ℕ) := [[2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2, 34, 1], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2]]
private def v32 : List ℕ := [1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1]
private def past33 := past32 ++ v32
private def hist33 := v32.reverse ++ hist32
private theorem hrev33 : hist33.reverse = past33 := by simp only [hist33,List.reverse_append,List.reverse_reverse,hrev32,past33]
private theorem cert32 : certBlock hist32 row32 := by decide
private theorem f32 : Forced past32 v32 := by have e := block_sound cert32;rw [hrev32,show row32.map List.length=v32 by decide] at e;exact e
private def row33 : List (List ℕ) := [[], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3, 31], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1, 8, 2], [], [1], [], [1, 2, 6], [], [1, 4]]
private def v33 : List ℕ := [0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2]
private def past34 := past33 ++ v33
private def hist34 := v33.reverse ++ hist33
private theorem hrev34 : hist34.reverse = past34 := by simp only [hist34,List.reverse_append,List.reverse_reverse,hrev33,past34]
private theorem cert33 : certBlock hist33 row33 := by decide
private theorem f33 : Forced past33 v33 := by have e := block_sound cert33;rw [hrev33,show row33.map List.length=v33 by decide] at e;exact e
private def row34 : List (List ℕ) := [[], [1], [], [1, 2], [], [1, 4, 2], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1, 8, 2], [], [1], [], [1, 2, 6], [], [1, 4], [], [1], [26, 1], [], [1, 3], [2]]
private def v34 : List ℕ := [0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 2, 0, 2, 1]
private def past35 := past34 ++ v34
private def hist35 := v34.reverse ++ hist34
private theorem hrev35 : hist35.reverse = past35 := by simp only [hist35,List.reverse_append,List.reverse_reverse,hrev34,past35]
private theorem cert34 : certBlock hist34 row34 := by decide
private theorem f34 : Forced past34 v34 := by have e := block_sound cert34;rw [hrev34,show row34.map List.length=v34 by decide] at e;exact e
private def row35 : List (List ℕ) := [[], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1, 13], [2, 6, 1], [], [1], [], [1, 2], [], [1], [], [1, 2, 4, 261], [], [1], [], [1, 2], []]
private def v35 : List ℕ := [0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 2, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 2, 0]
private def past36 := past35 ++ v35
private def hist36 := v35.reverse ++ hist35
private theorem hrev36 : hist36.reverse = past36 := by simp only [hist36,List.reverse_append,List.reverse_reverse,hrev35,past36]
private theorem cert35 : certBlock hist35 row35 := by decide
private theorem f35 : Forced past35 v35 := by have e := block_sound cert35;rw [hrev35,show row35.map List.length=v35 by decide] at e;exact e
private def row36 : List (List ℕ) := [[1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [], [1, 2, 4, 8], [], [1], [], [1, 2], [], [1], [16, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], []]
private def v36 : List ℕ := [1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0]
private def past37 := past36 ++ v36
private def hist37 := v36.reverse ++ hist36
private theorem hrev37 : hist37.reverse = past37 := by simp only [hist37,List.reverse_append,List.reverse_reverse,hrev36,past37]
private theorem cert36 : certBlock hist36 row36 := by decide
private theorem f36 : Forced past36 v36 := by have e := block_sound cert36;rw [hrev36,show row36.map List.length=v36 by decide] at e;exact e
private def row37 : List (List ℕ) := [[1, 3], [2], [], [1], [2, 1, 13], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1]]
private def v37 : List ℕ := [2, 1, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1]
private def past38 := past37 ++ v37
private def hist38 := v37.reverse ++ hist37
private theorem hrev38 : hist38.reverse = past38 := by simp only [hist38,List.reverse_append,List.reverse_reverse,hrev37,past38]
private theorem cert37 : certBlock hist37 row37 := by decide
private theorem f37 : Forced past37 v37 := by have e := block_sound cert37;rw [hrev37,show row37.map List.length=v37 by decide] at e;exact e
private def row38 : List (List ℕ) := [[4, 1], [], [1, 3], [2], [], [1], [2, 1, 13], [], [1], [], [1, 2], [], [1], [], [1, 2, 4, 34], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [], [1, 2, 4, 8], []]
private def v38 : List ℕ := [2, 0, 2, 1, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0]
private def past39 := past38 ++ v38
private def hist39 := v38.reverse ++ hist38
private theorem hrev39 : hist39.reverse = past39 := by simp only [hist39,List.reverse_append,List.reverse_reverse,hrev38,past39]
private theorem cert38 : certBlock hist38 row38 := by decide
private theorem f38 : Forced past38 v38 := by have e := block_sound cert38;rw [hrev38,show row38.map List.length=v38 by decide] at e;exact e
private def row39 : List (List ℕ) := [[1], [], [1, 2], [], [1], [16, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1, 13], [], [1], [], [1, 2], [], [1], []]
private def v39 : List ℕ := [1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0]
private def past40 := past39 ++ v39
private def hist40 := v39.reverse ++ hist39
private theorem hrev40 : hist40.reverse = past40 := by simp only [hist40,List.reverse_append,List.reverse_reverse,hrev39,past40]
private theorem cert39 : certBlock hist39 row39 := by decide
private theorem f39 : Forced past39 v39 := by have e := block_sound cert39;rw [hrev39,show row39.map List.length=v39 by decide] at e;exact e
private def row40 : List (List ℕ) := [[1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1, 84], [], [1], [], [1, 2], [4], []]
private def v40 : List ℕ := [3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0]
private def past41 := past40 ++ v40
private def hist41 := v40.reverse ++ hist40
private theorem hrev41 : hist41.reverse = past41 := by simp only [hist41,List.reverse_append,List.reverse_reverse,hrev40,past41]
private theorem cert40 : certBlock hist40 row40 := by decide
private theorem f40 : Forced past40 v40 := by have e := block_sound cert40;rw [hrev40,show row40.map List.length=v40 by decide] at e;exact e
private def row41 : List (List ℕ) := [[1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1, 13], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1]]
private def v41 : List ℕ := [1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1]
private def past42 := past41 ++ v41
private def hist42 := v41.reverse ++ hist41
private theorem hrev42 : hist42.reverse = past42 := by simp only [hist42,List.reverse_append,List.reverse_reverse,hrev41,past42]
private theorem cert41 : certBlock hist41 row41 := by decide
private theorem f41 : Forced past41 v41 := by have e := block_sound cert41;rw [hrev41,show row41.map List.length=v41 by decide] at e;exact e
private def row42 : List (List ℕ) := [[], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1, 13], [], [1], [], [1, 2], [], [1], [], [1, 2, 4]]
private def v42 : List ℕ := [0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3]
private def past43 := past42 ++ v42
private def hist43 := v42.reverse ++ hist42
private theorem hrev43 : hist43.reverse = past43 := by simp only [hist43,List.reverse_append,List.reverse_reverse,hrev42,past43]
private theorem cert42 : certBlock hist42 row42 := by decide
private theorem f42 : Forced past42 v42 := by have e := block_sound cert42;rw [hrev42,show row42.map List.length=v42 by decide] at e;exact e
private def row43 : List (List ℕ) := [[], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2, 34, 1], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], []]
private def v43 : List ℕ := [0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0]
private def past44 := past43 ++ v43
private def hist44 := v43.reverse ++ hist43
private theorem hrev44 : hist44.reverse = past44 := by simp only [hist44,List.reverse_append,List.reverse_reverse,hrev43,past44]
private theorem cert43 : certBlock hist43 row43 := by decide
private theorem f43 : Forced past43 v43 := by have e := block_sound cert43;rw [hrev43,show row43.map List.length=v43 by decide] at e;exact e
private def row44 : List (List ℕ) := [[1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3, 31], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], []]
private def v44 : List ℕ := [1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0]
private def past45 := past44 ++ v44
private def hist45 := v44.reverse ++ hist44
private theorem hrev45 : hist45.reverse = past45 := by simp only [hist45,List.reverse_append,List.reverse_reverse,hrev44,past45]
private theorem cert44 : certBlock hist44 row44 := by decide
private theorem f44 : Forced past44 v44 := by have e := block_sound cert44;rw [hrev44,show row44.map List.length=v44 by decide] at e;exact e
private def row45 : List (List ℕ) := [[1, 2], [], [1, 8, 2], [], [1], [], [1, 2, 6], [], [1, 4], [], [1], [], [1, 2], [], [1, 4, 2], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1, 8, 2], [], [1], []]
private def v45 : List ℕ := [2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0]
private def past46 := past45 ++ v45
private def hist46 := v45.reverse ++ hist45
private theorem hrev46 : hist46.reverse = past46 := by simp only [hist46,List.reverse_append,List.reverse_reverse,hrev45,past46]
private theorem cert45 : certBlock hist45 row45 := by decide
private theorem f45 : Forced past45 v45 := by have e := block_sound cert45;rw [hrev45,show row45.map List.length=v45 by decide] at e;exact e
private def row46 : List (List ℕ) := [[1, 2, 6], [], [1, 4], [], [1], [26, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1, 13], [2, 6, 1], [], [1], [], [1, 2]]
private def v46 : List ℕ := [3, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 2, 3, 0, 1, 0, 2]
private def past47 := past46 ++ v46
private def hist47 := v46.reverse ++ hist46
private theorem hrev47 : hist47.reverse = past47 := by simp only [hist47,List.reverse_append,List.reverse_reverse,hrev46,past47]
private theorem cert46 : certBlock hist46 row46 := by decide
private theorem f46 : Forced past46 v46 := by have e := block_sound cert46;rw [hrev46,show row46.map List.length=v46 by decide] at e;exact e
private def row47 : List (List ℕ) := [[], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1, 13], [], [1]]
private def v47 : List ℕ := [0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1]
private def past48 := past47 ++ v47
private def hist48 := v47.reverse ++ hist47
private theorem hrev48 : hist48.reverse = past48 := by simp only [hist48,List.reverse_append,List.reverse_reverse,hrev47,past48]
private theorem cert47 : certBlock hist47 row47 := by decide
private theorem f47 : Forced past47 v47 := by have e := block_sound cert47;rw [hrev47,show row47.map List.length=v47 by decide] at e;exact e
private def row48 : List (List ℕ) := [[], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1, 34], []]
private def v48 : List ℕ := [0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 2, 0]
private def past49 := past48 ++ v48
private def hist49 := v48.reverse ++ hist48
private theorem hrev49 : hist49.reverse = past49 := by simp only [hist49,List.reverse_append,List.reverse_reverse,hrev48,past49]
private theorem cert48 : certBlock hist48 row48 := by decide
private theorem f48 : Forced past48 v48 := by have e := block_sound cert48;rw [hrev48,show row48.map List.length=v48 by decide] at e;exact e
private def row49 : List (List ℕ) := [[1], [], [1, 2], [4], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1, 13], [], [1], [], [1, 2], []]
private def v49 : List ℕ := [1, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 3, 0, 1, 0, 2, 0]
private def past50 := past49 ++ v49
private def hist50 := v49.reverse ++ hist49
private theorem hrev50 : hist50.reverse = past50 := by simp only [hist50,List.reverse_append,List.reverse_reverse,hrev49,past50]
private theorem cert49 : certBlock hist49 row49 := by decide
private theorem f49 : Forced past49 v49 := by have e := block_sound cert49;rw [hrev49,show row49.map List.length=v49 by decide] at e;exact e
private def row50 : List (List ℕ) := [[1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1, 13], [], [1], []]
private def v50 : List ℕ := [1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0]
private def past51 := past50 ++ v50
private def hist51 := v50.reverse ++ hist50
private theorem hrev51 : hist51.reverse = past51 := by simp only [hist51,List.reverse_append,List.reverse_reverse,hrev50,past51]
private theorem cert50 : certBlock hist50 row50 := by decide
private theorem f50 : Forced past50 v50 := by have e := block_sound cert50;rw [hrev50,show row50.map List.length=v50 by decide] at e;exact e
private def row51 : List (List ℕ) := [[1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2, 34, 1], [], [1], [], [1, 2]]
private def v51 : List ℕ := [2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 3, 0, 1, 0, 2]
private def past52 := past51 ++ v51
private def hist52 := v51.reverse ++ hist51
private theorem hrev52 : hist52.reverse = past52 := by simp only [hist52,List.reverse_append,List.reverse_reverse,hrev51,past52]
private theorem cert51 : certBlock hist51 row51 := by decide
private theorem f51 : Forced past51 v51 := by have e := block_sound cert51;rw [hrev51,show row51.map List.length=v51 by decide] at e;exact e
private def row52 : List (List ℕ) := [[], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3, 31], [], [1], [], [1, 2], [], [1]]
private def v52 : List ℕ := [0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 3, 0, 1, 0, 2, 0, 1]
private def past53 := past52 ++ v52
private def hist53 := v52.reverse ++ hist52
private theorem hrev53 : hist53.reverse = past53 := by simp only [hist53,List.reverse_append,List.reverse_reverse,hrev52,past53]
private theorem cert52 : certBlock hist52 row52 := by decide
private theorem f52 : Forced past52 v52 := by have e := block_sound cert52;rw [hrev52,show row52.map List.length=v52 by decide] at e;exact e
private def row53 : List (List ℕ) := [[], [1, 2, 4], [], [1], [], [1, 2], [], [1, 8, 2], [], [1], [], [1, 2, 6], [], [1, 4], [], [1], [], [1, 2], [], [1, 4, 2], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2]]
private def v53 : List ℕ := [0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2]
private def past54 := past53 ++ v53
private def hist54 := v53.reverse ++ hist53
private theorem hrev54 : hist54.reverse = past54 := by simp only [hist54,List.reverse_append,List.reverse_reverse,hrev53,past54]
private theorem cert53 : certBlock hist53 row53 := by decide
private theorem f53 : Forced past53 v53 := by have e := block_sound cert53;rw [hrev53,show row53.map List.length=v53 by decide] at e;exact e
private def row54 : List (List ℕ) := [[], [1, 8, 2], [], [1], [], [1, 2, 6], [], [1, 4], [], [1], [26, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2, 622, 1], [], [1], [], [1, 2], []]
private def v54 : List ℕ := [0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 3, 0, 1, 0, 2, 0]
private def past55 := past54 ++ v54
private def hist55 := v54.reverse ++ hist54
private theorem hrev55 : hist55.reverse = past55 := by simp only [hist55,List.reverse_append,List.reverse_reverse,hrev54,past55]
private theorem cert54 : certBlock hist54 row54 := by decide
private theorem f54 : Forced past54 v54 := by have e := block_sound cert54;rw [hrev54,show row54.map List.length=v54 by decide] at e;exact e
private def row55 : List (List ℕ) := [[1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1, 13], [], [1], []]
private def v55 : List ℕ := [1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0]
private def past56 := past55 ++ v55
private def hist56 := v55.reverse ++ hist55
private theorem hrev56 : hist56.reverse = past56 := by simp only [hist56,List.reverse_append,List.reverse_reverse,hrev55,past56]
private theorem cert55 : certBlock hist55 row55 := by decide
private theorem f55 : Forced past55 v55 := by have e := block_sound cert55;rw [hrev55,show row55.map List.length=v55 by decide] at e;exact e
private def row56 : List (List ℕ) := [[1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1, 34], [], [1]]
private def v56 : List ℕ := [2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1]
private def past57 := past56 ++ v56
private def hist57 := v56.reverse ++ hist56
private theorem hrev57 : hist57.reverse = past57 := by simp only [hist57,List.reverse_append,List.reverse_reverse,hrev56,past57]
private theorem cert56 : certBlock hist56 row56 := by decide
private theorem f56 : Forced past56 v56 := by have e := block_sound cert56;rw [hrev56,show row56.map List.length=v56 by decide] at e;exact e
private def row57 : List (List ℕ) := [[], [1, 2], [4], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1, 13], [], [1], [], [1, 2], [], [1]]
private def v57 : List ℕ := [0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 3, 0, 1, 0, 2, 0, 1]
private def past58 := past57 ++ v57
private def hist58 := v57.reverse ++ hist57
private theorem hrev58 : hist58.reverse = past58 := by simp only [hist58,List.reverse_append,List.reverse_reverse,hrev57,past58]
private theorem cert57 : certBlock hist57 row57 := by decide
private theorem f57 : Forced past57 v57 := by have e := block_sound cert57;rw [hrev57,show row57.map List.length=v57 by decide] at e;exact e
private def row58 : List (List ℕ) := [[], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1, 13], [], [1], [], [1, 2]]
private def v58 : List ℕ := [0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0, 2]
private def past59 := past58 ++ v58
private def hist59 := v58.reverse ++ hist58
private theorem hrev59 : hist59.reverse = past59 := by simp only [hist59,List.reverse_append,List.reverse_reverse,hrev58,past59]
private theorem cert58 : certBlock hist58 row58 := by decide
private theorem f58 : Forced past58 v58 := by have e := block_sound cert58;rw [hrev58,show row58.map List.length=v58 by decide] at e;exact e
private def row59 : List (List ℕ) := [[], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2, 34, 1], [], [1], [], [1, 2], []]
private def v59 : List ℕ := [0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 3, 0, 1, 0, 2, 0]
private def past60 := past59 ++ v59
private def hist60 := v59.reverse ++ hist59
private theorem hrev60 : hist60.reverse = past60 := by simp only [hist60,List.reverse_append,List.reverse_reverse,hrev59,past60]
private theorem cert59 : certBlock hist59 row59 := by decide
private theorem f59 : Forced past59 v59 := by have e := block_sound cert59;rw [hrev59,show row59.map List.length=v59 by decide] at e;exact e
private def row60 : List (List ℕ) := [[1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3, 31], [], [1], [], [1, 2], [], [1], []]
private def v60 : List ℕ := [1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0]
private def past61 := past60 ++ v60
private def hist61 := v60.reverse ++ hist60
private theorem hrev61 : hist61.reverse = past61 := by simp only [hist61,List.reverse_append,List.reverse_reverse,hrev60,past61]
private theorem cert60 : certBlock hist60 row60 := by decide
private theorem f60 : Forced past60 v60 := by have e := block_sound cert60;rw [hrev60,show row60.map List.length=v60 by decide] at e;exact e
private def row61 : List (List ℕ) := [[1, 2, 4], [], [1], [], [1, 2], [], [1, 8, 2], [], [1], [], [1, 2, 6], [], [1, 4], [], [1], [], [1, 2], [], [1, 4, 2], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], []]
private def v61 : List ℕ := [3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0]
private def past62 := past61 ++ v61
private def hist62 := v61.reverse ++ hist61
private theorem hrev62 : hist62.reverse = past62 := by simp only [hist62,List.reverse_append,List.reverse_reverse,hrev61,past62]
private theorem cert61 : certBlock hist61 row61 := by decide
private theorem f61 : Forced past61 v61 := by have e := block_sound cert61;rw [hrev61,show row61.map List.length=v61 by decide] at e;exact e
private def row62 : List (List ℕ) := [[1, 8, 2], [], [1], [], [1, 2, 6], [], [1, 4], [], [1], [26, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2, 255], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [8, 1], []]
private def v62 : List ℕ := [3, 0, 1, 0, 3, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 2, 0]
private def past63 := past62 ++ v62
private def hist63 := v62.reverse ++ hist62
private theorem hrev63 : hist63.reverse = past63 := by simp only [hist63,List.reverse_append,List.reverse_reverse,hrev62,past63]
private theorem cert62 : certBlock hist62 row62 := by decide
private theorem f62 : Forced past62 v62 := by have e := block_sound cert62;rw [hrev62,show row62.map List.length=v62 by decide] at e;exact e
private def row63 : List (List ℕ) := [[1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2, 13, 1], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1]]
private def v63 : List ℕ := [1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1]
private def past64 := past63 ++ v63
private def hist64 := v63.reverse ++ hist63
private theorem hrev64 : hist64.reverse = past64 := by simp only [hist64,List.reverse_append,List.reverse_reverse,hrev63,past64]
private theorem cert63 : certBlock hist63 row63 := by decide
private theorem f63 : Forced past63 v63 := by have e := block_sound cert63;rw [hrev63,show row63.map List.length=v63 by decide] at e;exact e
private def row64 : List (List ℕ) := [[], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1, 13], [], [1], [], [1, 2], [], [1], [], [1, 2, 4]]
private def v64 : List ℕ := [0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3]
private def past65 := past64 ++ v64
private def hist65 := v64.reverse ++ hist64
private theorem hrev65 : hist65.reverse = past65 := by simp only [hist65,List.reverse_append,List.reverse_reverse,hrev64,past65]
private theorem cert64 : certBlock hist64 row64 := by decide
private theorem f64 : Forced past64 v64 := by have e := block_sound cert64;rw [hrev64,show row64.map List.length=v64 by decide] at e;exact e
private def row65 : List (List ℕ) := [[], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1, 34], [], [1], [], [1, 2], [4], [], [1]]
private def v65 : List ℕ := [0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1]
private def past66 := past65 ++ v65
private def hist66 := v65.reverse ++ hist65
private theorem hrev66 : hist66.reverse = past66 := by simp only [hist66,List.reverse_append,List.reverse_reverse,hrev65,past66]
private theorem cert65 : certBlock hist65 row65 := by decide
private theorem f65 : Forced past65 v65 := by have e := block_sound cert65;rw [hrev65,show row65.map List.length=v65 by decide] at e;exact e
private def row66 : List (List ℕ) := [[2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1, 13], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], []]
private def v66 : List ℕ := [2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0]
private def past67 := past66 ++ v66
private def hist67 := v66.reverse ++ hist66
private theorem hrev67 : hist67.reverse = past67 := by simp only [hist67,List.reverse_append,List.reverse_reverse,hrev66,past67]
private theorem cert66 : certBlock hist66 row66 := by decide
private theorem f66 : Forced past66 v66 := by have e := block_sound cert66;rw [hrev66,show row66.map List.length=v66 by decide] at e;exact e
private def row67 : List (List ℕ) := [[1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1, 13], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], []]
private def v67 : List ℕ := [2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0]
private def past68 := past67 ++ v67
private def hist68 := v67.reverse ++ hist67
private theorem hrev68 : hist68.reverse = past68 := by simp only [hist68,List.reverse_append,List.reverse_reverse,hrev67,past68]
private theorem cert67 : certBlock hist67 row67 := by decide
private theorem f67 : Forced past67 v67 := by have e := block_sound cert67;rw [hrev67,show row67.map List.length=v67 by decide] at e;exact e
private def row68 : List (List ℕ) := [[1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2, 34, 1], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1]]
private def v68 : List ℕ := [1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1]
private def past69 := past68 ++ v68
private def hist69 := v68.reverse ++ hist68
private theorem hrev69 : hist69.reverse = past69 := by simp only [hist69,List.reverse_append,List.reverse_reverse,hrev68,past69]
private theorem cert68 : certBlock hist68 row68 := by decide
private theorem f68 : Forced past68 v68 := by have e := block_sound cert68;rw [hrev68,show row68.map List.length=v68 by decide] at e;exact e
private def row69 : List (List ℕ) := [[], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3, 31], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2]]
private def v69 : List ℕ := [0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2]
private def past70 := past69 ++ v69
private def hist70 := v69.reverse ++ hist69
private theorem hrev70 : hist70.reverse = past70 := by simp only [hist70,List.reverse_append,List.reverse_reverse,hrev69,past70]
private theorem cert69 : certBlock hist69 row69 := by decide
private theorem f69 : Forced past69 v69 := by have e := block_sound cert69;rw [hrev69,show row69.map List.length=v69 by decide] at e;exact e
private def row70 : List (List ℕ) := [[], [1, 8, 2], [], [1], [], [1, 2, 6], [], [1, 4], [], [1], [], [1, 2], [], [1, 4, 2], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1, 8, 2], [], [1], [], [1, 2, 6]]
private def v70 : List ℕ := [0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3]
private def past71 := past70 ++ v70
private def hist71 := v70.reverse ++ hist70
private theorem hrev71 : hist71.reverse = past71 := by simp only [hist71,List.reverse_append,List.reverse_reverse,hrev70,past71]
private theorem cert70 : certBlock hist70 row70 := by decide
private theorem f70 : Forced past70 v70 := by have e := block_sound cert70;rw [hrev70,show row70.map List.length=v70 by decide] at e;exact e
private def row71 : List (List ℕ) := [[], [1, 4], [], [1], [26, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1, 13], [2, 6, 1], [], [1], [], [1, 2], []]
private def v71 : List ℕ := [0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 2, 3, 0, 1, 0, 2, 0]
private def past72 := past71 ++ v71
private def hist72 := v71.reverse ++ hist71
private theorem hrev72 : hist72.reverse = past72 := by simp only [hist72,List.reverse_append,List.reverse_reverse,hrev71,past72]
private theorem cert71 : certBlock hist71 row71 := by decide
private theorem f71 : Forced past71 v71 := by have e := block_sound cert71;rw [hrev71,show row71.map List.length=v71 by decide] at e;exact e
private def row72 : List (List ℕ) := [[1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1, 13], [], [1], []]
private def v72 : List ℕ := [1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0]
private def past73 := past72 ++ v72
private def hist73 := v72.reverse ++ hist72
private theorem hrev73 : hist73.reverse = past73 := by simp only [hist73,List.reverse_append,List.reverse_reverse,hrev72,past73]
private theorem cert72 : certBlock hist72 row72 := by decide
private theorem f72 : Forced past72 v72 := by have e := block_sound cert72;rw [hrev72,show row72.map List.length=v72 by decide] at e;exact e
private def row73 : List (List ℕ) := [[1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1, 34], [], [1]]
private def v73 : List ℕ := [2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1]
private def past74 := past73 ++ v73
private def hist74 := v73.reverse ++ hist73
private theorem hrev74 : hist74.reverse = past74 := by simp only [hist74,List.reverse_append,List.reverse_reverse,hrev73,past74]
private theorem cert73 : certBlock hist73 row73 := by decide
private theorem f73 : Forced past73 v73 := by have e := block_sound cert73;rw [hrev73,show row73.map List.length=v73 by decide] at e;exact e
private def row74 : List (List ℕ) := [[], [1, 2], [4], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1, 13], [], [1], [], [1, 2], [], [1]]
private def v74 : List ℕ := [0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 3, 0, 1, 0, 2, 0, 1]
private def past75 := past74 ++ v74
private def hist75 := v74.reverse ++ hist74
private theorem hrev75 : hist75.reverse = past75 := by simp only [hist75,List.reverse_append,List.reverse_reverse,hrev74,past75]
private theorem cert74 : certBlock hist74 row74 := by decide
private theorem f74 : Forced past74 v74 := by have e := block_sound cert74;rw [hrev74,show row74.map List.length=v74 by decide] at e;exact e
private def row75 : List (List ℕ) := [[], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1, 13], [], [1], [], [1, 2]]
private def v75 : List ℕ := [0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0, 2]
private def past76 := past75 ++ v75
private def hist76 := v75.reverse ++ hist75
private theorem hrev76 : hist76.reverse = past76 := by simp only [hist76,List.reverse_append,List.reverse_reverse,hrev75,past76]
private theorem cert75 : certBlock hist75 row75 := by decide
private theorem f75 : Forced past75 v75 := by have e := block_sound cert75;rw [hrev75,show row75.map List.length=v75 by decide] at e;exact e
private def row76 : List (List ℕ) := [[], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2, 34, 1], [], [1], [], [1, 2], []]
private def v76 : List ℕ := [0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 3, 0, 1, 0, 2, 0]
private def past77 := past76 ++ v76
private def hist77 := v76.reverse ++ hist76
private theorem hrev77 : hist77.reverse = past77 := by simp only [hist77,List.reverse_append,List.reverse_reverse,hrev76,past77]
private theorem cert76 : certBlock hist76 row76 := by decide
private theorem f76 : Forced past76 v76 := by have e := block_sound cert76;rw [hrev76,show row76.map List.length=v76 by decide] at e;exact e
private def row77 : List (List ℕ) := [[1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3, 31], [], [1], [], [1, 2], [], [1], []]
private def v77 : List ℕ := [1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0]
private def past78 := past77 ++ v77
private def hist78 := v77.reverse ++ hist77
private theorem hrev78 : hist78.reverse = past78 := by simp only [hist78,List.reverse_append,List.reverse_reverse,hrev77,past78]
private theorem cert77 : certBlock hist77 row77 := by decide
private theorem f77 : Forced past77 v77 := by have e := block_sound cert77;rw [hrev77,show row77.map List.length=v77 by decide] at e;exact e
private def row78 : List (List ℕ) := [[1, 2, 4], [], [1], [], [1, 2], [], [1, 8, 2], [], [1], [], [1, 2, 6], [], [1, 4], [], [1], [], [1, 2], [], [1, 4, 2], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], []]
private def v78 : List ℕ := [3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0]
private def past79 := past78 ++ v78
private def hist79 := v78.reverse ++ hist78
private theorem hrev79 : hist79.reverse = past79 := by simp only [hist79,List.reverse_append,List.reverse_reverse,hrev78,past79]
private theorem cert78 : certBlock hist78 row78 := by decide
private theorem f78 : Forced past78 v78 := by have e := block_sound cert78;rw [hrev78,show row78.map List.length=v78 by decide] at e;exact e
private def row79 : List (List ℕ) := [[1, 8, 2], [], [1], [], [1, 2, 6], [], [1, 4], [], [1], [26, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2, 261, 1], [], [1], [], [1, 2], [], [1]]
private def v79 : List ℕ := [3, 0, 1, 0, 3, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 3, 0, 1, 0, 2, 0, 1]
private def past80 := past79 ++ v79
private def hist80 := v79.reverse ++ hist79
private theorem hrev80 : hist80.reverse = past80 := by simp only [hist80,List.reverse_append,List.reverse_reverse,hrev79,past80]
private theorem cert79 : certBlock hist79 row79 := by decide
private theorem f79 : Forced past79 v79 := by have e := block_sound cert79;rw [hrev79,show row79.map List.length=v79 by decide] at e;exact e
private def row80 : List (List ℕ) := [[], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1, 13], [], [1], [], [1, 2]]
private def v80 : List ℕ := [0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0, 2]
private def past81 := past80 ++ v80
private def hist81 := v80.reverse ++ hist80
private theorem hrev81 : hist81.reverse = past81 := by simp only [hist81,List.reverse_append,List.reverse_reverse,hrev80,past81]
private theorem cert80 : certBlock hist80 row80 := by decide
private theorem f80 : Forced past80 v80 := by have e := block_sound cert80;rw [hrev80,show row80.map List.length=v80 by decide] at e;exact e
private def row81 : List (List ℕ) := [[], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1, 34], [], [1], []]
private def v81 : List ℕ := [0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0]
private def past82 := past81 ++ v81
private def hist82 := v81.reverse ++ hist81
private theorem hrev82 : hist82.reverse = past82 := by simp only [hist82,List.reverse_append,List.reverse_reverse,hrev81,past82]
private theorem cert81 : certBlock hist81 row81 := by decide
private theorem f81 : Forced past81 v81 := by have e := block_sound cert81;rw [hrev81,show row81.map List.length=v81 by decide] at e;exact e
private def row82 : List (List ℕ) := [[1, 2], [4], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1, 13], [], [1], [], [1, 2], [], [1], []]
private def v82 : List ℕ := [2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0]
private def past83 := past82 ++ v82
private def hist83 := v82.reverse ++ hist82
private theorem hrev83 : hist83.reverse = past83 := by simp only [hist83,List.reverse_append,List.reverse_reverse,hrev82,past83]
private theorem cert82 : certBlock hist82 row82 := by decide
private theorem f82 : Forced past82 v82 := by have e := block_sound cert82;rw [hrev82,show row82.map List.length=v82 by decide] at e;exact e
private def row83 : List (List ℕ) := [[1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1, 13], [], [1], [], [1, 2], []]
private def v83 : List ℕ := [3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0, 2, 0]
private def past84 := past83 ++ v83
private def hist84 := v83.reverse ++ hist83
private theorem hrev84 : hist84.reverse = past84 := by simp only [hist84,List.reverse_append,List.reverse_reverse,hrev83,past84]
private theorem cert83 : certBlock hist83 row83 := by decide
private theorem f83 : Forced past83 v83 := by have e := block_sound cert83;rw [hrev83,show row83.map List.length=v83 by decide] at e;exact e
private def row84 : List (List ℕ) := [[1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2, 34, 1], [], [1], [], [1, 2], [], [1]]
private def v84 : List ℕ := [1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 3, 0, 1, 0, 2, 0, 1]
private def past85 := past84 ++ v84
private def hist85 := v84.reverse ++ hist84
private theorem hrev85 : hist85.reverse = past85 := by simp only [hist85,List.reverse_append,List.reverse_reverse,hrev84,past85]
private theorem cert84 : certBlock hist84 row84 := by decide
private theorem f84 : Forced past84 v84 := by have e := block_sound cert84;rw [hrev84,show row84.map List.length=v84 by decide] at e;exact e
private def row85 : List (List ℕ) := [[], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3, 31], [], [1], [], [1, 2], [], [1], [], [1, 2, 4]]
private def v85 : List ℕ := [0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3]
private def past86 := past85 ++ v85
private def hist86 := v85.reverse ++ hist85
private theorem hrev86 : hist86.reverse = past86 := by simp only [hist86,List.reverse_append,List.reverse_reverse,hrev85,past86]
private theorem cert85 : certBlock hist85 row85 := by decide
private theorem f85 : Forced past85 v85 := by have e := block_sound cert85;rw [hrev85,show row85.map List.length=v85 by decide] at e;exact e
private def row86 : List (List ℕ) := [[], [1], [], [1, 2], [], [1, 8, 2], [], [1], [], [1, 2, 6], [], [1, 4], [], [1], [], [1, 2], [], [1, 4, 2], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1, 8, 2]]
private def v86 : List ℕ := [0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3]
private def past87 := past86 ++ v86
private def hist87 := v86.reverse ++ hist86
private theorem hrev87 : hist87.reverse = past87 := by simp only [hist87,List.reverse_append,List.reverse_reverse,hrev86,past87]
private theorem cert86 : certBlock hist86 row86 := by decide
private theorem f86 : Forced past86 v86 := by have e := block_sound cert86;rw [hrev86,show row86.map List.length=v86 by decide] at e;exact e
private def row87 : List (List ℕ) := [[], [1], [], [1, 2, 6], [], [1, 4], [], [1], [26, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2, 255], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [8, 1], [], [1]]
private def v87 : List ℕ := [0, 1, 0, 3, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 2, 0, 1]
private def past88 := past87 ++ v87
private def hist88 := v87.reverse ++ hist87
private theorem hrev88 : hist88.reverse = past88 := by simp only [hist88,List.reverse_append,List.reverse_reverse,hrev87,past88]
private theorem cert87 : certBlock hist87 row87 := by decide
private theorem f87 : Forced past87 v87 := by have e := block_sound cert87;rw [hrev87,show row87.map List.length=v87 by decide] at e;exact e
private def row88 : List (List ℕ) := [[], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2, 13, 1], [], [1], [], [1, 2], [], [1], [], [1, 2, 4, 799], [], [1], []]
private def v88 : List ℕ := [0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0]
private def past89 := past88 ++ v88
private def hist89 := v88.reverse ++ hist88
private theorem hrev89 : hist89.reverse = past89 := by simp only [hist89,List.reverse_append,List.reverse_reverse,hrev88,past89]
private theorem cert88 : certBlock hist88 row88 := by decide
private theorem f88 : Forced past88 v88 := by have e := block_sound cert88;rw [hrev88,show row88.map List.length=v88 by decide] at e;exact e
private def row89 : List (List ℕ) := [[1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [], [1, 2, 4, 8], [], [1], [], [1, 2], [], [1], [16, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1]]
private def v89 : List ℕ := [2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1]
private def past90 := past89 ++ v89
private def hist90 := v89.reverse ++ hist89
private theorem hrev90 : hist90.reverse = past90 := by simp only [hist90,List.reverse_append,List.reverse_reverse,hrev89,past90]
private theorem cert89 : certBlock hist89 row89 := by decide
private theorem f89 : Forced past89 v89 := by have e := block_sound cert89;rw [hrev89,show row89.map List.length=v89 by decide] at e;exact e
private def row90 : List (List ℕ) := [[4, 1], [], [1, 3], [2], [], [1], [2, 1, 13], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2]]
private def v90 : List ℕ := [2, 0, 2, 1, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2]
private def past91 := past90 ++ v90
private def hist91 := v90.reverse ++ hist90
private theorem hrev91 : hist91.reverse = past91 := by simp only [hist91,List.reverse_append,List.reverse_reverse,hrev90,past91]
private theorem cert90 : certBlock hist90 row90 := by decide
private theorem f90 : Forced past90 v90 := by have e := block_sound cert90;rw [hrev90,show row90.map List.length=v90 by decide] at e;exact e
private def row91 : List (List ℕ) := [[], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1, 13], [], [1], [], [1, 2], [], [1], [], [1, 2, 4, 34], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], []]
private def v91 : List ℕ := [0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0]
private def past92 := past91 ++ v91
private def hist92 := v91.reverse ++ hist91
private theorem hrev92 : hist92.reverse = past92 := by simp only [hist92,List.reverse_append,List.reverse_reverse,hrev91,past92]
private theorem cert91 : certBlock hist91 row91 := by decide
private theorem f91 : Forced past91 v91 := by have e := block_sound cert91;rw [hrev91,show row91.map List.length=v91 by decide] at e;exact e
private def row92 : List (List ℕ) := [[1, 2, 4, 8], [], [1], [], [1, 2], [], [1], [16, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1, 13], [], [1], [], [1, 2], []]
private def v92 : List ℕ := [4, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0, 2, 0]
private def past93 := past92 ++ v92
private def hist93 := v92.reverse ++ hist92
private theorem hrev93 : hist93.reverse = past93 := by simp only [hist93,List.reverse_append,List.reverse_reverse,hrev92,past93]
private theorem cert92 : certBlock hist92 row92 := by decide
private theorem f92 : Forced past92 v92 := by have e := block_sound cert92;rw [hrev92,show row92.map List.length=v92 by decide] at e;exact e
private def row93 : List (List ℕ) := [[1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1, 84], [], [1], [], [1, 2]]
private def v93 : List ℕ := [1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2]
private def past94 := past93 ++ v93
private def hist94 := v93.reverse ++ hist93
private theorem hrev94 : hist94.reverse = past94 := by simp only [hist94,List.reverse_append,List.reverse_reverse,hrev93,past94]
private theorem cert93 : certBlock hist93 row93 := by decide
private theorem f93 : Forced past93 v93 := by have e := block_sound cert93;rw [hrev93,show row93.map List.length=v93 by decide] at e;exact e
private def row94 : List (List ℕ) := [[4], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1, 13], [], [1], [], [1, 2], [], [1], [], [1, 2, 4]]
private def v94 : List ℕ := [1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3]
private def past95 := past94 ++ v94
private def hist95 := v94.reverse ++ hist94
private theorem hrev95 : hist95.reverse = past95 := by simp only [hist95,List.reverse_append,List.reverse_reverse,hrev94,past95]
private theorem cert94 : certBlock hist94 row94 := by decide
private theorem f94 : Forced past94 v94 := by have e := block_sound cert94;rw [hrev94,show row94.map List.length=v94 by decide] at e;exact e
private def row95 : List (List ℕ) := [[], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1, 13], [], [1], [], [1, 2], [], [1]]
private def v95 : List ℕ := [0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0, 2, 0, 1]
private def past96 := past95 ++ v95
private def hist96 := v95.reverse ++ hist95
private theorem hrev96 : hist96.reverse = past96 := by simp only [hist96,List.reverse_append,List.reverse_reverse,hrev95,past96]
private theorem cert95 : certBlock hist95 row95 := by decide
private theorem f95 : Forced past95 v95 := by have e := block_sound cert95;rw [hrev95,show row95.map List.length=v95 by decide] at e;exact e
private def row96 : List (List ℕ) := [[], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2, 34, 1], [], [1], [], [1, 2], [], [1], []]
private def v96 : List ℕ := [0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 3, 0, 1, 0, 2, 0, 1, 0]
private def past97 := past96 ++ v96
private def hist97 := v96.reverse ++ hist96
private theorem hrev97 : hist97.reverse = past97 := by simp only [hist97,List.reverse_append,List.reverse_reverse,hrev96,past97]
private theorem cert96 : certBlock hist96 row96 := by decide
private theorem f96 : Forced past96 v96 := by have e := block_sound cert96;rw [hrev96,show row96.map List.length=v96 by decide] at e;exact e
private def row97 : List (List ℕ) := [[1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3, 31], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], []]
private def v97 : List ℕ := [3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0]
private def past98 := past97 ++ v97
private def hist98 := v97.reverse ++ hist97
private theorem hrev98 : hist98.reverse = past98 := by simp only [hist98,List.reverse_append,List.reverse_reverse,hrev97,past98]
private theorem cert97 : certBlock hist97 row97 := by decide
private theorem f97 : Forced past97 v97 := by have e := block_sound cert97;rw [hrev97,show row97.map List.length=v97 by decide] at e;exact e
private def row98 : List (List ℕ) := [[1], [], [1, 2], [], [1, 8, 2], [], [1], [], [1, 2, 6], [], [1, 4], [], [1], [], [1, 2], [], [1, 4, 2], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1, 8, 2], []]
private def v98 : List ℕ := [1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0]
private def past99 := past98 ++ v98
private def hist99 := v98.reverse ++ hist98
private theorem hrev99 : hist99.reverse = past99 := by simp only [hist99,List.reverse_append,List.reverse_reverse,hrev98,past99]
private theorem cert98 : certBlock hist98 row98 := by decide
private theorem f98 : Forced past98 v98 := by have e := block_sound cert98;rw [hrev98,show row98.map List.length=v98 by decide] at e;exact e
private def row99 : List (List ℕ) := [[1], [], [1, 2, 6], [], [1, 4], [], [1], [26, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1, 13], [2, 6, 1], [], [1]]
private def v99 : List ℕ := [1, 0, 3, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 2, 3, 0, 1]
private def past100 := past99 ++ v99
private def hist100 := v99.reverse ++ hist99
private theorem hrev100 : hist100.reverse = past100 := by simp only [hist100,List.reverse_append,List.reverse_reverse,hrev99,past100]
private theorem cert99 : certBlock hist99 row99 := by decide
private theorem f99 : Forced past99 v99 := by have e := block_sound cert99;rw [hrev99,show row99.map List.length=v99 by decide] at e;exact e
private def row100 : List (List ℕ) := [[], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1, 13]]
private def v100 : List ℕ := [0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3]
private def past101 := past100 ++ v100
private def hist101 := v100.reverse ++ hist100
private theorem hrev101 : hist101.reverse = past101 := by simp only [hist101,List.reverse_append,List.reverse_reverse,hrev100,past101]
private theorem cert100 : certBlock hist100 row100 := by decide
private theorem f100 : Forced past100 v100 := by have e := block_sound cert100;rw [hrev100,show row100.map List.length=v100 by decide] at e;exact e
private def row101 : List (List ℕ) := [[], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], []]
private def v101 : List ℕ := [0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0]
private def past102 := past101 ++ v101
private def hist102 := v101.reverse ++ hist101
private theorem hrev102 : hist102.reverse = past102 := by simp only [hist102,List.reverse_append,List.reverse_reverse,hrev101,past102]
private theorem cert101 : certBlock hist101 row101 := by decide
private theorem f101 : Forced past101 v101 := by have e := block_sound cert101;rw [hrev101,show row101.map List.length=v101 by decide] at e;exact e
private def row102 : List (List ℕ) := [[1, 34], [], [1], [], [1, 2], [4], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1, 13], [], [1], []]
private def v102 : List ℕ := [2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 3, 0, 1, 0]
private def past103 := past102 ++ v102
private def hist103 := v102.reverse ++ hist102
private theorem hrev103 : hist103.reverse = past103 := by simp only [hist103,List.reverse_append,List.reverse_reverse,hrev102,past103]
private theorem cert102 : certBlock hist102 row102 := by decide
private theorem f102 : Forced past102 v102 := by have e := block_sound cert102;rw [hrev102,show row102.map List.length=v102 by decide] at e;exact e
private def row103 : List (List ℕ) := [[1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1, 13], []]
private def v103 : List ℕ := [2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0]
private def past104 := past103 ++ v103
private def hist104 := v103.reverse ++ hist103
private theorem hrev104 : hist104.reverse = past104 := by simp only [hist104,List.reverse_append,List.reverse_reverse,hrev103,past104]
private theorem cert103 : certBlock hist103 row103 := by decide
private theorem f103 : Forced past103 v103 := by have e := block_sound cert103;rw [hrev103,show row103.map List.length=v103 by decide] at e;exact e
private def row104 : List (List ℕ) := [[1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2, 34, 1], [], [1]]
private def v104 : List ℕ := [1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 3, 0, 1]
private def past105 := past104 ++ v104
private def hist105 := v104.reverse ++ hist104
private theorem hrev105 : hist105.reverse = past105 := by simp only [hist105,List.reverse_append,List.reverse_reverse,hrev104,past105]
private theorem cert104 : certBlock hist104 row104 := by decide
private theorem f104 : Forced past104 v104 := by have e := block_sound cert104;rw [hrev104,show row104.map List.length=v104 by decide] at e;exact e
private def row105 : List (List ℕ) := [[], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3, 31], [], [1], [], [1, 2]]
private def v105 : List ℕ := [0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 3, 0, 1, 0, 2]
private def past106 := past105 ++ v105
private def hist106 := v105.reverse ++ hist105
private theorem hrev106 : hist106.reverse = past106 := by simp only [hist106,List.reverse_append,List.reverse_reverse,hrev105,past106]
private theorem cert105 : certBlock hist105 row105 := by decide
private theorem f105 : Forced past105 v105 := by have e := block_sound cert105;rw [hrev105,show row105.map List.length=v105 by decide] at e;exact e
private def row106 : List (List ℕ) := [[], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1, 8, 2], [], [1], [], [1, 2, 6], [], [1, 4], [], [1], [], [1, 2], [], [1, 4, 2], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1]]
private def v106 : List ℕ := [0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1]
private def past107 := past106 ++ v106
private def hist107 := v106.reverse ++ hist106
private theorem hrev107 : hist107.reverse = past107 := by simp only [hist107,List.reverse_append,List.reverse_reverse,hrev106,past107]
private theorem cert106 : certBlock hist106 row106 := by decide
private theorem f106 : Forced past106 v106 := by have e := block_sound cert106;rw [hrev106,show row106.map List.length=v106 by decide] at e;exact e
private def row107 : List (List ℕ) := [[], [1, 2], [], [1, 8, 2], [], [1], [], [1, 2, 6], [], [1, 4], [], [1], [26, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1]]
private def v107 : List ℕ := [0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2]
private def past108 := past107 ++ v107
private def hist108 := v107.reverse ++ hist107
private theorem hrev108 : hist108.reverse = past108 := by simp only [hist108,List.reverse_append,List.reverse_reverse,hrev107,past108]
private theorem cert107 : certBlock hist107 row107 := by decide
private theorem f107 : Forced past107 v107 := by have e := block_sound cert107;rw [hrev107,show row107.map List.length=v107 by decide] at e;exact e
private def row108 : List (List ℕ) := [[], [1, 13], [2, 6, 1], [], [1], [], [1, 2], [], [1], [], [1, 2, 4, 261], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [], [1, 2, 4, 8], [], [1], [], [1, 2], []]
private def v108 : List ℕ := [0, 2, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 2, 0]
private def past109 := past108 ++ v108
private def hist109 := v108.reverse ++ hist108
private theorem hrev109 : hist109.reverse = past109 := by simp only [hist109,List.reverse_append,List.reverse_reverse,hrev108,past109]
private theorem cert108 : certBlock hist108 row108 := by decide
private theorem f108 : Forced past108 v108 := by have e := block_sound cert108;rw [hrev108,show row108.map List.length=v108 by decide] at e;exact e
private def row109 : List (List ℕ) := [[1], [16, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1, 13], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], []]
private def v109 : List ℕ := [1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0]
private def past110 := past109 ++ v109
private def hist110 := v109.reverse ++ hist109
private theorem hrev110 : hist110.reverse = past110 := by simp only [hist110,List.reverse_append,List.reverse_reverse,hrev109,past110]
private theorem cert109 : certBlock hist109 row109 := by decide
private theorem f109 : Forced past109 v109 := by have e := block_sound cert109;rw [hrev109,show row109.map List.length=v109 by decide] at e;exact e
private def row110 : List (List ℕ) := [[1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1, 13], [], [1], [], [1, 2], [], [1], [], [1, 2, 4, 34], []]
private def v110 : List ℕ := [2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0]
private def past111 := past110 ++ v110
private def hist111 := v110.reverse ++ hist110
private theorem hrev111 : hist111.reverse = past111 := by simp only [hist111,List.reverse_append,List.reverse_reverse,hrev110,past111]
private theorem cert110 : certBlock hist110 row110 := by decide
private theorem f110 : Forced past110 v110 := by have e := block_sound cert110;rw [hrev110,show row110.map List.length=v110 by decide] at e;exact e
private def row111 : List (List ℕ) := [[1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [], [1, 2, 4, 8], [], [1], [], [1, 2], [], [1], [16, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2]]
private def v111 : List ℕ := [1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2]
private def past112 := past111 ++ v111
private def hist112 := v111.reverse ++ hist111
private theorem hrev112 : hist112.reverse = past112 := by simp only [hist112,List.reverse_append,List.reverse_reverse,hrev111,past112]
private theorem cert111 : certBlock hist111 row111 := by decide
private theorem f111 : Forced past111 v111 := by have e := block_sound cert111;rw [hrev111,show row111.map List.length=v111 by decide] at e;exact e
private def row112 : List (List ℕ) := [[], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1, 13], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1]]
private def v112 : List ℕ := [0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1]
private def past113 := past112 ++ v112
private def hist113 := v112.reverse ++ hist112
private theorem hrev113 : hist113.reverse = past113 := by simp only [hist113,List.reverse_append,List.reverse_reverse,hrev112,past113]
private theorem cert112 : certBlock hist112 row112 := by decide
private theorem f112 : Forced past112 v112 := by have e := block_sound cert112;rw [hrev112,show row112.map List.length=v112 by decide] at e;exact e
private def row113 : List (List ℕ) := [[], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1, 84], [], [1], [], [1, 2], [4], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1], []]
private def v113 : List ℕ := [0, 2, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0]
private def past114 := past113 ++ v113
private def hist114 := v113.reverse ++ hist113
private theorem hrev114 : hist114.reverse = past114 := by simp only [hist114,List.reverse_append,List.reverse_reverse,hrev113,past114]
private theorem cert113 : certBlock hist113 row113 := by decide
private theorem f113 : Forced past113 v113 := by have e := block_sound cert113;rw [hrev113,show row113.map List.length=v113 by decide] at e;exact e
private def row114 : List (List ℕ) := [[1], [], [1, 2], [], [1], [4, 1, 13], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], []]
private def v114 : List ℕ := [1, 0, 2, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0]
private def past115 := past114 ++ v114
private def hist115 := v114.reverse ++ hist114
private theorem hrev115 : hist115.reverse = past115 := by simp only [hist115,List.reverse_append,List.reverse_reverse,hrev114,past115]
private theorem cert114 : certBlock hist114 row114 := by decide
private theorem f114 : Forced past114 v114 := by have e := block_sound cert114;rw [hrev114,show row114.map List.length=v114 by decide] at e;exact e
private def row115 : List (List ℕ) := [[1], [4, 1], [], [1, 3], [2], [], [1], [2, 1, 13], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], []]
private def v115 : List ℕ := [1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0]
private def past116 := past115 ++ v115
private def hist116 := v115.reverse ++ hist115
private theorem hrev116 : hist116.reverse = past116 := by simp only [hist116,List.reverse_append,List.reverse_reverse,hrev115,past116]
private theorem cert115 : certBlock hist115 row115 := by decide
private theorem f115 : Forced past115 v115 := by have e := block_sound cert115;rw [hrev115,show row115.map List.length=v115 by decide] at e;exact e
private def row116 : List (List ℕ) := [[1, 2], [], [1], [4, 1], [], [1, 3], [2, 34, 1], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2]]
private def v116 : List ℕ := [2, 0, 1, 2, 0, 2, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2]
private def past117 := past116 ++ v116
private def hist117 := v116.reverse ++ hist116
private theorem hrev117 : hist117.reverse = past117 := by simp only [hist117,List.reverse_append,List.reverse_reverse,hrev116,past117]
private theorem cert116 : certBlock hist116 row116 := by decide
private theorem f116 : Forced past116 v116 := by have e := block_sound cert116;rw [hrev116,show row116.map List.length=v116 by decide] at e;exact e
private def row117 : List (List ℕ) := [[], [1], [4, 1], [], [1, 3, 31], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1, 8, 2], [], [1], [], [1, 2, 6], [], [1, 4], [], [1], [], [1, 2], [], [1, 4, 2], []]
private def v117 : List ℕ := [0, 1, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0]
private def past118 := past117 ++ v117
private def hist118 := v117.reverse ++ hist117
private theorem hrev118 : hist118.reverse = past118 := by simp only [hist118,List.reverse_append,List.reverse_reverse,hrev117,past118]
private theorem cert117 : certBlock hist117 row117 := by decide
private theorem f117 : Forced past117 v117 := by have e := block_sound cert117;rw [hrev117,show row117.map List.length=v117 by decide] at e;exact e
private def row118 : List (List ℕ) := [[1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1, 8, 2], [], [1], [], [1, 2, 6], [], [1, 4], [], [1], [26, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2]]
private def v118 : List ℕ := [1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2]
private def past119 := past118 ++ v118
private def hist119 := v118.reverse ++ hist118
private theorem hrev119 : hist119.reverse = past119 := by simp only [hist119,List.reverse_append,List.reverse_reverse,hrev118,past119]
private theorem cert118 : certBlock hist118 row118 := by decide
private theorem f118 : Forced past118 v118 := by have e := block_sound cert118;rw [hrev118,show row118.map List.length=v118 by decide] at e;exact e
private def row119 : List (List ℕ) := [[], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1, 13], [2, 6, 1], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1]]
private def v119 : List ℕ := [0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 2, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1]
private def past120 := past119 ++ v119
private def hist120 := v119.reverse ++ hist119
private theorem hrev120 : hist120.reverse = past120 := by simp only [hist120,List.reverse_append,List.reverse_reverse,hrev119,past120]
private theorem cert119 : certBlock hist119 row119 := by decide
private theorem f119 : Forced past119 v119 := by have e := block_sound cert119;rw [hrev119,show row119.map List.length=v119 by decide] at e;exact e
private def row120 : List (List ℕ) := [[2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1, 13], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2]]
private def v120 : List ℕ := [2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1]
private def past121 := past120 ++ v120
private def hist121 := v120.reverse ++ hist120
private theorem hrev121 : hist121.reverse = past121 := by simp only [hist121,List.reverse_append,List.reverse_reverse,hrev120,past121]
private theorem cert120 : certBlock hist120 row120 := by decide
private theorem f120 : Forced past120 v120 := by have e := block_sound cert120;rw [hrev120,show row120.map List.length=v120 by decide] at e;exact e
private def row121 : List (List ℕ) := [[], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1, 34], [], [1], [], [1, 2], [4], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3]]
private def v121 : List ℕ := [0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2]
private def past122 := past121 ++ v121
private def hist122 := v121.reverse ++ hist121
private theorem hrev122 : hist122.reverse = past122 := by simp only [hist122,List.reverse_append,List.reverse_reverse,hrev121,past122]
private theorem cert121 : certBlock hist121 row121 := by decide
private theorem f121 : Forced past121 v121 := by have e := block_sound cert121;rw [hrev121,show row121.map List.length=v121 by decide] at e;exact e
private def row122 : List (List ℕ) := [[2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1, 13], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1]]
private def v122 : List ℕ := [1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2]
private def past123 := past122 ++ v122
private def hist123 := v122.reverse ++ hist122
private theorem hrev123 : hist123.reverse = past123 := by simp only [hist123,List.reverse_append,List.reverse_reverse,hrev122,past123]
private theorem cert122 : certBlock hist122 row122 := by decide
private theorem f122 : Forced past122 v122 := by have e := block_sound cert122;rw [hrev122,show row122.map List.length=v122 by decide] at e;exact e
private def row123 : List (List ℕ) := [[], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1, 13], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], []]
private def v123 : List ℕ := [0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0]
private def past124 := past123 ++ v123
private def hist124 := v123.reverse ++ hist123
private theorem hrev124 : hist124.reverse = past124 := by simp only [hist124,List.reverse_append,List.reverse_reverse,hrev123,past124]
private theorem cert123 : certBlock hist123 row123 := by decide
private theorem f123 : Forced past123 v123 := by have e := block_sound cert123;rw [hrev123,show row123.map List.length=v123 by decide] at e;exact e
private def row124 : List (List ℕ) := [[1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2, 34, 1], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1]]
private def v124 : List ℕ := [1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1]
private def past125 := past124 ++ v124
private def hist125 := v124.reverse ++ hist124
private theorem hrev125 : hist125.reverse = past125 := by simp only [hist125,List.reverse_append,List.reverse_reverse,hrev124,past125]
private theorem cert124 : certBlock hist124 row124 := by decide
private theorem f124 : Forced past124 v124 := by have e := block_sound cert124;rw [hrev124,show row124.map List.length=v124 by decide] at e;exact e
private def row125 : List (List ℕ) := [[2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3, 31], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1, 8, 2], [], [1], [], [1, 2, 6], [], [1, 4], [], [1]]
private def v125 : List ℕ := [2, 0, 1, 0, 2, 0, 1, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1]
private def past126 := past125 ++ v125
private def hist126 := v125.reverse ++ hist125
private theorem hrev126 : hist126.reverse = past126 := by simp only [hist126,List.reverse_append,List.reverse_reverse,hrev125,past126]
private theorem cert125 : certBlock hist125 row125 := by decide
private theorem f125 : Forced past125 v125 := by have e := block_sound cert125;rw [hrev125,show row125.map List.length=v125 by decide] at e;exact e
private def row126 : List (List ℕ) := [[], [1, 2], [], [1, 4, 2], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1, 8, 2], [], [1], [], [1, 2, 6], [], [1, 4], [], [1], [26, 1], [], [1, 3], [2], [], [1]]
private def v126 : List ℕ := [0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1]
private def past127 := past126 ++ v126
private def hist127 := v126.reverse ++ hist126
private theorem hrev127 : hist127.reverse = past127 := by simp only [hist127,List.reverse_append,List.reverse_reverse,hrev126,past127]
private theorem cert126 : certBlock hist126 row126 := by decide
private theorem f126 : Forced past126 v126 := by have e := block_sound cert126;rw [hrev126,show row126.map List.length=v126 by decide] at e;exact e
private def row127 : List (List ℕ) := [[2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2, 622, 1], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1]]
private def v127 : List ℕ := [2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2]
private def past128 := past127 ++ v127
private def hist128 := v127.reverse ++ hist127
private theorem hrev128 : hist128.reverse = past128 := by simp only [hist128,List.reverse_append,List.reverse_reverse,hrev127,past128]
private theorem cert127 : certBlock hist127 row127 := by decide
private theorem f127 : Forced past127 v127 := by have e := block_sound cert127;rw [hrev127,show row127.map List.length=v127 by decide] at e;exact e
private def row128 : List (List ℕ) := [[], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1, 13], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], []]
private def v128 : List ℕ := [0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0]
private def past129 := past128 ++ v128
private def hist129 := v128.reverse ++ hist128
private theorem hrev129 : hist129.reverse = past129 := by simp only [hist129,List.reverse_append,List.reverse_reverse,hrev128,past129]
private theorem cert128 : certBlock hist128 row128 := by decide
private theorem f128 : Forced past128 v128 := by have e := block_sound cert128;rw [hrev128,show row128.map List.length=v128 by decide] at e;exact e
private def row129 : List (List ℕ) := [[1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1, 34], [], [1], [], [1, 2], [4], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2]]
private def v129 : List ℕ := [1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1]
private def past130 := past129 ++ v129
private def hist130 := v129.reverse ++ hist129
private theorem hrev130 : hist130.reverse = past130 := by simp only [hist130,List.reverse_append,List.reverse_reverse,hrev129,past130]
private theorem cert129 : certBlock hist129 row129 := by decide
private theorem f129 : Forced past129 v129 := by have e := block_sound cert129;rw [hrev129,show row129.map List.length=v129 by decide] at e;exact e
private def row130 : List (List ℕ) := [[], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1, 13], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], []]
private def v130 : List ℕ := [0, 1, 2, 0, 1, 0, 2, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0]
private def past131 := past130 ++ v130
private def hist131 := v130.reverse ++ hist130
private theorem hrev131 : hist131.reverse = past131 := by simp only [hist131,List.reverse_append,List.reverse_reverse,hrev130,past131]
private theorem cert130 : certBlock hist130 row130 := by decide
private theorem f130 : Forced past130 v130 := by have e := block_sound cert130;rw [hrev130,show row130.map List.length=v130 by decide] at e;exact e
private def row131 : List (List ℕ) := [[1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1, 13], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1]]
private def v131 : List ℕ := [1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1]
private def past132 := past131 ++ v131
private def hist132 := v131.reverse ++ hist131
private theorem hrev132 : hist132.reverse = past132 := by simp only [hist132,List.reverse_append,List.reverse_reverse,hrev131,past132]
private theorem cert131 : certBlock hist131 row131 := by decide
private theorem f131 : Forced past131 v131 := by have e := block_sound cert131;rw [hrev131,show row131.map List.length=v131 by decide] at e;exact e
private def row132 : List (List ℕ) := [[2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2, 34, 1], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1]]
private def v132 : List ℕ := [2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2]
private def past133 := past132 ++ v132
private def hist133 := v132.reverse ++ hist132
private theorem hrev133 : hist133.reverse = past133 := by simp only [hist133,List.reverse_append,List.reverse_reverse,hrev132,past133]
private theorem cert132 : certBlock hist132 row132 := by decide
private theorem f132 : Forced past132 v132 := by have e := block_sound cert132;rw [hrev132,show row132.map List.length=v132 by decide] at e;exact e
private def row133 : List (List ℕ) := [[], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3, 31], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1, 8, 2], [], [1], [], [1, 2, 6], [], [1, 4], [], [1], []]
private def v133 : List ℕ := [0, 1, 0, 2, 0, 1, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0]
private def past134 := past133 ++ v133
private def hist134 := v133.reverse ++ hist133
private theorem hrev134 : hist134.reverse = past134 := by simp only [hist134,List.reverse_append,List.reverse_reverse,hrev133,past134]
private theorem cert133 : certBlock hist133 row133 := by decide
private theorem f133 : Forced past133 v133 := by have e := block_sound cert133;rw [hrev133,show row133.map List.length=v133 by decide] at e;exact e
private def row134 : List (List ℕ) := [[1, 2], [], [1, 4, 2], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1, 8, 2], [], [1], [], [1, 2, 6], [], [1, 4], [], [1], [26, 1], [], [1, 3], [2], [], [1], [2, 1]]
private def v134 : List ℕ := [2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2]
private def past135 := past134 ++ v134
private def hist135 := v134.reverse ++ hist134
private theorem hrev135 : hist135.reverse = past135 := by simp only [hist135,List.reverse_append,List.reverse_reverse,hrev134,past135]
private theorem cert134 : certBlock hist134 row134 := by decide
private theorem f134 : Forced past134 v134 := by have e := block_sound cert134;rw [hrev134,show row134.map List.length=v134 by decide] at e;exact e
private def row135 : List (List ℕ) := [[], [1], [], [1, 2, 255], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [8, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2]]
private def v135 : List ℕ := [0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2]
private def past136 := past135 ++ v135
private def hist136 := v135.reverse ++ hist135
private theorem hrev136 : hist136.reverse = past136 := by simp only [hist136,List.reverse_append,List.reverse_reverse,hrev135,past136]
private theorem cert135 : certBlock hist135 row135 := by decide
private theorem f135 : Forced past135 v135 := by have e := block_sound cert135;rw [hrev135,show row135.map List.length=v135 by decide] at e;exact e
private def row136 : List (List ℕ) := [[], [1], [4, 1], [], [1, 3], [2, 13, 1], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], []]
private def v136 : List ℕ := [0, 1, 2, 0, 2, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0]
private def past137 := past136 ++ v136
private def hist137 := v136.reverse ++ hist136
private theorem hrev137 : hist137.reverse = past137 := by simp only [hist137,List.reverse_append,List.reverse_reverse,hrev136,past137]
private theorem cert136 : certBlock hist136 row136 := by decide
private theorem f136 : Forced past136 v136 := by have e := block_sound cert136;rw [hrev136,show row136.map List.length=v136 by decide] at e;exact e
private def row137 : List (List ℕ) := [[1], [4, 1], [], [1, 3], [2], [], [1], [2, 1, 13], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], []]
private def v137 : List ℕ := [1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0]
private def past138 := past137 ++ v137
private def hist138 := v137.reverse ++ hist137
private theorem hrev138 : hist138.reverse = past138 := by simp only [hist138,List.reverse_append,List.reverse_reverse,hrev137,past138]
private theorem cert137 : certBlock hist137 row137 := by decide
private theorem f137 : Forced past137 v137 := by have e := block_sound cert137;rw [hrev137,show row137.map List.length=v137 by decide] at e;exact e
private def row138 : List (List ℕ) := [[1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1, 34], [], [1], [], [1, 2], [4], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1]]
private def v138 : List ℕ := [2, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1]
private def past139 := past138 ++ v138
private def hist139 := v138.reverse ++ hist138
private theorem hrev139 : hist139.reverse = past139 := by simp only [hist139,List.reverse_append,List.reverse_reverse,hrev138,past139]
private theorem cert138 : certBlock hist138 row138 := by decide
private theorem f138 : Forced past138 v138 := by have e := block_sound cert138;rw [hrev138,show row138.map List.length=v138 by decide] at e;exact e
private def row139 : List (List ℕ) := [[], [1, 2], [], [1], [4, 1, 13], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1]]
private def v139 : List ℕ := [0, 2, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1]
private def past140 := past139 ++ v139
private def hist140 := v139.reverse ++ hist139
private theorem hrev140 : hist140.reverse = past140 := by simp only [hist140,List.reverse_append,List.reverse_reverse,hrev139,past140]
private theorem cert139 : certBlock hist139 row139 := by decide
private theorem f139 : Forced past139 v139 := by have e := block_sound cert139;rw [hrev139,show row139.map List.length=v139 by decide] at e;exact e
private def row140 : List (List ℕ) := [[4, 1], [], [1, 3], [2], [], [1], [2, 1, 13], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2]]
private def v140 : List ℕ := [2, 0, 2, 1, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2]
private def past141 := past140 ++ v140
private def hist141 := v140.reverse ++ hist140
private theorem hrev141 : hist141.reverse = past141 := by simp only [hist141,List.reverse_append,List.reverse_reverse,hrev140,past141]
private theorem cert140 : certBlock hist140 row140 := by decide
private theorem f140 : Forced past140 v140 := by have e := block_sound cert140;rw [hrev140,show row140.map List.length=v140 by decide] at e;exact e
private def row141 : List (List ℕ) := [[], [1], [4, 1], [], [1, 3], [2, 34, 1], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], []]
private def v141 : List ℕ := [0, 1, 2, 0, 2, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0]
private def past142 := past141 ++ v141
private def hist142 := v141.reverse ++ hist141
private theorem hrev142 : hist142.reverse = past142 := by simp only [hist142,List.reverse_append,List.reverse_reverse,hrev141,past142]
private theorem cert141 : certBlock hist141 row141 := by decide
private theorem f141 : Forced past141 v141 := by have e := block_sound cert141;rw [hrev141,show row141.map List.length=v141 by decide] at e;exact e
private def row142 : List (List ℕ) := [[1], [4, 1], [], [1, 3, 31], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1, 8, 2], [], [1], [], [1, 2, 6], [], [1, 4], [], [1], [], [1, 2], [], [1, 4, 2], [], [1]]
private def v142 : List ℕ := [1, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1]
private def past143 := past142 ++ v142
private def hist143 := v142.reverse ++ hist142
private theorem hrev143 : hist143.reverse = past143 := by simp only [hist143,List.reverse_append,List.reverse_reverse,hrev142,past143]
private theorem cert142 : certBlock hist142 row142 := by decide
private theorem f142 : Forced past142 v142 := by have e := block_sound cert142;rw [hrev142,show row142.map List.length=v142 by decide] at e;exact e
private def row143 : List (List ℕ) := [[], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1, 8, 2], [], [1], [], [1, 2, 6], [], [1, 4], [], [1], [26, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], []]
private def v143 : List ℕ := [0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0]
private def past144 := past143 ++ v143
private def hist144 := v143.reverse ++ hist143
private theorem hrev144 : hist144.reverse = past144 := by simp only [hist144,List.reverse_append,List.reverse_reverse,hrev143,past144]
private theorem cert143 : certBlock hist143 row143 := by decide
private theorem f143 : Forced past143 v143 := by have e := block_sound cert143;rw [hrev143,show row143.map List.length=v143 by decide] at e;exact e
private def row144 : List (List ℕ) := [[1], [4, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1, 13], [2, 6, 1], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1]]
private def v144 : List ℕ := [1, 2, 0, 2, 1, 0, 1, 2, 0, 2, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2]
private def past145 := past144 ++ v144
private def hist145 := v144.reverse ++ hist144
private theorem hrev145 : hist145.reverse = past145 := by simp only [hist145,List.reverse_append,List.reverse_reverse,hrev144,past145]
private theorem cert144 : certBlock hist144 row144 := by decide
private theorem f144 : Forced past144 v144 := by have e := block_sound cert144;rw [hrev144,show row144.map List.length=v144 by decide] at e;exact e
private def row145 : List (List ℕ) := [[], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1, 13], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], []]
private def v145 : List ℕ := [0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0]
private def past146 := past145 ++ v145
private def hist146 := v145.reverse ++ hist145
private theorem hrev146 : hist146.reverse = past146 := by simp only [hist146,List.reverse_append,List.reverse_reverse,hrev145,past146]
private theorem cert145 : certBlock hist145 row145 := by decide
private theorem f145 : Forced past145 v145 := by have e := block_sound cert145;rw [hrev145,show row145.map List.length=v145 by decide] at e;exact e
private def row146 : List (List ℕ) := [[1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1, 34], [], [1], [], [1, 2], [4], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2]]
private def v146 : List ℕ := [1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1]
private def past147 := past146 ++ v146
private def hist147 := v146.reverse ++ hist146
private theorem hrev147 : hist147.reverse = past147 := by simp only [hist147,List.reverse_append,List.reverse_reverse,hrev146,past147]
private theorem cert146 : certBlock hist146 row146 := by decide
private theorem f146 : Forced past146 v146 := by have e := block_sound cert146;rw [hrev146,show row146.map List.length=v146 by decide] at e;exact e
private def row147 : List (List ℕ) := [[], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1, 13], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], []]
private def v147 : List ℕ := [0, 1, 2, 0, 1, 0, 2, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0]
private def past148 := past147 ++ v147
private def hist148 := v147.reverse ++ hist147
private theorem hrev148 : hist148.reverse = past148 := by simp only [hist148,List.reverse_append,List.reverse_reverse,hrev147,past148]
private theorem cert147 : certBlock hist147 row147 := by decide
private theorem f147 : Forced past147 v147 := by have e := block_sound cert147;rw [hrev147,show row147.map List.length=v147 by decide] at e;exact e
private def row148 : List (List ℕ) := [[1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1, 13], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1]]
private def v148 : List ℕ := [1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1]
private def past149 := past148 ++ v148
private def hist149 := v148.reverse ++ hist148
private theorem hrev149 : hist149.reverse = past149 := by simp only [hist149,List.reverse_append,List.reverse_reverse,hrev148,past149]
private theorem cert148 : certBlock hist148 row148 := by decide
private theorem f148 : Forced past148 v148 := by have e := block_sound cert148;rw [hrev148,show row148.map List.length=v148 by decide] at e;exact e
private def row149 : List (List ℕ) := [[2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2, 34, 1], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1]]
private def v149 : List ℕ := [2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2]
private def past150 := past149 ++ v149
private def hist150 := v149.reverse ++ hist149
private theorem hrev150 : hist150.reverse = past150 := by simp only [hist150,List.reverse_append,List.reverse_reverse,hrev149,past150]
private theorem cert149 : certBlock hist149 row149 := by decide
private theorem f149 : Forced past149 v149 := by have e := block_sound cert149;rw [hrev149,show row149.map List.length=v149 by decide] at e;exact e
private def row150 : List (List ℕ) := [[], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3, 31], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1, 8, 2], [], [1], [], [1, 2, 6], [], [1, 4], [], [1], []]
private def v150 : List ℕ := [0, 1, 0, 2, 0, 1, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0]
private def past151 := past150 ++ v150
private def hist151 := v150.reverse ++ hist150
private theorem hrev151 : hist151.reverse = past151 := by simp only [hist151,List.reverse_append,List.reverse_reverse,hrev150,past151]
private theorem cert150 : certBlock hist150 row150 := by decide
private theorem f150 : Forced past150 v150 := by have e := block_sound cert150;rw [hrev150,show row150.map List.length=v150 by decide] at e;exact e
private def row151 : List (List ℕ) := [[1, 2], [], [1, 4, 2], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1, 8, 2], [], [1], [], [1, 2, 6], [], [1, 4], [], [1], [26, 1], [], [1, 3], [2], [], [1], [2, 1]]
private def v151 : List ℕ := [2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2]
private def past152 := past151 ++ v151
private def hist152 := v151.reverse ++ hist151
private theorem hrev152 : hist152.reverse = past152 := by simp only [hist152,List.reverse_append,List.reverse_reverse,hrev151,past152]
private theorem cert151 : certBlock hist151 row151 := by decide
private theorem f151 : Forced past151 v151 := by have e := block_sound cert151;rw [hrev151,show row151.map List.length=v151 by decide] at e;exact e
private def row152 : List (List ℕ) := [[], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2, 261, 1], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], []]
private def v152 : List ℕ := [0, 1, 0, 2, 0, 1, 2, 0, 2, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0]
private def past153 := past152 ++ v152
private def hist153 := v152.reverse ++ hist152
private theorem hrev153 : hist153.reverse = past153 := by simp only [hist153,List.reverse_append,List.reverse_reverse,hrev152,past153]
private theorem cert152 : certBlock hist152 row152 := by decide
private theorem f152 : Forced past152 v152 := by have e := block_sound cert152;rw [hrev152,show row152.map List.length=v152 by decide] at e;exact e
private def row153 : List (List ℕ) := [[1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1, 13], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1]]
private def v153 : List ℕ := [1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1]
private def past154 := past153 ++ v153
private def hist154 := v153.reverse ++ hist153
private theorem hrev154 : hist154.reverse = past154 := by simp only [hist154,List.reverse_append,List.reverse_reverse,hrev153,past154]
private theorem cert153 : certBlock hist153 row153 := by decide
private theorem f153 : Forced past153 v153 := by have e := block_sound cert153;rw [hrev153,show row153.map List.length=v153 by decide] at e;exact e
private def row154 : List (List ℕ) := [[2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1, 34], [], [1], [], [1, 2], [4], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], []]
private def v154 : List ℕ := [2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0]
private def past155 := past154 ++ v154
private def hist155 := v154.reverse ++ hist154
private theorem hrev155 : hist155.reverse = past155 := by simp only [hist155,List.reverse_append,List.reverse_reverse,hrev154,past155]
private theorem cert154 : certBlock hist154 row154 := by decide
private theorem f154 : Forced past154 v154 := by have e := block_sound cert154;rw [hrev154,show row154.map List.length=v154 by decide] at e;exact e
private def row155 : List (List ℕ) := [[1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1, 13], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1]]
private def v155 : List ℕ := [1, 2, 0, 1, 0, 2, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1]
private def past156 := past155 ++ v155
private def hist156 := v155.reverse ++ hist155
private theorem hrev156 : hist156.reverse = past156 := by simp only [hist156,List.reverse_append,List.reverse_reverse,hrev155,past156]
private theorem cert155 : certBlock hist155 row155 := by decide
private theorem f155 : Forced past155 v155 := by have e := block_sound cert155;rw [hrev155,show row155.map List.length=v155 by decide] at e;exact e
private def row156 : List (List ℕ) := [[], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1, 13], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1]]
private def v156 : List ℕ := [0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2]
private def past157 := past156 ++ v156
private def hist157 := v156.reverse ++ hist156
private theorem hrev157 : hist157.reverse = past157 := by simp only [hist157,List.reverse_append,List.reverse_reverse,hrev156,past157]
private theorem cert156 : certBlock hist156 row156 := by decide
private theorem f156 : Forced past156 v156 := by have e := block_sound cert156;rw [hrev156,show row156.map List.length=v156 by decide] at e;exact e
private def row157 : List (List ℕ) := [[], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2, 34, 1], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], []]
private def v157 : List ℕ := [0, 1, 0, 2, 0, 1, 2, 0, 2, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0]
private def past158 := past157 ++ v157
private def hist158 := v157.reverse ++ hist157
private theorem hrev158 : hist158.reverse = past158 := by simp only [hist158,List.reverse_append,List.reverse_reverse,hrev157,past158]
private theorem cert157 : certBlock hist157 row157 := by decide
private theorem f157 : Forced past157 v157 := by have e := block_sound cert157;rw [hrev157,show row157.map List.length=v157 by decide] at e;exact e
private def row158 : List (List ℕ) := [[1], [], [1, 2], [], [1], [4, 1], [], [1, 3, 31], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1, 8, 2], [], [1], [], [1, 2, 6], [], [1, 4], [], [1], [], [1, 2]]
private def v158 : List ℕ := [1, 0, 2, 0, 1, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2]
private def past159 := past158 ++ v158
private def hist159 := v158.reverse ++ hist158
private theorem hrev159 : hist159.reverse = past159 := by simp only [hist159,List.reverse_append,List.reverse_reverse,hrev158,past159]
private theorem cert158 : certBlock hist158 row158 := by decide
private theorem f158 : Forced past158 v158 := by have e := block_sound cert158;rw [hrev158,show row158.map List.length=v158 by decide] at e;exact e
private def row159 : List (List ℕ) := [[], [1, 4, 2], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1, 8, 2], [], [1], [], [1, 2, 6], [], [1, 4], [], [1], [26, 1], [], [1, 3], [2], [], [1], [2, 1], []]
private def v159 : List ℕ := [0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0]
private def past160 := past159 ++ v159
private def hist160 := v159.reverse ++ hist159
private theorem hrev160 : hist160.reverse = past160 := by simp only [hist160,List.reverse_append,List.reverse_reverse,hrev159,past160]
private theorem cert159 : certBlock hist159 row159 := by decide
private theorem f159 : Forced past159 v159 := by have e := block_sound cert159;rw [hrev159,show row159.map List.length=v159 by decide] at e;exact e
private def row160 : List (List ℕ) := [[1], [], [1, 2, 255], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [8, 1, 2320], [], [1, 3], [], [1], [], [1, 2], [], [1, 4, 2], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1]]
private def v160 : List ℕ := [1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1]
private def past161 := past160 ++ v160
private def hist161 := v160.reverse ++ hist160
private theorem hrev161 : hist161.reverse = past161 := by simp only [hist161,List.reverse_append,List.reverse_reverse,hrev160,past161]
private theorem cert160 : certBlock hist160 row160 := by decide
private theorem f160 : Forced past160 v160 := by have e := block_sound cert160;rw [hrev160,show row160.map List.length=v160 by decide] at e;exact e
private def row161 : List (List ℕ) := [[], [1, 2], [], [1, 8, 2], [], [1], [], [1, 2, 6], [], [1, 4], [], [1], [], [1, 2], [], [1, 4, 2], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1, 8, 2], [], [1]]
private def v161 : List ℕ := [0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1]
private def past162 := past161 ++ v161
private def hist162 := v161.reverse ++ hist161
private theorem hrev162 : hist162.reverse = past162 := by simp only [hist162,List.reverse_append,List.reverse_reverse,hrev161,past162]
private theorem cert161 : certBlock hist161 row161 := by decide
private theorem f161 : Forced past161 v161 := by have e := block_sound cert161;rw [hrev161,show row161.map List.length=v161 by decide] at e;exact e
private def row162 : List (List ℕ) := [[26, 1]]
private def v162 : List ℕ := [2]
private def past163 := past162 ++ v162
private def hist163 := v162.reverse ++ hist162
private theorem hrev163 : hist163.reverse = past163 := by simp only [hist163,List.reverse_append,List.reverse_reverse,hrev162,past163]
private theorem cert162 : certBlock hist162 row162 := by decide
private theorem f162 : Forced past162 v162 := by have e := block_sound cert162;rw [hrev162,show row162.map List.length=v162 by decide] at e;exact e
private def tail163 : List ℕ := []
private theorem forced163 : Forced past163 tail163 := trivial
private def tail162 := v162 ++ tail163
private theorem forced162 : Forced past162 tail162 := force_cat.mpr ⟨f162,forced163⟩
private def tail161 := v161 ++ tail162
private theorem forced161 : Forced past161 tail161 := force_cat.mpr ⟨f161,forced162⟩
private def tail160 := v160 ++ tail161
private theorem forced160 : Forced past160 tail160 := force_cat.mpr ⟨f160,forced161⟩
private def tail159 := v159 ++ tail160
private theorem forced159 : Forced past159 tail159 := force_cat.mpr ⟨f159,forced160⟩
private def tail158 := v158 ++ tail159
private theorem forced158 : Forced past158 tail158 := force_cat.mpr ⟨f158,forced159⟩
private def tail157 := v157 ++ tail158
private theorem forced157 : Forced past157 tail157 := force_cat.mpr ⟨f157,forced158⟩
private def tail156 := v156 ++ tail157
private theorem forced156 : Forced past156 tail156 := force_cat.mpr ⟨f156,forced157⟩
private def tail155 := v155 ++ tail156
private theorem forced155 : Forced past155 tail155 := force_cat.mpr ⟨f155,forced156⟩
private def tail154 := v154 ++ tail155
private theorem forced154 : Forced past154 tail154 := force_cat.mpr ⟨f154,forced155⟩
private def tail153 := v153 ++ tail154
private theorem forced153 : Forced past153 tail153 := force_cat.mpr ⟨f153,forced154⟩
private def tail152 := v152 ++ tail153
private theorem forced152 : Forced past152 tail152 := force_cat.mpr ⟨f152,forced153⟩
private def tail151 := v151 ++ tail152
private theorem forced151 : Forced past151 tail151 := force_cat.mpr ⟨f151,forced152⟩
private def tail150 := v150 ++ tail151
private theorem forced150 : Forced past150 tail150 := force_cat.mpr ⟨f150,forced151⟩
private def tail149 := v149 ++ tail150
private theorem forced149 : Forced past149 tail149 := force_cat.mpr ⟨f149,forced150⟩
private def tail148 := v148 ++ tail149
private theorem forced148 : Forced past148 tail148 := force_cat.mpr ⟨f148,forced149⟩
private def tail147 := v147 ++ tail148
private theorem forced147 : Forced past147 tail147 := force_cat.mpr ⟨f147,forced148⟩
private def tail146 := v146 ++ tail147
private theorem forced146 : Forced past146 tail146 := force_cat.mpr ⟨f146,forced147⟩
private def tail145 := v145 ++ tail146
private theorem forced145 : Forced past145 tail145 := force_cat.mpr ⟨f145,forced146⟩
private def tail144 := v144 ++ tail145
private theorem forced144 : Forced past144 tail144 := force_cat.mpr ⟨f144,forced145⟩
private def tail143 := v143 ++ tail144
private theorem forced143 : Forced past143 tail143 := force_cat.mpr ⟨f143,forced144⟩
private def tail142 := v142 ++ tail143
private theorem forced142 : Forced past142 tail142 := force_cat.mpr ⟨f142,forced143⟩
private def tail141 := v141 ++ tail142
private theorem forced141 : Forced past141 tail141 := force_cat.mpr ⟨f141,forced142⟩
private def tail140 := v140 ++ tail141
private theorem forced140 : Forced past140 tail140 := force_cat.mpr ⟨f140,forced141⟩
private def tail139 := v139 ++ tail140
private theorem forced139 : Forced past139 tail139 := force_cat.mpr ⟨f139,forced140⟩
private def tail138 := v138 ++ tail139
private theorem forced138 : Forced past138 tail138 := force_cat.mpr ⟨f138,forced139⟩
private def tail137 := v137 ++ tail138
private theorem forced137 : Forced past137 tail137 := force_cat.mpr ⟨f137,forced138⟩
private def tail136 := v136 ++ tail137
private theorem forced136 : Forced past136 tail136 := force_cat.mpr ⟨f136,forced137⟩
private def tail135 := v135 ++ tail136
private theorem forced135 : Forced past135 tail135 := force_cat.mpr ⟨f135,forced136⟩
private def tail134 := v134 ++ tail135
private theorem forced134 : Forced past134 tail134 := force_cat.mpr ⟨f134,forced135⟩
private def tail133 := v133 ++ tail134
private theorem forced133 : Forced past133 tail133 := force_cat.mpr ⟨f133,forced134⟩
private def tail132 := v132 ++ tail133
private theorem forced132 : Forced past132 tail132 := force_cat.mpr ⟨f132,forced133⟩
private def tail131 := v131 ++ tail132
private theorem forced131 : Forced past131 tail131 := force_cat.mpr ⟨f131,forced132⟩
private def tail130 := v130 ++ tail131
private theorem forced130 : Forced past130 tail130 := force_cat.mpr ⟨f130,forced131⟩
private def tail129 := v129 ++ tail130
private theorem forced129 : Forced past129 tail129 := force_cat.mpr ⟨f129,forced130⟩
private def tail128 := v128 ++ tail129
private theorem forced128 : Forced past128 tail128 := force_cat.mpr ⟨f128,forced129⟩
private def tail127 := v127 ++ tail128
private theorem forced127 : Forced past127 tail127 := force_cat.mpr ⟨f127,forced128⟩
private def tail126 := v126 ++ tail127
private theorem forced126 : Forced past126 tail126 := force_cat.mpr ⟨f126,forced127⟩
private def tail125 := v125 ++ tail126
private theorem forced125 : Forced past125 tail125 := force_cat.mpr ⟨f125,forced126⟩
private def tail124 := v124 ++ tail125
private theorem forced124 : Forced past124 tail124 := force_cat.mpr ⟨f124,forced125⟩
private def tail123 := v123 ++ tail124
private theorem forced123 : Forced past123 tail123 := force_cat.mpr ⟨f123,forced124⟩
private def tail122 := v122 ++ tail123
private theorem forced122 : Forced past122 tail122 := force_cat.mpr ⟨f122,forced123⟩
private def tail121 := v121 ++ tail122
private theorem forced121 : Forced past121 tail121 := force_cat.mpr ⟨f121,forced122⟩
private def tail120 := v120 ++ tail121
private theorem forced120 : Forced past120 tail120 := force_cat.mpr ⟨f120,forced121⟩
private def tail119 := v119 ++ tail120
private theorem forced119 : Forced past119 tail119 := force_cat.mpr ⟨f119,forced120⟩
private def tail118 := v118 ++ tail119
private theorem forced118 : Forced past118 tail118 := force_cat.mpr ⟨f118,forced119⟩
private def tail117 := v117 ++ tail118
private theorem forced117 : Forced past117 tail117 := force_cat.mpr ⟨f117,forced118⟩
private def tail116 := v116 ++ tail117
private theorem forced116 : Forced past116 tail116 := force_cat.mpr ⟨f116,forced117⟩
private def tail115 := v115 ++ tail116
private theorem forced115 : Forced past115 tail115 := force_cat.mpr ⟨f115,forced116⟩
private def tail114 := v114 ++ tail115
private theorem forced114 : Forced past114 tail114 := force_cat.mpr ⟨f114,forced115⟩
private def tail113 := v113 ++ tail114
private theorem forced113 : Forced past113 tail113 := force_cat.mpr ⟨f113,forced114⟩
private def tail112 := v112 ++ tail113
private theorem forced112 : Forced past112 tail112 := force_cat.mpr ⟨f112,forced113⟩
private def tail111 := v111 ++ tail112
private theorem forced111 : Forced past111 tail111 := force_cat.mpr ⟨f111,forced112⟩
private def tail110 := v110 ++ tail111
private theorem forced110 : Forced past110 tail110 := force_cat.mpr ⟨f110,forced111⟩
private def tail109 := v109 ++ tail110
private theorem forced109 : Forced past109 tail109 := force_cat.mpr ⟨f109,forced110⟩
private def tail108 := v108 ++ tail109
private theorem forced108 : Forced past108 tail108 := force_cat.mpr ⟨f108,forced109⟩
private def tail107 := v107 ++ tail108
private theorem forced107 : Forced past107 tail107 := force_cat.mpr ⟨f107,forced108⟩
private def tail106 := v106 ++ tail107
private theorem forced106 : Forced past106 tail106 := force_cat.mpr ⟨f106,forced107⟩
private def tail105 := v105 ++ tail106
private theorem forced105 : Forced past105 tail105 := force_cat.mpr ⟨f105,forced106⟩
private def tail104 := v104 ++ tail105
private theorem forced104 : Forced past104 tail104 := force_cat.mpr ⟨f104,forced105⟩
private def tail103 := v103 ++ tail104
private theorem forced103 : Forced past103 tail103 := force_cat.mpr ⟨f103,forced104⟩
private def tail102 := v102 ++ tail103
private theorem forced102 : Forced past102 tail102 := force_cat.mpr ⟨f102,forced103⟩
private def tail101 := v101 ++ tail102
private theorem forced101 : Forced past101 tail101 := force_cat.mpr ⟨f101,forced102⟩
private def tail100 := v100 ++ tail101
private theorem forced100 : Forced past100 tail100 := force_cat.mpr ⟨f100,forced101⟩
private def tail99 := v99 ++ tail100
private theorem forced99 : Forced past99 tail99 := force_cat.mpr ⟨f99,forced100⟩
private def tail98 := v98 ++ tail99
private theorem forced98 : Forced past98 tail98 := force_cat.mpr ⟨f98,forced99⟩
private def tail97 := v97 ++ tail98
private theorem forced97 : Forced past97 tail97 := force_cat.mpr ⟨f97,forced98⟩
private def tail96 := v96 ++ tail97
private theorem forced96 : Forced past96 tail96 := force_cat.mpr ⟨f96,forced97⟩
private def tail95 := v95 ++ tail96
private theorem forced95 : Forced past95 tail95 := force_cat.mpr ⟨f95,forced96⟩
private def tail94 := v94 ++ tail95
private theorem forced94 : Forced past94 tail94 := force_cat.mpr ⟨f94,forced95⟩
private def tail93 := v93 ++ tail94
private theorem forced93 : Forced past93 tail93 := force_cat.mpr ⟨f93,forced94⟩
private def tail92 := v92 ++ tail93
private theorem forced92 : Forced past92 tail92 := force_cat.mpr ⟨f92,forced93⟩
private def tail91 := v91 ++ tail92
private theorem forced91 : Forced past91 tail91 := force_cat.mpr ⟨f91,forced92⟩
private def tail90 := v90 ++ tail91
private theorem forced90 : Forced past90 tail90 := force_cat.mpr ⟨f90,forced91⟩
private def tail89 := v89 ++ tail90
private theorem forced89 : Forced past89 tail89 := force_cat.mpr ⟨f89,forced90⟩
private def tail88 := v88 ++ tail89
private theorem forced88 : Forced past88 tail88 := force_cat.mpr ⟨f88,forced89⟩
private def tail87 := v87 ++ tail88
private theorem forced87 : Forced past87 tail87 := force_cat.mpr ⟨f87,forced88⟩
private def tail86 := v86 ++ tail87
private theorem forced86 : Forced past86 tail86 := force_cat.mpr ⟨f86,forced87⟩
private def tail85 := v85 ++ tail86
private theorem forced85 : Forced past85 tail85 := force_cat.mpr ⟨f85,forced86⟩
private def tail84 := v84 ++ tail85
private theorem forced84 : Forced past84 tail84 := force_cat.mpr ⟨f84,forced85⟩
private def tail83 := v83 ++ tail84
private theorem forced83 : Forced past83 tail83 := force_cat.mpr ⟨f83,forced84⟩
private def tail82 := v82 ++ tail83
private theorem forced82 : Forced past82 tail82 := force_cat.mpr ⟨f82,forced83⟩
private def tail81 := v81 ++ tail82
private theorem forced81 : Forced past81 tail81 := force_cat.mpr ⟨f81,forced82⟩
private def tail80 := v80 ++ tail81
private theorem forced80 : Forced past80 tail80 := force_cat.mpr ⟨f80,forced81⟩
private def tail79 := v79 ++ tail80
private theorem forced79 : Forced past79 tail79 := force_cat.mpr ⟨f79,forced80⟩
private def tail78 := v78 ++ tail79
private theorem forced78 : Forced past78 tail78 := force_cat.mpr ⟨f78,forced79⟩
private def tail77 := v77 ++ tail78
private theorem forced77 : Forced past77 tail77 := force_cat.mpr ⟨f77,forced78⟩
private def tail76 := v76 ++ tail77
private theorem forced76 : Forced past76 tail76 := force_cat.mpr ⟨f76,forced77⟩
private def tail75 := v75 ++ tail76
private theorem forced75 : Forced past75 tail75 := force_cat.mpr ⟨f75,forced76⟩
private def tail74 := v74 ++ tail75
private theorem forced74 : Forced past74 tail74 := force_cat.mpr ⟨f74,forced75⟩
private def tail73 := v73 ++ tail74
private theorem forced73 : Forced past73 tail73 := force_cat.mpr ⟨f73,forced74⟩
private def tail72 := v72 ++ tail73
private theorem forced72 : Forced past72 tail72 := force_cat.mpr ⟨f72,forced73⟩
private def tail71 := v71 ++ tail72
private theorem forced71 : Forced past71 tail71 := force_cat.mpr ⟨f71,forced72⟩
private def tail70 := v70 ++ tail71
private theorem forced70 : Forced past70 tail70 := force_cat.mpr ⟨f70,forced71⟩
private def tail69 := v69 ++ tail70
private theorem forced69 : Forced past69 tail69 := force_cat.mpr ⟨f69,forced70⟩
private def tail68 := v68 ++ tail69
private theorem forced68 : Forced past68 tail68 := force_cat.mpr ⟨f68,forced69⟩
private def tail67 := v67 ++ tail68
private theorem forced67 : Forced past67 tail67 := force_cat.mpr ⟨f67,forced68⟩
private def tail66 := v66 ++ tail67
private theorem forced66 : Forced past66 tail66 := force_cat.mpr ⟨f66,forced67⟩
private def tail65 := v65 ++ tail66
private theorem forced65 : Forced past65 tail65 := force_cat.mpr ⟨f65,forced66⟩
private def tail64 := v64 ++ tail65
private theorem forced64 : Forced past64 tail64 := force_cat.mpr ⟨f64,forced65⟩
private def tail63 := v63 ++ tail64
private theorem forced63 : Forced past63 tail63 := force_cat.mpr ⟨f63,forced64⟩
private def tail62 := v62 ++ tail63
private theorem forced62 : Forced past62 tail62 := force_cat.mpr ⟨f62,forced63⟩
private def tail61 := v61 ++ tail62
private theorem forced61 : Forced past61 tail61 := force_cat.mpr ⟨f61,forced62⟩
private def tail60 := v60 ++ tail61
private theorem forced60 : Forced past60 tail60 := force_cat.mpr ⟨f60,forced61⟩
private def tail59 := v59 ++ tail60
private theorem forced59 : Forced past59 tail59 := force_cat.mpr ⟨f59,forced60⟩
private def tail58 := v58 ++ tail59
private theorem forced58 : Forced past58 tail58 := force_cat.mpr ⟨f58,forced59⟩
private def tail57 := v57 ++ tail58
private theorem forced57 : Forced past57 tail57 := force_cat.mpr ⟨f57,forced58⟩
private def tail56 := v56 ++ tail57
private theorem forced56 : Forced past56 tail56 := force_cat.mpr ⟨f56,forced57⟩
private def tail55 := v55 ++ tail56
private theorem forced55 : Forced past55 tail55 := force_cat.mpr ⟨f55,forced56⟩
private def tail54 := v54 ++ tail55
private theorem forced54 : Forced past54 tail54 := force_cat.mpr ⟨f54,forced55⟩
private def tail53 := v53 ++ tail54
private theorem forced53 : Forced past53 tail53 := force_cat.mpr ⟨f53,forced54⟩
private def tail52 := v52 ++ tail53
private theorem forced52 : Forced past52 tail52 := force_cat.mpr ⟨f52,forced53⟩
private def tail51 := v51 ++ tail52
private theorem forced51 : Forced past51 tail51 := force_cat.mpr ⟨f51,forced52⟩
private def tail50 := v50 ++ tail51
private theorem forced50 : Forced past50 tail50 := force_cat.mpr ⟨f50,forced51⟩
private def tail49 := v49 ++ tail50
private theorem forced49 : Forced past49 tail49 := force_cat.mpr ⟨f49,forced50⟩
private def tail48 := v48 ++ tail49
private theorem forced48 : Forced past48 tail48 := force_cat.mpr ⟨f48,forced49⟩
private def tail47 := v47 ++ tail48
private theorem forced47 : Forced past47 tail47 := force_cat.mpr ⟨f47,forced48⟩
private def tail46 := v46 ++ tail47
private theorem forced46 : Forced past46 tail46 := force_cat.mpr ⟨f46,forced47⟩
private def tail45 := v45 ++ tail46
private theorem forced45 : Forced past45 tail45 := force_cat.mpr ⟨f45,forced46⟩
private def tail44 := v44 ++ tail45
private theorem forced44 : Forced past44 tail44 := force_cat.mpr ⟨f44,forced45⟩
private def tail43 := v43 ++ tail44
private theorem forced43 : Forced past43 tail43 := force_cat.mpr ⟨f43,forced44⟩
private def tail42 := v42 ++ tail43
private theorem forced42 : Forced past42 tail42 := force_cat.mpr ⟨f42,forced43⟩
private def tail41 := v41 ++ tail42
private theorem forced41 : Forced past41 tail41 := force_cat.mpr ⟨f41,forced42⟩
private def tail40 := v40 ++ tail41
private theorem forced40 : Forced past40 tail40 := force_cat.mpr ⟨f40,forced41⟩
private def tail39 := v39 ++ tail40
private theorem forced39 : Forced past39 tail39 := force_cat.mpr ⟨f39,forced40⟩
private def tail38 := v38 ++ tail39
private theorem forced38 : Forced past38 tail38 := force_cat.mpr ⟨f38,forced39⟩
private def tail37 := v37 ++ tail38
private theorem forced37 : Forced past37 tail37 := force_cat.mpr ⟨f37,forced38⟩
private def tail36 := v36 ++ tail37
private theorem forced36 : Forced past36 tail36 := force_cat.mpr ⟨f36,forced37⟩
private def tail35 := v35 ++ tail36
private theorem forced35 : Forced past35 tail35 := force_cat.mpr ⟨f35,forced36⟩
private def tail34 := v34 ++ tail35
private theorem forced34 : Forced past34 tail34 := force_cat.mpr ⟨f34,forced35⟩
private def tail33 := v33 ++ tail34
private theorem forced33 : Forced past33 tail33 := force_cat.mpr ⟨f33,forced34⟩
private def tail32 := v32 ++ tail33
private theorem forced32 : Forced past32 tail32 := force_cat.mpr ⟨f32,forced33⟩
private def tail31 := v31 ++ tail32
private theorem forced31 : Forced past31 tail31 := force_cat.mpr ⟨f31,forced32⟩
private def tail30 := v30 ++ tail31
private theorem forced30 : Forced past30 tail30 := force_cat.mpr ⟨f30,forced31⟩
private def tail29 := v29 ++ tail30
private theorem forced29 : Forced past29 tail29 := force_cat.mpr ⟨f29,forced30⟩
private def tail28 := v28 ++ tail29
private theorem forced28 : Forced past28 tail28 := force_cat.mpr ⟨f28,forced29⟩
private def tail27 := v27 ++ tail28
private theorem forced27 : Forced past27 tail27 := force_cat.mpr ⟨f27,forced28⟩
private def tail26 := v26 ++ tail27
private theorem forced26 : Forced past26 tail26 := force_cat.mpr ⟨f26,forced27⟩
private def tail25 := v25 ++ tail26
private theorem forced25 : Forced past25 tail25 := force_cat.mpr ⟨f25,forced26⟩
private def tail24 := v24 ++ tail25
private theorem forced24 : Forced past24 tail24 := force_cat.mpr ⟨f24,forced25⟩
private def tail23 := v23 ++ tail24
private theorem forced23 : Forced past23 tail23 := force_cat.mpr ⟨f23,forced24⟩
private def tail22 := v22 ++ tail23
private theorem forced22 : Forced past22 tail22 := force_cat.mpr ⟨f22,forced23⟩
private def tail21 := v21 ++ tail22
private theorem forced21 : Forced past21 tail21 := force_cat.mpr ⟨f21,forced22⟩
private def tail20 := v20 ++ tail21
private theorem forced20 : Forced past20 tail20 := force_cat.mpr ⟨f20,forced21⟩
private def tail19 := v19 ++ tail20
private theorem forced19 : Forced past19 tail19 := force_cat.mpr ⟨f19,forced20⟩
private def tail18 := v18 ++ tail19
private theorem forced18 : Forced past18 tail18 := force_cat.mpr ⟨f18,forced19⟩
private def tail17 := v17 ++ tail18
private theorem forced17 : Forced past17 tail17 := force_cat.mpr ⟨f17,forced18⟩
private def tail16 := v16 ++ tail17
private theorem forced16 : Forced past16 tail16 := force_cat.mpr ⟨f16,forced17⟩
private def tail15 := v15 ++ tail16
private theorem forced15 : Forced past15 tail15 := force_cat.mpr ⟨f15,forced16⟩
private def tail14 := v14 ++ tail15
private theorem forced14 : Forced past14 tail14 := force_cat.mpr ⟨f14,forced15⟩
private def tail13 := v13 ++ tail14
private theorem forced13 : Forced past13 tail13 := force_cat.mpr ⟨f13,forced14⟩
private def tail12 := v12 ++ tail13
private theorem forced12 : Forced past12 tail12 := force_cat.mpr ⟨f12,forced13⟩
private def tail11 := v11 ++ tail12
private theorem forced11 : Forced past11 tail11 := force_cat.mpr ⟨f11,forced12⟩
private def tail10 := v10 ++ tail11
private theorem forced10 : Forced past10 tail10 := force_cat.mpr ⟨f10,forced11⟩
private def tail9 := v9 ++ tail10
private theorem forced9 : Forced past9 tail9 := force_cat.mpr ⟨f9,forced10⟩
private def tail8 := v8 ++ tail9
private theorem forced8 : Forced past8 tail8 := force_cat.mpr ⟨f8,forced9⟩
private def tail7 := v7 ++ tail8
private theorem forced7 : Forced past7 tail7 := force_cat.mpr ⟨f7,forced8⟩
private def tail6 := v6 ++ tail7
private theorem forced6 : Forced past6 tail6 := force_cat.mpr ⟨f6,forced7⟩
private def tail5 := v5 ++ tail6
private theorem forced5 : Forced past5 tail5 := force_cat.mpr ⟨f5,forced6⟩
private def tail4 := v4 ++ tail5
private theorem forced4 : Forced past4 tail4 := force_cat.mpr ⟨f4,forced5⟩
private def tail3 := v3 ++ tail4
private theorem forced3 : Forced past3 tail3 := force_cat.mpr ⟨f3,forced4⟩
private def tail2 := v2 ++ tail3
private theorem forced2 : Forced past2 tail2 := force_cat.mpr ⟨f2,forced3⟩
private def tail1 := v1 ++ tail2
private theorem forced1 : Forced past1 tail1 := force_cat.mpr ⟨f1,forced2⟩
private def tail0 := v0 ++ tail1
private theorem forced0 : Forced past0 tail0 := force_cat.mpr ⟨f0,forced1⟩
private theorem seedStart : Forced [1] (Y.drop 1 ++ (gHead++[2])) := by rw [show Y.drop 1 ++ (gHead++[2]) = tail0 by rfl];exact forced0
#print axioms seedStart
end OMA.S_oeis_a356677
