import UnitedLeft
namespace OMA.S_oeis_a356677
open private Z B big gHead certBlock block_sound Forced force_cat from UnitedLeft
set_option maxHeartbeats 4000000
set_option maxRecDepth 64000
private def pr1 : List ℕ := [0, 1, 0, 2, 0, 3, 0, 1, 2]
private def hr1 : List ℕ := [2, 1, 0, 3, 0, 2, 0, 1, 0]
private theorem eq1 : hr1.reverse=pr1 := rfl
private def past0 := pr1
private def hist0 := hr1
private theorem hrev0 : hist0.reverse=past0 := eq1
private def row0 : List (List ℕ) := [[], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2, 13, 1], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], []]
private def v0 : List ℕ := [0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0]
private def past1 := past0 ++ v0
private def hist1 := v0.reverse ++ hist0
private theorem hrev1 : hist1.reverse = past1 := by simp only [hist1,List.reverse_append,List.reverse_reverse,hrev0,past1]
private theorem cert0 : certBlock hist0 row0 := by decide
private theorem f0 : Forced past0 v0 := by have e := block_sound cert0;rw [hrev0,show row0.map List.length=v0 by decide] at e;exact e
private def row1 : List (List ℕ) := [[1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1, 13], [], [1], [], [1, 2], [], [1], []]
private def v1 : List ℕ := [1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0]
private def past2 := past1 ++ v1
private def hist2 := v1.reverse ++ hist1
private theorem hrev2 : hist2.reverse = past2 := by simp only [hist2,List.reverse_append,List.reverse_reverse,hrev1,past2]
private theorem cert1 : certBlock hist1 row1 := by decide
private theorem f1 : Forced past1 v1 := by have e := block_sound cert1;rw [hrev1,show row1.map List.length=v1 by decide] at e;exact e
private def row2 : List (List ℕ) := [[1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1, 34], [], [1], [], [1, 2], [4], []]
private def v2 : List ℕ := [3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0]
private def past3 := past2 ++ v2
private def hist3 := v2.reverse ++ hist2
private theorem hrev3 : hist3.reverse = past3 := by simp only [hist3,List.reverse_append,List.reverse_reverse,hrev2,past3]
private theorem cert2 : certBlock hist2 row2 := by decide
private theorem f2 : Forced past2 v2 := by have e := block_sound cert2;rw [hrev2,show row2.map List.length=v2 by decide] at e;exact e
private def row3 : List (List ℕ) := [[1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1, 13], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1]]
private def v3 : List ℕ := [1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1]
private def past4 := past3 ++ v3
private def hist4 := v3.reverse ++ hist3
private theorem hrev4 : hist4.reverse = past4 := by simp only [hist4,List.reverse_append,List.reverse_reverse,hrev3,past4]
private theorem cert3 : certBlock hist3 row3 := by decide
private theorem f3 : Forced past3 v3 := by have e := block_sound cert3;rw [hrev3,show row3.map List.length=v3 by decide] at e;exact e
private def row4 : List (List ℕ) := [[], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1, 13], [], [1], [], [1, 2], [], [1], [], [1, 2, 4]]
private def v4 : List ℕ := [0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3]
private def past5 := past4 ++ v4
private def hist5 := v4.reverse ++ hist4
private theorem hrev5 : hist5.reverse = past5 := by simp only [hist5,List.reverse_append,List.reverse_reverse,hrev4,past5]
private theorem cert4 : certBlock hist4 row4 := by decide
private theorem f4 : Forced past4 v4 := by have e := block_sound cert4;rw [hrev4,show row4.map List.length=v4 by decide] at e;exact e
private def row5 : List (List ℕ) := [[], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2, 34, 1], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], []]
private def v5 : List ℕ := [0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0]
private def past6 := past5 ++ v5
private def hist6 := v5.reverse ++ hist5
private theorem hrev6 : hist6.reverse = past6 := by simp only [hist6,List.reverse_append,List.reverse_reverse,hrev5,past6]
private theorem cert5 : certBlock hist5 row5 := by decide
private theorem f5 : Forced past5 v5 := by have e := block_sound cert5;rw [hrev5,show row5.map List.length=v5 by decide] at e;exact e
private def row6 : List (List ℕ) := [[1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3, 31], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], []]
private def v6 : List ℕ := [1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0]
private def past7 := past6 ++ v6
private def hist7 := v6.reverse ++ hist6
private theorem hrev7 : hist7.reverse = past7 := by simp only [hist7,List.reverse_append,List.reverse_reverse,hrev6,past7]
private theorem cert6 : certBlock hist6 row6 := by decide
private theorem f6 : Forced past6 v6 := by have e := block_sound cert6;rw [hrev6,show row6.map List.length=v6 by decide] at e;exact e
private def row7 : List (List ℕ) := [[1, 2], [], [1, 8, 2], [], [1], [], [1, 2, 6], [], [1, 4], [], [1], [], [1, 2], [], [1, 4, 2], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1, 8, 2], [], [1], []]
private def v7 : List ℕ := [2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0]
private def past8 := past7 ++ v7
private def hist8 := v7.reverse ++ hist7
private theorem hrev8 : hist8.reverse = past8 := by simp only [hist8,List.reverse_append,List.reverse_reverse,hrev7,past8]
private theorem cert7 : certBlock hist7 row7 := by decide
private theorem f7 : Forced past7 v7 := by have e := block_sound cert7;rw [hrev7,show row7.map List.length=v7 by decide] at e;exact e
private def row8 : List (List ℕ) := [[1, 2, 6], [], [1, 4], [], [1], [26, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1, 13], [2, 6, 1], [], [1], [], [1, 2]]
private def v8 : List ℕ := [3, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 2, 3, 0, 1, 0, 2]
private def past9 := past8 ++ v8
private def hist9 := v8.reverse ++ hist8
private theorem hrev9 : hist9.reverse = past9 := by simp only [hist9,List.reverse_append,List.reverse_reverse,hrev8,past9]
private theorem cert8 : certBlock hist8 row8 := by decide
private theorem f8 : Forced past8 v8 := by have e := block_sound cert8;rw [hrev8,show row8.map List.length=v8 by decide] at e;exact e
private def row9 : List (List ℕ) := [[], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1, 13], [], [1]]
private def v9 : List ℕ := [0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1]
private def past10 := past9 ++ v9
private def hist10 := v9.reverse ++ hist9
private theorem hrev10 : hist10.reverse = past10 := by simp only [hist10,List.reverse_append,List.reverse_reverse,hrev9,past10]
private theorem cert9 : certBlock hist9 row9 := by decide
private theorem f9 : Forced past9 v9 := by have e := block_sound cert9;rw [hrev9,show row9.map List.length=v9 by decide] at e;exact e
private def row10 : List (List ℕ) := [[], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1, 34], []]
private def v10 : List ℕ := [0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 2, 0]
private def past11 := past10 ++ v10
private def hist11 := v10.reverse ++ hist10
private theorem hrev11 : hist11.reverse = past11 := by simp only [hist11,List.reverse_append,List.reverse_reverse,hrev10,past11]
private theorem cert10 : certBlock hist10 row10 := by decide
private theorem f10 : Forced past10 v10 := by have e := block_sound cert10;rw [hrev10,show row10.map List.length=v10 by decide] at e;exact e
private def row11 : List (List ℕ) := [[1], [], [1, 2], [4], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1, 13], [], [1], [], [1, 2], []]
private def v11 : List ℕ := [1, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 3, 0, 1, 0, 2, 0]
private def past12 := past11 ++ v11
private def hist12 := v11.reverse ++ hist11
private theorem hrev12 : hist12.reverse = past12 := by simp only [hist12,List.reverse_append,List.reverse_reverse,hrev11,past12]
private theorem cert11 : certBlock hist11 row11 := by decide
private theorem f11 : Forced past11 v11 := by have e := block_sound cert11;rw [hrev11,show row11.map List.length=v11 by decide] at e;exact e
private def row12 : List (List ℕ) := [[1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1, 13], [], [1], []]
private def v12 : List ℕ := [1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0]
private def past13 := past12 ++ v12
private def hist13 := v12.reverse ++ hist12
private theorem hrev13 : hist13.reverse = past13 := by simp only [hist13,List.reverse_append,List.reverse_reverse,hrev12,past13]
private theorem cert12 : certBlock hist12 row12 := by decide
private theorem f12 : Forced past12 v12 := by have e := block_sound cert12;rw [hrev12,show row12.map List.length=v12 by decide] at e;exact e
private def row13 : List (List ℕ) := [[1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2, 34, 1], [], [1], [], [1, 2]]
private def v13 : List ℕ := [2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 3, 0, 1, 0, 2]
private def past14 := past13 ++ v13
private def hist14 := v13.reverse ++ hist13
private theorem hrev14 : hist14.reverse = past14 := by simp only [hist14,List.reverse_append,List.reverse_reverse,hrev13,past14]
private theorem cert13 : certBlock hist13 row13 := by decide
private theorem f13 : Forced past13 v13 := by have e := block_sound cert13;rw [hrev13,show row13.map List.length=v13 by decide] at e;exact e
private def row14 : List (List ℕ) := [[], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3, 31], [], [1], [], [1, 2], [], [1]]
private def v14 : List ℕ := [0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 3, 0, 1, 0, 2, 0, 1]
private def past15 := past14 ++ v14
private def hist15 := v14.reverse ++ hist14
private theorem hrev15 : hist15.reverse = past15 := by simp only [hist15,List.reverse_append,List.reverse_reverse,hrev14,past15]
private theorem cert14 : certBlock hist14 row14 := by decide
private theorem f14 : Forced past14 v14 := by have e := block_sound cert14;rw [hrev14,show row14.map List.length=v14 by decide] at e;exact e
private def row15 : List (List ℕ) := [[], [1, 2, 4], [], [1], [], [1, 2], [], [1, 8, 2], [], [1], [], [1, 2, 6], [], [1, 4], [], [1], [], [1, 2], [], [1, 4, 2], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2]]
private def v15 : List ℕ := [0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2]
private def past16 := past15 ++ v15
private def hist16 := v15.reverse ++ hist15
private theorem hrev16 : hist16.reverse = past16 := by simp only [hist16,List.reverse_append,List.reverse_reverse,hrev15,past16]
private theorem cert15 : certBlock hist15 row15 := by decide
private theorem f15 : Forced past15 v15 := by have e := block_sound cert15;rw [hrev15,show row15.map List.length=v15 by decide] at e;exact e
private def row16 : List (List ℕ) := [[], [1, 8, 2], [], [1], [], [1, 2, 6], [], [1, 4], [], [1], [26, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2, 261, 1], [], [1], [], [1, 2], []]
private def v16 : List ℕ := [0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 3, 0, 1, 0, 2, 0]
private def past17 := past16 ++ v16
private def hist17 := v16.reverse ++ hist16
private theorem hrev17 : hist17.reverse = past17 := by simp only [hist17,List.reverse_append,List.reverse_reverse,hrev16,past17]
private theorem cert16 : certBlock hist16 row16 := by decide
private theorem f16 : Forced past16 v16 := by have e := block_sound cert16;rw [hrev16,show row16.map List.length=v16 by decide] at e;exact e
private def row17 : List (List ℕ) := [[1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1, 13], [], [1], []]
private def v17 : List ℕ := [1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0]
private def past18 := past17 ++ v17
private def hist18 := v17.reverse ++ hist17
private theorem hrev18 : hist18.reverse = past18 := by simp only [hist18,List.reverse_append,List.reverse_reverse,hrev17,past18]
private theorem cert17 : certBlock hist17 row17 := by decide
private theorem f17 : Forced past17 v17 := by have e := block_sound cert17;rw [hrev17,show row17.map List.length=v17 by decide] at e;exact e
private def row18 : List (List ℕ) := [[1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1, 34], [], [1]]
private def v18 : List ℕ := [2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1]
private def past19 := past18 ++ v18
private def hist19 := v18.reverse ++ hist18
private theorem hrev19 : hist19.reverse = past19 := by simp only [hist19,List.reverse_append,List.reverse_reverse,hrev18,past19]
private theorem cert18 : certBlock hist18 row18 := by decide
private theorem f18 : Forced past18 v18 := by have e := block_sound cert18;rw [hrev18,show row18.map List.length=v18 by decide] at e;exact e
private def row19 : List (List ℕ) := [[], [1, 2], [4], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1, 13], [], [1], [], [1, 2], [], [1]]
private def v19 : List ℕ := [0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 3, 0, 1, 0, 2, 0, 1]
private def past20 := past19 ++ v19
private def hist20 := v19.reverse ++ hist19
private theorem hrev20 : hist20.reverse = past20 := by simp only [hist20,List.reverse_append,List.reverse_reverse,hrev19,past20]
private theorem cert19 : certBlock hist19 row19 := by decide
private theorem f19 : Forced past19 v19 := by have e := block_sound cert19;rw [hrev19,show row19.map List.length=v19 by decide] at e;exact e
private def row20 : List (List ℕ) := [[], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1, 13], [], [1], [], [1, 2]]
private def v20 : List ℕ := [0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0, 2]
private def past21 := past20 ++ v20
private def hist21 := v20.reverse ++ hist20
private theorem hrev21 : hist21.reverse = past21 := by simp only [hist21,List.reverse_append,List.reverse_reverse,hrev20,past21]
private theorem cert20 : certBlock hist20 row20 := by decide
private theorem f20 : Forced past20 v20 := by have e := block_sound cert20;rw [hrev20,show row20.map List.length=v20 by decide] at e;exact e
private def row21 : List (List ℕ) := [[], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2, 34, 1], [], [1], [], [1, 2], []]
private def v21 : List ℕ := [0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 3, 0, 1, 0, 2, 0]
private def past22 := past21 ++ v21
private def hist22 := v21.reverse ++ hist21
private theorem hrev22 : hist22.reverse = past22 := by simp only [hist22,List.reverse_append,List.reverse_reverse,hrev21,past22]
private theorem cert21 : certBlock hist21 row21 := by decide
private theorem f21 : Forced past21 v21 := by have e := block_sound cert21;rw [hrev21,show row21.map List.length=v21 by decide] at e;exact e
private def row22 : List (List ℕ) := [[1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3, 31], [], [1], [], [1, 2], [], [1], []]
private def v22 : List ℕ := [1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0]
private def past23 := past22 ++ v22
private def hist23 := v22.reverse ++ hist22
private theorem hrev23 : hist23.reverse = past23 := by simp only [hist23,List.reverse_append,List.reverse_reverse,hrev22,past23]
private theorem cert22 : certBlock hist22 row22 := by decide
private theorem f22 : Forced past22 v22 := by have e := block_sound cert22;rw [hrev22,show row22.map List.length=v22 by decide] at e;exact e
private def row23 : List (List ℕ) := [[1, 2, 4], [], [1], [], [1, 2], [], [1, 8, 2], [], [1], [], [1, 2, 6], [], [1, 4], [], [1], [], [1, 2], [], [1, 4, 2], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], []]
private def v23 : List ℕ := [3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0]
private def past24 := past23 ++ v23
private def hist24 := v23.reverse ++ hist23
private theorem hrev24 : hist24.reverse = past24 := by simp only [hist24,List.reverse_append,List.reverse_reverse,hrev23,past24]
private theorem cert23 : certBlock hist23 row23 := by decide
private theorem f23 : Forced past23 v23 := by have e := block_sound cert23;rw [hrev23,show row23.map List.length=v23 by decide] at e;exact e
private def row24 : List (List ℕ) := [[1, 8, 2], [], [1], [], [1, 2, 6], [], [1, 4], [], [1], [26, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2, 255], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [8, 1], []]
private def v24 : List ℕ := [3, 0, 1, 0, 3, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 2, 0]
private def past25 := past24 ++ v24
private def hist25 := v24.reverse ++ hist24
private theorem hrev25 : hist25.reverse = past25 := by simp only [hist25,List.reverse_append,List.reverse_reverse,hrev24,past25]
private theorem cert24 : certBlock hist24 row24 := by decide
private theorem f24 : Forced past24 v24 := by have e := block_sound cert24;rw [hrev24,show row24.map List.length=v24 by decide] at e;exact e
private def row25 : List (List ℕ) := [[1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2, 13, 1], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1]]
private def v25 : List ℕ := [1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1]
private def past26 := past25 ++ v25
private def hist26 := v25.reverse ++ hist25
private theorem hrev26 : hist26.reverse = past26 := by simp only [hist26,List.reverse_append,List.reverse_reverse,hrev25,past26]
private theorem cert25 : certBlock hist25 row25 := by decide
private theorem f25 : Forced past25 v25 := by have e := block_sound cert25;rw [hrev25,show row25.map List.length=v25 by decide] at e;exact e
private def row26 : List (List ℕ) := [[], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1, 13], [], [1], [], [1, 2], [], [1], [], [1, 2, 4]]
private def v26 : List ℕ := [0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3]
private def past27 := past26 ++ v26
private def hist27 := v26.reverse ++ hist26
private theorem hrev27 : hist27.reverse = past27 := by simp only [hist27,List.reverse_append,List.reverse_reverse,hrev26,past27]
private theorem cert26 : certBlock hist26 row26 := by decide
private theorem f26 : Forced past26 v26 := by have e := block_sound cert26;rw [hrev26,show row26.map List.length=v26 by decide] at e;exact e
private def row27 : List (List ℕ) := [[], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1, 34], [], [1], [], [1, 2], [4], [], [1]]
private def v27 : List ℕ := [0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1]
private def past28 := past27 ++ v27
private def hist28 := v27.reverse ++ hist27
private theorem hrev28 : hist28.reverse = past28 := by simp only [hist28,List.reverse_append,List.reverse_reverse,hrev27,past28]
private theorem cert27 : certBlock hist27 row27 := by decide
private theorem f27 : Forced past27 v27 := by have e := block_sound cert27;rw [hrev27,show row27.map List.length=v27 by decide] at e;exact e
private def row28 : List (List ℕ) := [[2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1, 13], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], []]
private def v28 : List ℕ := [2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0]
private def past29 := past28 ++ v28
private def hist29 := v28.reverse ++ hist28
private theorem hrev29 : hist29.reverse = past29 := by simp only [hist29,List.reverse_append,List.reverse_reverse,hrev28,past29]
private theorem cert28 : certBlock hist28 row28 := by decide
private theorem f28 : Forced past28 v28 := by have e := block_sound cert28;rw [hrev28,show row28.map List.length=v28 by decide] at e;exact e
private def row29 : List (List ℕ) := [[1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1, 13], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], []]
private def v29 : List ℕ := [2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0]
private def past30 := past29 ++ v29
private def hist30 := v29.reverse ++ hist29
private theorem hrev30 : hist30.reverse = past30 := by simp only [hist30,List.reverse_append,List.reverse_reverse,hrev29,past30]
private theorem cert29 : certBlock hist29 row29 := by decide
private theorem f29 : Forced past29 v29 := by have e := block_sound cert29;rw [hrev29,show row29.map List.length=v29 by decide] at e;exact e
private def row30 : List (List ℕ) := [[1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2, 34, 1], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1]]
private def v30 : List ℕ := [1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1]
private def past31 := past30 ++ v30
private def hist31 := v30.reverse ++ hist30
private theorem hrev31 : hist31.reverse = past31 := by simp only [hist31,List.reverse_append,List.reverse_reverse,hrev30,past31]
private theorem cert30 : certBlock hist30 row30 := by decide
private theorem f30 : Forced past30 v30 := by have e := block_sound cert30;rw [hrev30,show row30.map List.length=v30 by decide] at e;exact e
private def row31 : List (List ℕ) := [[], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3, 31], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2]]
private def v31 : List ℕ := [0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2]
private def past32 := past31 ++ v31
private def hist32 := v31.reverse ++ hist31
private theorem hrev32 : hist32.reverse = past32 := by simp only [hist32,List.reverse_append,List.reverse_reverse,hrev31,past32]
private theorem cert31 : certBlock hist31 row31 := by decide
private theorem f31 : Forced past31 v31 := by have e := block_sound cert31;rw [hrev31,show row31.map List.length=v31 by decide] at e;exact e
private def row32 : List (List ℕ) := [[], [1, 8, 2], [], [1], [], [1, 2, 6], [], [1, 4], [], [1], [], [1, 2], [], [1, 4, 2], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1, 8, 2], [], [1], [], [1, 2, 6]]
private def v32 : List ℕ := [0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3]
private def past33 := past32 ++ v32
private def hist33 := v32.reverse ++ hist32
private theorem hrev33 : hist33.reverse = past33 := by simp only [hist33,List.reverse_append,List.reverse_reverse,hrev32,past33]
private theorem cert32 : certBlock hist32 row32 := by decide
private theorem f32 : Forced past32 v32 := by have e := block_sound cert32;rw [hrev32,show row32.map List.length=v32 by decide] at e;exact e
private def row33 : List (List ℕ) := [[], [1, 4], [], [1], [26, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1, 13], [2, 6, 1], [], [1], [], [1, 2], []]
private def v33 : List ℕ := [0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 2, 3, 0, 1, 0, 2, 0]
private def past34 := past33 ++ v33
private def hist34 := v33.reverse ++ hist33
private theorem hrev34 : hist34.reverse = past34 := by simp only [hist34,List.reverse_append,List.reverse_reverse,hrev33,past34]
private theorem cert33 : certBlock hist33 row33 := by decide
private theorem f33 : Forced past33 v33 := by have e := block_sound cert33;rw [hrev33,show row33.map List.length=v33 by decide] at e;exact e
private def row34 : List (List ℕ) := [[1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1, 13], [], [1], []]
private def v34 : List ℕ := [1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0]
private def past35 := past34 ++ v34
private def hist35 := v34.reverse ++ hist34
private theorem hrev35 : hist35.reverse = past35 := by simp only [hist35,List.reverse_append,List.reverse_reverse,hrev34,past35]
private theorem cert34 : certBlock hist34 row34 := by decide
private theorem f34 : Forced past34 v34 := by have e := block_sound cert34;rw [hrev34,show row34.map List.length=v34 by decide] at e;exact e
private def row35 : List (List ℕ) := [[1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1, 34], [], [1]]
private def v35 : List ℕ := [2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1]
private def past36 := past35 ++ v35
private def hist36 := v35.reverse ++ hist35
private theorem hrev36 : hist36.reverse = past36 := by simp only [hist36,List.reverse_append,List.reverse_reverse,hrev35,past36]
private theorem cert35 : certBlock hist35 row35 := by decide
private theorem f35 : Forced past35 v35 := by have e := block_sound cert35;rw [hrev35,show row35.map List.length=v35 by decide] at e;exact e
private def row36 : List (List ℕ) := [[], [1, 2], [4], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1, 13], [], [1], [], [1, 2], [], [1]]
private def v36 : List ℕ := [0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 3, 0, 1, 0, 2, 0, 1]
private def past37 := past36 ++ v36
private def hist37 := v36.reverse ++ hist36
private theorem hrev37 : hist37.reverse = past37 := by simp only [hist37,List.reverse_append,List.reverse_reverse,hrev36,past37]
private theorem cert36 : certBlock hist36 row36 := by decide
private theorem f36 : Forced past36 v36 := by have e := block_sound cert36;rw [hrev36,show row36.map List.length=v36 by decide] at e;exact e
private def row37 : List (List ℕ) := [[], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1, 13], [], [1], [], [1, 2]]
private def v37 : List ℕ := [0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0, 2]
private def past38 := past37 ++ v37
private def hist38 := v37.reverse ++ hist37
private theorem hrev38 : hist38.reverse = past38 := by simp only [hist38,List.reverse_append,List.reverse_reverse,hrev37,past38]
private theorem cert37 : certBlock hist37 row37 := by decide
private theorem f37 : Forced past37 v37 := by have e := block_sound cert37;rw [hrev37,show row37.map List.length=v37 by decide] at e;exact e
private def row38 : List (List ℕ) := [[], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2, 34, 1], [], [1], [], [1, 2], []]
private def v38 : List ℕ := [0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 3, 0, 1, 0, 2, 0]
private def past39 := past38 ++ v38
private def hist39 := v38.reverse ++ hist38
private theorem hrev39 : hist39.reverse = past39 := by simp only [hist39,List.reverse_append,List.reverse_reverse,hrev38,past39]
private theorem cert38 : certBlock hist38 row38 := by decide
private theorem f38 : Forced past38 v38 := by have e := block_sound cert38;rw [hrev38,show row38.map List.length=v38 by decide] at e;exact e
private def row39 : List (List ℕ) := [[1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3, 31], [], [1], [], [1, 2], [], [1], []]
private def v39 : List ℕ := [1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0]
private def past40 := past39 ++ v39
private def hist40 := v39.reverse ++ hist39
private theorem hrev40 : hist40.reverse = past40 := by simp only [hist40,List.reverse_append,List.reverse_reverse,hrev39,past40]
private theorem cert39 : certBlock hist39 row39 := by decide
private theorem f39 : Forced past39 v39 := by have e := block_sound cert39;rw [hrev39,show row39.map List.length=v39 by decide] at e;exact e
private def row40 : List (List ℕ) := [[1, 2, 4], [], [1], [], [1, 2], [], [1, 8, 2], [], [1], [], [1, 2, 6], [], [1, 4], [], [1], [], [1, 2], [], [1, 4, 2], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], []]
private def v40 : List ℕ := [3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0]
private def past41 := past40 ++ v40
private def hist41 := v40.reverse ++ hist40
private theorem hrev41 : hist41.reverse = past41 := by simp only [hist41,List.reverse_append,List.reverse_reverse,hrev40,past41]
private theorem cert40 : certBlock hist40 row40 := by decide
private theorem f40 : Forced past40 v40 := by have e := block_sound cert40;rw [hrev40,show row40.map List.length=v40 by decide] at e;exact e
private def row41 : List (List ℕ) := [[1, 8, 2], [], [1], [], [1, 2, 6], [], [1, 4], [], [1], [26, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2, 261, 1], [], [1], [], [1, 2], [], [1]]
private def v41 : List ℕ := [3, 0, 1, 0, 3, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 3, 0, 1, 0, 2, 0, 1]
private def past42 := past41 ++ v41
private def hist42 := v41.reverse ++ hist41
private theorem hrev42 : hist42.reverse = past42 := by simp only [hist42,List.reverse_append,List.reverse_reverse,hrev41,past42]
private theorem cert41 : certBlock hist41 row41 := by decide
private theorem f41 : Forced past41 v41 := by have e := block_sound cert41;rw [hrev41,show row41.map List.length=v41 by decide] at e;exact e
private def row42 : List (List ℕ) := [[], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1, 13], [], [1], [], [1, 2]]
private def v42 : List ℕ := [0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0, 2]
private def past43 := past42 ++ v42
private def hist43 := v42.reverse ++ hist42
private theorem hrev43 : hist43.reverse = past43 := by simp only [hist43,List.reverse_append,List.reverse_reverse,hrev42,past43]
private theorem cert42 : certBlock hist42 row42 := by decide
private theorem f42 : Forced past42 v42 := by have e := block_sound cert42;rw [hrev42,show row42.map List.length=v42 by decide] at e;exact e
private def row43 : List (List ℕ) := [[], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1, 34], [], [1], []]
private def v43 : List ℕ := [0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0]
private def past44 := past43 ++ v43
private def hist44 := v43.reverse ++ hist43
private theorem hrev44 : hist44.reverse = past44 := by simp only [hist44,List.reverse_append,List.reverse_reverse,hrev43,past44]
private theorem cert43 : certBlock hist43 row43 := by decide
private theorem f43 : Forced past43 v43 := by have e := block_sound cert43;rw [hrev43,show row43.map List.length=v43 by decide] at e;exact e
private def row44 : List (List ℕ) := [[1, 2], [4], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1, 13], [], [1], [], [1, 2], [], [1], []]
private def v44 : List ℕ := [2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0]
private def past45 := past44 ++ v44
private def hist45 := v44.reverse ++ hist44
private theorem hrev45 : hist45.reverse = past45 := by simp only [hist45,List.reverse_append,List.reverse_reverse,hrev44,past45]
private theorem cert44 : certBlock hist44 row44 := by decide
private theorem f44 : Forced past44 v44 := by have e := block_sound cert44;rw [hrev44,show row44.map List.length=v44 by decide] at e;exact e
private def row45 : List (List ℕ) := [[1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1, 13], [], [1], [], [1, 2], []]
private def v45 : List ℕ := [3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0, 2, 0]
private def past46 := past45 ++ v45
private def hist46 := v45.reverse ++ hist45
private theorem hrev46 : hist46.reverse = past46 := by simp only [hist46,List.reverse_append,List.reverse_reverse,hrev45,past46]
private theorem cert45 : certBlock hist45 row45 := by decide
private theorem f45 : Forced past45 v45 := by have e := block_sound cert45;rw [hrev45,show row45.map List.length=v45 by decide] at e;exact e
private def row46 : List (List ℕ) := [[1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2, 34, 1], [], [1], [], [1, 2], [], [1]]
private def v46 : List ℕ := [1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 3, 0, 1, 0, 2, 0, 1]
private def past47 := past46 ++ v46
private def hist47 := v46.reverse ++ hist46
private theorem hrev47 : hist47.reverse = past47 := by simp only [hist47,List.reverse_append,List.reverse_reverse,hrev46,past47]
private theorem cert46 : certBlock hist46 row46 := by decide
private theorem f46 : Forced past46 v46 := by have e := block_sound cert46;rw [hrev46,show row46.map List.length=v46 by decide] at e;exact e
private def row47 : List (List ℕ) := [[], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3, 31], [], [1], [], [1, 2], [], [1], [], [1, 2, 4]]
private def v47 : List ℕ := [0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3]
private def past48 := past47 ++ v47
private def hist48 := v47.reverse ++ hist47
private theorem hrev48 : hist48.reverse = past48 := by simp only [hist48,List.reverse_append,List.reverse_reverse,hrev47,past48]
private theorem cert47 : certBlock hist47 row47 := by decide
private theorem f47 : Forced past47 v47 := by have e := block_sound cert47;rw [hrev47,show row47.map List.length=v47 by decide] at e;exact e
private def row48 : List (List ℕ) := [[], [1], [], [1, 2], [], [1, 8, 2], [], [1], [], [1, 2, 6], [], [1, 4], [], [1], [], [1, 2], [], [1, 4, 2], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1, 8, 2]]
private def v48 : List ℕ := [0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3]
private def past49 := past48 ++ v48
private def hist49 := v48.reverse ++ hist48
private theorem hrev49 : hist49.reverse = past49 := by simp only [hist49,List.reverse_append,List.reverse_reverse,hrev48,past49]
private theorem cert48 : certBlock hist48 row48 := by decide
private theorem f48 : Forced past48 v48 := by have e := block_sound cert48;rw [hrev48,show row48.map List.length=v48 by decide] at e;exact e
private def row49 : List (List ℕ) := [[], [1], [], [1, 2, 6], [], [1, 4], [], [1], [26, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2, 255], [], [1], [], [1, 2], [], [1, 799, 2], [], [1], [], [1, 2, 6], [], [1, 4], []]
private def v49 : List ℕ := [0, 1, 0, 3, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0]
private def past50 := past49 ++ v49
private def hist50 := v49.reverse ++ hist49
private theorem hrev50 : hist50.reverse = past50 := by simp only [hist50,List.reverse_append,List.reverse_reverse,hrev49,past50]
private theorem cert49 : certBlock hist49 row49 := by decide
private theorem f49 : Forced past49 v49 := by have e := block_sound cert49;rw [hrev49,show row49.map List.length=v49 by decide] at e;exact e
private def row50 : List (List ℕ) := [[1], [], [1, 2], [], [1, 4, 2], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1, 8, 2], [], [1], [], [1, 2, 6], [], [1, 4], [], [1], [], [1, 2], [], [1, 4, 2], []]
private def v50 : List ℕ := [1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0]
private def past51 := past50 ++ v50
private def hist51 := v50.reverse ++ hist50
private theorem hrev51 : hist51.reverse = past51 := by simp only [hist51,List.reverse_append,List.reverse_reverse,hrev50,past51]
private theorem cert50 : certBlock hist50 row50 := by decide
private theorem f50 : Forced past50 v50 := by have e := block_sound cert50;rw [hrev50,show row50.map List.length=v50 by decide] at e;exact e
private def row51 : List (List ℕ) := [[1], [26, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2, 13, 1], [], [1], [], [1, 2], [], [1], []]
private def v51 : List ℕ := [1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 3, 0, 1, 0, 2, 0, 1, 0]
private def past52 := past51 ++ v51
private def hist52 := v51.reverse ++ hist51
private theorem hrev52 : hist52.reverse = past52 := by simp only [hist52,List.reverse_append,List.reverse_reverse,hrev51,past52]
private theorem cert51 : certBlock hist51 row51 := by decide
private theorem f51 : Forced past51 v51 := by have e := block_sound cert51;rw [hrev51,show row51.map List.length=v51 by decide] at e;exact e
private def row52 : List (List ℕ) := [[1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1, 13], [], [1], [], [1, 2], []]
private def v52 : List ℕ := [3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0, 2, 0]
private def past53 := past52 ++ v52
private def hist53 := v52.reverse ++ hist52
private theorem hrev53 : hist53.reverse = past53 := by simp only [hist53,List.reverse_append,List.reverse_reverse,hrev52,past53]
private theorem cert52 : certBlock hist52 row52 := by decide
private theorem f52 : Forced past52 v52 := by have e := block_sound cert52;rw [hrev52,show row52.map List.length=v52 by decide] at e;exact e
private def row53 : List (List ℕ) := [[1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1, 34], [], [1], [], [1, 2]]
private def v53 : List ℕ := [1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2]
private def past54 := past53 ++ v53
private def hist54 := v53.reverse ++ hist53
private theorem hrev54 : hist54.reverse = past54 := by simp only [hist54,List.reverse_append,List.reverse_reverse,hrev53,past54]
private theorem cert53 : certBlock hist53 row53 := by decide
private theorem f53 : Forced past53 v53 := by have e := block_sound cert53;rw [hrev53,show row53.map List.length=v53 by decide] at e;exact e
private def row54 : List (List ℕ) := [[4], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1, 13], [], [1], [], [1, 2], [], [1], [], [1, 2, 4]]
private def v54 : List ℕ := [1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3]
private def past55 := past54 ++ v54
private def hist55 := v54.reverse ++ hist54
private theorem hrev55 : hist55.reverse = past55 := by simp only [hist55,List.reverse_append,List.reverse_reverse,hrev54,past55]
private theorem cert54 : certBlock hist54 row54 := by decide
private theorem f54 : Forced past54 v54 := by have e := block_sound cert54;rw [hrev54,show row54.map List.length=v54 by decide] at e;exact e
private def row55 : List (List ℕ) := [[], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1, 13], [], [1], [], [1, 2], [], [1]]
private def v55 : List ℕ := [0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0, 2, 0, 1]
private def past56 := past55 ++ v55
private def hist56 := v55.reverse ++ hist55
private theorem hrev56 : hist56.reverse = past56 := by simp only [hist56,List.reverse_append,List.reverse_reverse,hrev55,past56]
private theorem cert55 : certBlock hist55 row55 := by decide
private theorem f55 : Forced past55 v55 := by have e := block_sound cert55;rw [hrev55,show row55.map List.length=v55 by decide] at e;exact e
private def row56 : List (List ℕ) := [[], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2, 34, 1], [], [1], [], [1, 2], [], [1], []]
private def v56 : List ℕ := [0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 3, 0, 1, 0, 2, 0, 1, 0]
private def past57 := past56 ++ v56
private def hist57 := v56.reverse ++ hist56
private theorem hrev57 : hist57.reverse = past57 := by simp only [hist57,List.reverse_append,List.reverse_reverse,hrev56,past57]
private theorem cert56 : certBlock hist56 row56 := by decide
private theorem f56 : Forced past56 v56 := by have e := block_sound cert56;rw [hrev56,show row56.map List.length=v56 by decide] at e;exact e
private def row57 : List (List ℕ) := [[1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3, 31], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], []]
private def v57 : List ℕ := [3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0]
private def past58 := past57 ++ v57
private def hist58 := v57.reverse ++ hist57
private theorem hrev58 : hist58.reverse = past58 := by simp only [hist58,List.reverse_append,List.reverse_reverse,hrev57,past58]
private theorem cert57 : certBlock hist57 row57 := by decide
private theorem f57 : Forced past57 v57 := by have e := block_sound cert57;rw [hrev57,show row57.map List.length=v57 by decide] at e;exact e
private def row58 : List (List ℕ) := [[1], [], [1, 2], [], [1, 8, 2], [], [1], [], [1, 2, 6], [], [1, 4], [], [1], [], [1, 2], [], [1, 4, 2], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1, 8, 2], []]
private def v58 : List ℕ := [1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0]
private def past59 := past58 ++ v58
private def hist59 := v58.reverse ++ hist58
private theorem hrev59 : hist59.reverse = past59 := by simp only [hist59,List.reverse_append,List.reverse_reverse,hrev58,past59]
private theorem cert58 : certBlock hist58 row58 := by decide
private theorem f58 : Forced past58 v58 := by have e := block_sound cert58;rw [hrev58,show row58.map List.length=v58 by decide] at e;exact e
private def row59 : List (List ℕ) := [[1], [], [1, 2, 6], [], [1, 4], [], [1], [26, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1, 13], [2, 6, 1], [], [1]]
private def v59 : List ℕ := [1, 0, 3, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 2, 3, 0, 1]
private def past60 := past59 ++ v59
private def hist60 := v59.reverse ++ hist59
private theorem hrev60 : hist60.reverse = past60 := by simp only [hist60,List.reverse_append,List.reverse_reverse,hrev59,past60]
private theorem cert59 : certBlock hist59 row59 := by decide
private theorem f59 : Forced past59 v59 := by have e := block_sound cert59;rw [hrev59,show row59.map List.length=v59 by decide] at e;exact e
private def row60 : List (List ℕ) := [[], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1, 13]]
private def v60 : List ℕ := [0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3]
private def past61 := past60 ++ v60
private def hist61 := v60.reverse ++ hist60
private theorem hrev61 : hist61.reverse = past61 := by simp only [hist61,List.reverse_append,List.reverse_reverse,hrev60,past61]
private theorem cert60 : certBlock hist60 row60 := by decide
private theorem f60 : Forced past60 v60 := by have e := block_sound cert60;rw [hrev60,show row60.map List.length=v60 by decide] at e;exact e
private def row61 : List (List ℕ) := [[], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], []]
private def v61 : List ℕ := [0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0]
private def past62 := past61 ++ v61
private def hist62 := v61.reverse ++ hist61
private theorem hrev62 : hist62.reverse = past62 := by simp only [hist62,List.reverse_append,List.reverse_reverse,hrev61,past62]
private theorem cert61 : certBlock hist61 row61 := by decide
private theorem f61 : Forced past61 v61 := by have e := block_sound cert61;rw [hrev61,show row61.map List.length=v61 by decide] at e;exact e
private def row62 : List (List ℕ) := [[1, 34], [], [1], [], [1, 2], [4], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1, 13], [], [1], []]
private def v62 : List ℕ := [2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 3, 0, 1, 0]
private def past63 := past62 ++ v62
private def hist63 := v62.reverse ++ hist62
private theorem hrev63 : hist63.reverse = past63 := by simp only [hist63,List.reverse_append,List.reverse_reverse,hrev62,past63]
private theorem cert62 : certBlock hist62 row62 := by decide
private theorem f62 : Forced past62 v62 := by have e := block_sound cert62;rw [hrev62,show row62.map List.length=v62 by decide] at e;exact e
private def row63 : List (List ℕ) := [[1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1, 13], []]
private def v63 : List ℕ := [2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0]
private def past64 := past63 ++ v63
private def hist64 := v63.reverse ++ hist63
private theorem hrev64 : hist64.reverse = past64 := by simp only [hist64,List.reverse_append,List.reverse_reverse,hrev63,past64]
private theorem cert63 : certBlock hist63 row63 := by decide
private theorem f63 : Forced past63 v63 := by have e := block_sound cert63;rw [hrev63,show row63.map List.length=v63 by decide] at e;exact e
private def row64 : List (List ℕ) := [[1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2, 34, 1], [], [1]]
private def v64 : List ℕ := [1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 3, 0, 1]
private def past65 := past64 ++ v64
private def hist65 := v64.reverse ++ hist64
private theorem hrev65 : hist65.reverse = past65 := by simp only [hist65,List.reverse_append,List.reverse_reverse,hrev64,past65]
private theorem cert64 : certBlock hist64 row64 := by decide
private theorem f64 : Forced past64 v64 := by have e := block_sound cert64;rw [hrev64,show row64.map List.length=v64 by decide] at e;exact e
private def row65 : List (List ℕ) := [[], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3, 31], [], [1], [], [1, 2]]
private def v65 : List ℕ := [0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 3, 0, 1, 0, 2]
private def past66 := past65 ++ v65
private def hist66 := v65.reverse ++ hist65
private theorem hrev66 : hist66.reverse = past66 := by simp only [hist66,List.reverse_append,List.reverse_reverse,hrev65,past66]
private theorem cert65 : certBlock hist65 row65 := by decide
private theorem f65 : Forced past65 v65 := by have e := block_sound cert65;rw [hrev65,show row65.map List.length=v65 by decide] at e;exact e
private def row66 : List (List ℕ) := [[], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1, 8, 2], [], [1], [], [1, 2, 6], [], [1, 4], [], [1], [], [1, 2], [], [1, 4, 2], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1]]
private def v66 : List ℕ := [0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1]
private def past67 := past66 ++ v66
private def hist67 := v66.reverse ++ hist66
private theorem hrev67 : hist67.reverse = past67 := by simp only [hist67,List.reverse_append,List.reverse_reverse,hrev66,past67]
private theorem cert66 : certBlock hist66 row66 := by decide
private theorem f66 : Forced past66 v66 := by have e := block_sound cert66;rw [hrev66,show row66.map List.length=v66 by decide] at e;exact e
private def row67 : List (List ℕ) := [[], [1, 2], [], [1, 8, 2], [], [1], [], [1, 2, 6], [], [1, 4], [], [1], [26, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2, 261, 1], [], [1], []]
private def v67 : List ℕ := [0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 3, 0, 1, 0]
private def past68 := past67 ++ v67
private def hist68 := v67.reverse ++ hist67
private theorem hrev68 : hist68.reverse = past68 := by simp only [hist68,List.reverse_append,List.reverse_reverse,hrev67,past68]
private theorem cert67 : certBlock hist67 row67 := by decide
private theorem f67 : Forced past67 v67 := by have e := block_sound cert67;rw [hrev67,show row67.map List.length=v67 by decide] at e;exact e
private def row68 : List (List ℕ) := [[1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1, 13], []]
private def v68 : List ℕ := [2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0]
private def past69 := past68 ++ v68
private def hist69 := v68.reverse ++ hist68
private theorem hrev69 : hist69.reverse = past69 := by simp only [hist69,List.reverse_append,List.reverse_reverse,hrev68,past69]
private theorem cert68 : certBlock hist68 row68 := by decide
private theorem f68 : Forced past68 v68 := by have e := block_sound cert68;rw [hrev68,show row68.map List.length=v68 by decide] at e;exact e
private def row69 : List (List ℕ) := [[1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1, 34]]
private def v69 : List ℕ := [1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 2]
private def past70 := past69 ++ v69
private def hist70 := v69.reverse ++ hist69
private theorem hrev70 : hist70.reverse = past70 := by simp only [hist70,List.reverse_append,List.reverse_reverse,hrev69,past70]
private theorem cert69 : certBlock hist69 row69 := by decide
private theorem f69 : Forced past69 v69 := by have e := block_sound cert69;rw [hrev69,show row69.map List.length=v69 by decide] at e;exact e
private def row70 : List (List ℕ) := [[], [1], [], [1, 2], [4], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1, 13], [], [1], [], [1, 2]]
private def v70 : List ℕ := [0, 1, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 3, 0, 1, 0, 2]
private def past71 := past70 ++ v70
private def hist71 := v70.reverse ++ hist70
private theorem hrev71 : hist71.reverse = past71 := by simp only [hist71,List.reverse_append,List.reverse_reverse,hrev70,past71]
private theorem cert70 : certBlock hist70 row70 := by decide
private theorem f70 : Forced past70 v70 := by have e := block_sound cert70;rw [hrev70,show row70.map List.length=v70 by decide] at e;exact e
private def row71 : List (List ℕ) := [[], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1, 13], [], [1]]
private def v71 : List ℕ := [0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1]
private def past72 := past71 ++ v71
private def hist72 := v71.reverse ++ hist71
private theorem hrev72 : hist72.reverse = past72 := by simp only [hist72,List.reverse_append,List.reverse_reverse,hrev71,past72]
private theorem cert71 : certBlock hist71 row71 := by decide
private theorem f71 : Forced past71 v71 := by have e := block_sound cert71;rw [hrev71,show row71.map List.length=v71 by decide] at e;exact e
private def row72 : List (List ℕ) := [[], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2, 34, 1], [], [1], []]
private def v72 : List ℕ := [0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 3, 0, 1, 0]
private def past73 := past72 ++ v72
private def hist73 := v72.reverse ++ hist72
private theorem hrev73 : hist73.reverse = past73 := by simp only [hist73,List.reverse_append,List.reverse_reverse,hrev72,past73]
private theorem cert72 : certBlock hist72 row72 := by decide
private theorem f72 : Forced past72 v72 := by have e := block_sound cert72;rw [hrev72,show row72.map List.length=v72 by decide] at e;exact e
private def row73 : List (List ℕ) := [[1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3, 31], [], [1], [], [1, 2], []]
private def v73 : List ℕ := [2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 3, 0, 1, 0, 2, 0]
private def past74 := past73 ++ v73
private def hist74 := v73.reverse ++ hist73
private theorem hrev74 : hist74.reverse = past74 := by simp only [hist74,List.reverse_append,List.reverse_reverse,hrev73,past74]
private theorem cert73 : certBlock hist73 row73 := by decide
private theorem f73 : Forced past73 v73 := by have e := block_sound cert73;rw [hrev73,show row73.map List.length=v73 by decide] at e;exact e
private def row74 : List (List ℕ) := [[1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1, 8, 2], [], [1], [], [1, 2, 6], [], [1, 4], [], [1], [], [1, 2], [], [1, 4, 2], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], []]
private def v74 : List ℕ := [1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0]
private def past75 := past74 ++ v74
private def hist75 := v74.reverse ++ hist74
private theorem hrev75 : hist75.reverse = past75 := by simp only [hist75,List.reverse_append,List.reverse_reverse,hrev74,past75]
private theorem cert74 : certBlock hist74 row74 := by decide
private theorem f74 : Forced past74 v74 := by have e := block_sound cert74;rw [hrev74,show row74.map List.length=v74 by decide] at e;exact e
private def row75 : List (List ℕ) := [[1, 2], [], [1, 8, 2], [], [1], [], [1, 2, 6], [], [1, 4], [], [1], [26, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2, 255], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1]]
private def v75 : List ℕ := [2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1]
private def past76 := past75 ++ v75
private def hist76 := v75.reverse ++ hist75
private theorem hrev76 : hist76.reverse = past76 := by simp only [hist76,List.reverse_append,List.reverse_reverse,hrev75,past76]
private theorem cert75 : certBlock hist75 row75 := by decide
private theorem f75 : Forced past75 v75 := by have e := block_sound cert75;rw [hrev75,show row75.map List.length=v75 by decide] at e;exact e
private def row76 : List (List ℕ) := [[8, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2, 13, 1], [], [1], [], [1, 2], [], [1], [], [1, 2, 4]]
private def v76 : List ℕ := [2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 3, 0, 1, 0, 2, 0, 1, 0, 3]
private def past77 := past76 ++ v76
private def hist77 := v76.reverse ++ hist76
private theorem hrev77 : hist77.reverse = past77 := by simp only [hist77,List.reverse_append,List.reverse_reverse,hrev76,past77]
private theorem cert76 : certBlock hist76 row76 := by decide
private theorem f76 : Forced past76 v76 := by have e := block_sound cert76;rw [hrev76,show row76.map List.length=v76 by decide] at e;exact e
private def row77 : List (List ℕ) := [[], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1, 13], [], [1], [], [1, 2], [], [1]]
private def v77 : List ℕ := [0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0, 2, 0, 1]
private def past78 := past77 ++ v77
private def hist78 := v77.reverse ++ hist77
private theorem hrev78 : hist78.reverse = past78 := by simp only [hist78,List.reverse_append,List.reverse_reverse,hrev77,past78]
private theorem cert77 : certBlock hist77 row77 := by decide
private theorem f77 : Forced past77 v77 := by have e := block_sound cert77;rw [hrev77,show row77.map List.length=v77 by decide] at e;exact e
private def row78 : List (List ℕ) := [[], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1, 34], [], [1], [], [1, 2], [4]]
private def v78 : List ℕ := [0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1]
private def past79 := past78 ++ v78
private def hist79 := v78.reverse ++ hist78
private theorem hrev79 : hist79.reverse = past79 := by simp only [hist79,List.reverse_append,List.reverse_reverse,hrev78,past79]
private theorem cert78 : certBlock hist78 row78 := by decide
private theorem f78 : Forced past78 v78 := by have e := block_sound cert78;rw [hrev78,show row78.map List.length=v78 by decide] at e;exact e
private def row79 : List (List ℕ) := [[], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1, 13], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], []]
private def v79 : List ℕ := [0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0]
private def past80 := past79 ++ v79
private def hist80 := v79.reverse ++ hist79
private theorem hrev80 : hist80.reverse = past80 := by simp only [hist80,List.reverse_append,List.reverse_reverse,hrev79,past80]
private theorem cert79 : certBlock hist79 row79 := by decide
private theorem f79 : Forced past79 v79 := by have e := block_sound cert79;rw [hrev79,show row79.map List.length=v79 by decide] at e;exact e
private def row80 : List (List ℕ) := [[1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1, 13], [], [1], [], [1, 2], [], [1], []]
private def v80 : List ℕ := [1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0]
private def past81 := past80 ++ v80
private def hist81 := v80.reverse ++ hist80
private theorem hrev81 : hist81.reverse = past81 := by simp only [hist81,List.reverse_append,List.reverse_reverse,hrev80,past81]
private theorem cert80 : certBlock hist80 row80 := by decide
private theorem f80 : Forced past80 v80 := by have e := block_sound cert80;rw [hrev80,show row80.map List.length=v80 by decide] at e;exact e
private def row81 : List (List ℕ) := [[1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2, 34, 1], [], [1], [], [1, 2], [], [1], [], [1, 2, 4]]
private def v81 : List ℕ := [3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 3, 0, 1, 0, 2, 0, 1, 0, 3]
private def past82 := past81 ++ v81
private def hist82 := v81.reverse ++ hist81
private theorem hrev82 : hist82.reverse = past82 := by simp only [hist82,List.reverse_append,List.reverse_reverse,hrev81,past82]
private theorem cert81 : certBlock hist81 row81 := by decide
private theorem f81 : Forced past81 v81 := by have e := block_sound cert81;rw [hrev81,show row81.map List.length=v81 by decide] at e;exact e
private def row82 : List (List ℕ) := [[], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3, 31], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1]]
private def v82 : List ℕ := [0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1]
private def past83 := past82 ++ v82
private def hist83 := v82.reverse ++ hist82
private theorem hrev83 : hist83.reverse = past83 := by simp only [hist83,List.reverse_append,List.reverse_reverse,hrev82,past83]
private theorem cert82 : certBlock hist82 row82 := by decide
private theorem f82 : Forced past82 v82 := by have e := block_sound cert82;rw [hrev82,show row82.map List.length=v82 by decide] at e;exact e
private def row83 : List (List ℕ) := [[], [1, 2], [], [1, 8, 2], [], [1], [], [1, 2, 6], [], [1, 4], [], [1], [], [1, 2], [], [1, 4, 2], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1, 8, 2], [], [1]]
private def v83 : List ℕ := [0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1]
private def past84 := past83 ++ v83
private def hist84 := v83.reverse ++ hist83
private theorem hrev84 : hist84.reverse = past84 := by simp only [hist84,List.reverse_append,List.reverse_reverse,hrev83,past84]
private theorem cert83 : certBlock hist83 row83 := by decide
private theorem f83 : Forced past83 v83 := by have e := block_sound cert83;rw [hrev83,show row83.map List.length=v83 by decide] at e;exact e
private def row84 : List (List ℕ) := [[], [1, 2, 6], [], [1, 4], [], [1], [26, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1, 13], [2, 6, 1], [], [1], []]
private def v84 : List ℕ := [0, 3, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 2, 3, 0, 1, 0]
private def past85 := past84 ++ v84
private def hist85 := v84.reverse ++ hist84
private theorem hrev85 : hist85.reverse = past85 := by simp only [hist85,List.reverse_append,List.reverse_reverse,hrev84,past85]
private theorem cert84 : certBlock hist84 row84 := by decide
private theorem f84 : Forced past84 v84 := by have e := block_sound cert84;rw [hrev84,show row84.map List.length=v84 by decide] at e;exact e
private def row85 : List (List ℕ) := [[1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1, 13], []]
private def v85 : List ℕ := [2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0]
private def past86 := past85 ++ v85
private def hist86 := v85.reverse ++ hist85
private theorem hrev86 : hist86.reverse = past86 := by simp only [hist86,List.reverse_append,List.reverse_reverse,hrev85,past86]
private theorem cert85 : certBlock hist85 row85 := by decide
private theorem f85 : Forced past85 v85 := by have e := block_sound cert85;rw [hrev85,show row85.map List.length=v85 by decide] at e;exact e
private def row86 : List (List ℕ) := [[1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1, 34]]
private def v86 : List ℕ := [1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 2]
private def past87 := past86 ++ v86
private def hist87 := v86.reverse ++ hist86
private theorem hrev87 : hist87.reverse = past87 := by simp only [hist87,List.reverse_append,List.reverse_reverse,hrev86,past87]
private theorem cert86 : certBlock hist86 row86 := by decide
private theorem f86 : Forced past86 v86 := by have e := block_sound cert86;rw [hrev86,show row86.map List.length=v86 by decide] at e;exact e
private def row87 : List (List ℕ) := [[], [1], [], [1, 2], [4], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1, 13], [], [1], [], [1, 2]]
private def v87 : List ℕ := [0, 1, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 3, 0, 1, 0, 2]
private def past88 := past87 ++ v87
private def hist88 := v87.reverse ++ hist87
private theorem hrev88 : hist88.reverse = past88 := by simp only [hist88,List.reverse_append,List.reverse_reverse,hrev87,past88]
private theorem cert87 : certBlock hist87 row87 := by decide
private theorem f87 : Forced past87 v87 := by have e := block_sound cert87;rw [hrev87,show row87.map List.length=v87 by decide] at e;exact e
private def row88 : List (List ℕ) := [[], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1, 13], [], [1]]
private def v88 : List ℕ := [0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1]
private def past89 := past88 ++ v88
private def hist89 := v88.reverse ++ hist88
private theorem hrev89 : hist89.reverse = past89 := by simp only [hist89,List.reverse_append,List.reverse_reverse,hrev88,past89]
private theorem cert88 : certBlock hist88 row88 := by decide
private theorem f88 : Forced past88 v88 := by have e := block_sound cert88;rw [hrev88,show row88.map List.length=v88 by decide] at e;exact e
private def row89 : List (List ℕ) := [[], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2, 34, 1], [], [1], []]
private def v89 : List ℕ := [0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 3, 0, 1, 0]
private def past90 := past89 ++ v89
private def hist90 := v89.reverse ++ hist89
private theorem hrev90 : hist90.reverse = past90 := by simp only [hist90,List.reverse_append,List.reverse_reverse,hrev89,past90]
private theorem cert89 : certBlock hist89 row89 := by decide
private theorem f89 : Forced past89 v89 := by have e := block_sound cert89;rw [hrev89,show row89.map List.length=v89 by decide] at e;exact e
private def row90 : List (List ℕ) := [[1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3, 31], [], [1], [], [1, 2], []]
private def v90 : List ℕ := [2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 3, 0, 1, 0, 2, 0]
private def past91 := past90 ++ v90
private def hist91 := v90.reverse ++ hist90
private theorem hrev91 : hist91.reverse = past91 := by simp only [hist91,List.reverse_append,List.reverse_reverse,hrev90,past91]
private theorem cert90 : certBlock hist90 row90 := by decide
private theorem f90 : Forced past90 v90 := by have e := block_sound cert90;rw [hrev90,show row90.map List.length=v90 by decide] at e;exact e
private def row91 : List (List ℕ) := [[1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1, 8, 2], [], [1], [], [1, 2, 6], [], [1, 4], [], [1], [], [1, 2], [], [1, 4, 2], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], []]
private def v91 : List ℕ := [1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0]
private def past92 := past91 ++ v91
private def hist92 := v91.reverse ++ hist91
private theorem hrev92 : hist92.reverse = past92 := by simp only [hist92,List.reverse_append,List.reverse_reverse,hrev91,past92]
private theorem cert91 : certBlock hist91 row91 := by decide
private theorem f91 : Forced past91 v91 := by have e := block_sound cert91;rw [hrev91,show row91.map List.length=v91 by decide] at e;exact e
private def row92 : List (List ℕ) := [[1, 2], [], [1, 8, 2], [], [1], [], [1, 2, 6], [], [1, 4], [], [1], [26, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2, 261, 1], [], [1], [], [1, 2]]
private def v92 : List ℕ := [2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 3, 0, 1, 0, 2]
private def past93 := past92 ++ v92
private def hist93 := v92.reverse ++ hist92
private theorem hrev93 : hist93.reverse = past93 := by simp only [hist93,List.reverse_append,List.reverse_reverse,hrev92,past93]
private theorem cert92 : certBlock hist92 row92 := by decide
private theorem f92 : Forced past92 v92 := by have e := block_sound cert92;rw [hrev92,show row92.map List.length=v92 by decide] at e;exact e
private def row93 : List (List ℕ) := [[], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1, 13], [], [1]]
private def v93 : List ℕ := [0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1]
private def past94 := past93 ++ v93
private def hist94 := v93.reverse ++ hist93
private theorem hrev94 : hist94.reverse = past94 := by simp only [hist94,List.reverse_append,List.reverse_reverse,hrev93,past94]
private theorem cert93 : certBlock hist93 row93 := by decide
private theorem f93 : Forced past93 v93 := by have e := block_sound cert93;rw [hrev93,show row93.map List.length=v93 by decide] at e;exact e
private def row94 : List (List ℕ) := [[], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1, 34], []]
private def v94 : List ℕ := [0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 2, 0]
private def past95 := past94 ++ v94
private def hist95 := v94.reverse ++ hist94
private theorem hrev95 : hist95.reverse = past95 := by simp only [hist95,List.reverse_append,List.reverse_reverse,hrev94,past95]
private theorem cert94 : certBlock hist94 row94 := by decide
private theorem f94 : Forced past94 v94 := by have e := block_sound cert94;rw [hrev94,show row94.map List.length=v94 by decide] at e;exact e
private def row95 : List (List ℕ) := [[1], [], [1, 2], [4], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1, 13], [], [1], [], [1, 2], []]
private def v95 : List ℕ := [1, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 3, 0, 1, 0, 2, 0]
private def past96 := past95 ++ v95
private def hist96 := v95.reverse ++ hist95
private theorem hrev96 : hist96.reverse = past96 := by simp only [hist96,List.reverse_append,List.reverse_reverse,hrev95,past96]
private theorem cert95 : certBlock hist95 row95 := by decide
private theorem f95 : Forced past95 v95 := by have e := block_sound cert95;rw [hrev95,show row95.map List.length=v95 by decide] at e;exact e
private def row96 : List (List ℕ) := [[1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1, 13], [], [1], []]
private def v96 : List ℕ := [1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0]
private def past97 := past96 ++ v96
private def hist97 := v96.reverse ++ hist96
private theorem hrev97 : hist97.reverse = past97 := by simp only [hist97,List.reverse_append,List.reverse_reverse,hrev96,past97]
private theorem cert96 : certBlock hist96 row96 := by decide
private theorem f96 : Forced past96 v96 := by have e := block_sound cert96;rw [hrev96,show row96.map List.length=v96 by decide] at e;exact e
private def row97 : List (List ℕ) := [[1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2, 34, 1], [], [1], [], [1, 2]]
private def v97 : List ℕ := [2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 3, 0, 1, 0, 2]
private def past98 := past97 ++ v97
private def hist98 := v97.reverse ++ hist97
private theorem hrev98 : hist98.reverse = past98 := by simp only [hist98,List.reverse_append,List.reverse_reverse,hrev97,past98]
private theorem cert97 : certBlock hist97 row97 := by decide
private theorem f97 : Forced past97 v97 := by have e := block_sound cert97;rw [hrev97,show row97.map List.length=v97 by decide] at e;exact e
private def row98 : List (List ℕ) := [[], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3, 31], [], [1], [], [1, 2], [], [1]]
private def v98 : List ℕ := [0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 3, 0, 1, 0, 2, 0, 1]
private def past99 := past98 ++ v98
private def hist99 := v98.reverse ++ hist98
private theorem hrev99 : hist99.reverse = past99 := by simp only [hist99,List.reverse_append,List.reverse_reverse,hrev98,past99]
private theorem cert98 : certBlock hist98 row98 := by decide
private theorem f98 : Forced past98 v98 := by have e := block_sound cert98;rw [hrev98,show row98.map List.length=v98 by decide] at e;exact e
private def row99 : List (List ℕ) := [[], [1, 2, 4], [], [1], [], [1, 2], [], [1, 8, 2], [], [1], [], [1, 2, 6], [], [1, 4], [], [1], [], [1, 2], [], [1, 4, 2], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2]]
private def v99 : List ℕ := [0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2]
private def past100 := past99 ++ v99
private def hist100 := v99.reverse ++ hist99
private theorem hrev100 : hist100.reverse = past100 := by simp only [hist100,List.reverse_append,List.reverse_reverse,hrev99,past100]
private theorem cert99 : certBlock hist99 row99 := by decide
private theorem f99 : Forced past99 v99 := by have e := block_sound cert99;rw [hrev99,show row99.map List.length=v99 by decide] at e;exact e
private def row100 : List (List ℕ) := [[], [1, 8, 2], [], [1], [], [1, 2, 6], [], [1, 4], [], [1], [26, 1], [], [1, 3], [2], [], [1], [2, 1]]
private def v100 : List ℕ := [0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2]
private def past101 := past100 ++ v100
private def hist101 := v100.reverse ++ hist100
private theorem hrev101 : hist101.reverse = past101 := by simp only [hist101,List.reverse_append,List.reverse_reverse,hrev100,past101]
private theorem cert100 : certBlock hist100 row100 := by decide
private theorem f100 : Forced past100 v100 := by have e := block_sound cert100;rw [hrev100,show row100.map List.length=v100 by decide] at e;exact e
private def tail101 : List ℕ := []
private theorem forced101 : Forced past101 tail101 := trivial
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
private theorem ForceTail : Forced (gHead++[2]) (Z.drop 9) := by
 rw [show (gHead++[2]) = past0 by rfl,show (Z.drop 9) = tail0 by rfl];exact forced0
#print axioms ForceTail
end OMA.S_oeis_a356677
