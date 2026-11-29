import UnitedLeft
namespace OMA.S_oeis_a356677
open private Z B big gHead certBlock block_sound Forced force_cat from UnitedLeft
set_option maxHeartbeats 4000000
set_option maxRecDepth 64000
private def pr256 : List ℕ := [0, 1, 0, 2, 0, 3, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0]
private def hr256 : List ℕ := [0, 1, 0, 2, 1, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 3, 0, 2, 0, 1, 0]
private theorem eq256 : hr256.reverse=pr256 := rfl
private def pr257 : List ℕ := [2, 0, 1, 2, 0, 2, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1]
private def hr257 : List ℕ := [1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 2, 0, 2, 1, 0, 2]
private theorem eq257 : hr257.reverse=pr257 := rfl
private def pr128 := pr256 ++ pr257
private def hr128 := hr257 ++ hr256
private theorem eq128 : hr128.reverse=pr128 := by simp only [hr128,List.reverse_append,eq256,eq257,pr128]
private def pr258 : List ℕ := [0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0]
private def hr258 : List ℕ := [0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 1, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0]
private theorem eq258 : hr258.reverse=pr258 := rfl
private def pr259 : List ℕ := [1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 2, 0]
private def hr259 : List ℕ := [0, 2, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1]
private theorem eq259 : hr259.reverse=pr259 := rfl
private def pr129 := pr258 ++ pr259
private def hr129 := hr259 ++ hr258
private theorem eq129 : hr129.reverse=pr129 := by simp only [hr129,List.reverse_append,eq258,eq259,pr129]
private def pr64 := pr128 ++ pr129
private def hr64 := hr129 ++ hr128
private theorem eq64 : hr64.reverse=pr64 := by simp only [hr64,List.reverse_append,eq128,eq129,pr64]
private def pr260 : List ℕ := [1, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0]
private def hr260 : List ℕ := [0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 1]
private theorem eq260 : hr260.reverse=pr260 := rfl
private def pr261 : List ℕ := [1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1]
private def hr261 : List ℕ := [1, 0, 2, 1, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 1]
private theorem eq261 : hr261.reverse=pr261 := rfl
private def pr130 := pr260 ++ pr261
private def hr130 := hr261 ++ hr260
private theorem eq130 : hr130.reverse=pr130 := by simp only [hr130,List.reverse_append,eq260,eq261,pr130]
private def pr262 : List ℕ := [0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1]
private def hr262 : List ℕ := [1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 1, 0, 1, 2, 0, 2, 1, 0, 2, 0]
private theorem eq262 : hr262.reverse=pr262 := rfl
private def pr263 : List ℕ := [2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 3, 0, 1, 0, 2, 0, 1, 0, 3]
private def hr263 : List ℕ := [3, 0, 1, 0, 2, 0, 1, 0, 3, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 2]
private theorem eq263 : hr263.reverse=pr263 := rfl
private def pr131 := pr262 ++ pr263
private def hr131 := hr263 ++ hr262
private theorem eq131 : hr131.reverse=pr131 := by simp only [hr131,List.reverse_append,eq262,eq263,pr131]
private def pr65 := pr130 ++ pr131
private def hr65 := hr131 ++ hr130
private theorem eq65 : hr65.reverse=pr65 := by simp only [hr65,List.reverse_append,eq130,eq131,pr65]
private def pr32 := pr64 ++ pr65
private def hr32 := hr65 ++ hr64
private theorem eq32 : hr32.reverse=pr32 := by simp only [hr32,List.reverse_append,eq64,eq65,pr32]
private def pr264 : List ℕ := [0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 3, 0, 1, 0]
private def hr264 : List ℕ := [0, 1, 0, 3, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0]
private theorem eq264 : hr264.reverse=pr264 := rfl
private def pr265 : List ℕ := [2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1]
private def hr265 : List ℕ := [1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2]
private theorem eq265 : hr265.reverse=pr265 := rfl
private def pr132 := pr264 ++ pr265
private def hr132 := hr265 ++ hr264
private theorem eq132 : hr132.reverse=pr132 := by simp only [hr132,List.reverse_append,eq264,eq265,pr132]
private def pr266 : List ℕ := [0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 2, 0, 2, 1, 0]
private def hr266 : List ℕ := [0, 1, 2, 0, 2, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0]
private theorem eq266 : hr266.reverse=pr266 := rfl
private def pr267 : List ℕ := [1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 2, 3, 0, 1, 0, 2, 0, 1, 0]
private def hr267 : List ℕ := [0, 1, 0, 2, 0, 1, 0, 3, 2, 0, 2, 1, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1]
private theorem eq267 : hr267.reverse=pr267 := rfl
private def pr133 := pr266 ++ pr267
private def hr133 := hr267 ++ hr266
private theorem eq133 : hr133.reverse=pr133 := by simp only [hr133,List.reverse_append,eq266,eq267,pr133]
private def pr66 := pr132 ++ pr133
private def hr66 := hr133 ++ hr132
private theorem eq66 : hr66.reverse=pr66 := by simp only [hr66,List.reverse_append,eq132,eq133,pr66]
private def pr268 : List ℕ := [3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0]
private def hr268 : List ℕ := [0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 3]
private theorem eq268 : hr268.reverse=pr268 := rfl
private def pr269 : List ℕ := [1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1]
private def hr269 : List ℕ := [1, 0, 2, 1, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 1]
private theorem eq269 : hr269.reverse=pr269 := rfl
private def pr134 := pr268 ++ pr269
private def hr134 := hr269 ++ hr268
private theorem eq134 : hr134.reverse=pr134 := by simp only [hr134,List.reverse_append,eq268,eq269,pr134]
private def pr270 : List ℕ := [0, 2, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2]
private def hr270 : List ℕ := [2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 2, 0]
private theorem eq270 : hr270.reverse=pr270 := rfl
private def pr271 : List ℕ := [0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2]
private def hr271 : List ℕ := [2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0]
private theorem eq271 : hr271.reverse=pr271 := rfl
private def pr135 := pr270 ++ pr271
private def hr135 := hr271 ++ hr270
private theorem eq135 : hr135.reverse=pr135 := by simp only [hr135,List.reverse_append,eq270,eq271,pr135]
private def pr67 := pr134 ++ pr135
private def hr67 := hr135 ++ hr134
private theorem eq67 : hr67.reverse=pr67 := by simp only [hr67,List.reverse_append,eq134,eq135,pr67]
private def pr33 := pr66 ++ pr67
private def hr33 := hr67 ++ hr66
private theorem eq33 : hr33.reverse=pr33 := by simp only [hr33,List.reverse_append,eq66,eq67,pr33]
private def pr16 := pr32 ++ pr33
private def hr16 := hr33 ++ hr32
private theorem eq16 : hr16.reverse=pr16 := by simp only [hr16,List.reverse_append,eq32,eq33,pr16]
private def pr272 : List ℕ := [0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0]
private def hr272 : List ℕ := [0, 1, 0, 3, 1, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 2, 1, 0]
private theorem eq272 : hr272.reverse=pr272 := rfl
private def pr273 : List ℕ := [2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2]
private def hr273 : List ℕ := [2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2]
private theorem eq273 : hr273.reverse=pr273 := rfl
private def pr136 := pr272 ++ pr273
private def hr136 := hr273 ++ hr272
private theorem eq136 : hr136.reverse=pr136 := by simp only [hr136,List.reverse_append,eq272,eq273,pr136]
private def pr274 : List ℕ := [0, 2, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0]
private def hr274 : List ℕ := [0, 2, 1, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 2, 0]
private theorem eq274 : hr274.reverse=pr274 := rfl
private def pr275 : List ℕ := [1, 0, 2, 0, 1, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0]
private def hr275 : List ℕ := [0, 1, 0, 3, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 2, 1, 0, 2, 0, 1]
private theorem eq275 : hr275.reverse=pr275 := rfl
private def pr137 := pr274 ++ pr275
private def hr137 := hr275 ++ hr274
private theorem eq137 : hr137.reverse=pr137 := by simp only [hr137,List.reverse_append,eq274,eq275,pr137]
private def pr68 := pr136 ++ pr137
private def hr68 := hr137 ++ hr136
private theorem eq68 : hr68.reverse=pr68 := by simp only [hr68,List.reverse_append,eq136,eq137,pr68]
private def pr276 : List ℕ := [3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1]
private def hr276 : List ℕ := [1, 0, 3, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3]
private theorem eq276 : hr276.reverse=pr276 := rfl
private def pr277 : List ℕ := [0, 3, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 3, 0, 1]
private def hr277 : List ℕ := [1, 0, 3, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 2, 1, 0, 2, 0, 3, 0]
private theorem eq277 : hr277.reverse=pr277 := rfl
private def pr138 := pr276 ++ pr277
private def hr138 := hr277 ++ hr276
private theorem eq138 : hr138.reverse=pr138 := by simp only [hr138,List.reverse_append,eq276,eq277,pr138]
private def pr278 : List ℕ := [0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1]
private def hr278 : List ℕ := [1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0]
private theorem eq278 : hr278.reverse=pr278 := rfl
private def pr279 : List ℕ := [2, 0, 2, 1, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1]
private def hr279 : List ℕ := [1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 1, 0, 1, 2, 0, 2]
private theorem eq279 : hr279.reverse=pr279 := rfl
private def pr139 := pr278 ++ pr279
private def hr139 := hr279 ++ hr278
private theorem eq139 : hr139.reverse=pr139 := by simp only [hr139,List.reverse_append,eq278,eq279,pr139]
private def pr69 := pr138 ++ pr139
private def hr69 := hr139 ++ hr138
private theorem eq69 : hr69.reverse=pr69 := by simp only [hr69,List.reverse_append,eq138,eq139,pr69]
private def pr34 := pr68 ++ pr69
private def hr34 := hr69 ++ hr68
private theorem eq34 : hr34.reverse=pr34 := by simp only [hr34,List.reverse_append,eq68,eq69,pr34]
private def pr280 : List ℕ := [0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 1]
private def hr280 : List ℕ := [1, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0]
private theorem eq280 : hr280.reverse=pr280 := rfl
private def pr281 : List ℕ := [0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0]
private def hr281 : List ℕ := [0, 1, 0, 2, 0, 1, 0, 3, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 2, 1, 0, 2, 0]
private theorem eq281 : hr281.reverse=pr281 := rfl
private def pr140 := pr280 ++ pr281
private def hr140 := hr281 ++ hr280
private theorem eq140 : hr140.reverse=pr140 := by simp only [hr140,List.reverse_append,eq280,eq281,pr140]
private def pr282 : List ℕ := [3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0]
private def hr282 : List ℕ := [0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 3]
private theorem eq282 : hr282.reverse=pr282 := rfl
private def pr283 : List ℕ := [1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1]
private def hr283 : List ℕ := [1, 0, 2, 1, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 1]
private theorem eq283 : hr283.reverse=pr283 := rfl
private def pr141 := pr282 ++ pr283
private def hr141 := hr283 ++ hr282
private theorem eq141 : hr141.reverse=pr141 := by simp only [hr141,List.reverse_append,eq282,eq283,pr141]
private def pr70 := pr140 ++ pr141
private def hr70 := hr141 ++ hr140
private theorem eq70 : hr70.reverse=pr70 := by simp only [hr70,List.reverse_append,eq140,eq141,pr70]
private def pr284 : List ℕ := [0, 2, 0, 1, 2, 0, 2, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2]
private def hr284 : List ℕ := [2, 0, 2, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 2, 0, 2, 1, 0, 2, 0]
private theorem eq284 : hr284.reverse=pr284 := rfl
private def pr285 : List ℕ := [1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2]
private def hr285 : List ℕ := [2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1]
private theorem eq285 : hr285.reverse=pr285 := rfl
private def pr142 := pr284 ++ pr285
private def hr142 := hr285 ++ hr284
private theorem eq142 : hr142.reverse=pr142 := by simp only [hr142,List.reverse_append,eq284,eq285,pr142]
private def pr286 : List ℕ := [0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0]
private def hr286 : List ℕ := [0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0]
private theorem eq286 : hr286.reverse=pr286 := rfl
private def pr287 : List ℕ := [2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 3, 0, 1, 0, 2]
private def hr287 : List ℕ := [2, 0, 1, 0, 3, 0, 1, 0, 2, 1, 0, 1, 2, 0, 2, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2]
private theorem eq287 : hr287.reverse=pr287 := rfl
private def pr143 := pr286 ++ pr287
private def hr143 := hr287 ++ hr286
private theorem eq143 : hr143.reverse=pr143 := by simp only [hr143,List.reverse_append,eq286,eq287,pr143]
private def pr71 := pr142 ++ pr143
private def hr71 := hr143 ++ hr142
private theorem eq71 : hr71.reverse=pr71 := by simp only [hr71,List.reverse_append,eq142,eq143,pr71]
private def pr35 := pr70 ++ pr71
private def hr35 := hr71 ++ hr70
private theorem eq35 : hr35.reverse=pr35 := by simp only [hr35,List.reverse_append,eq70,eq71,pr35]
private def pr17 := pr34 ++ pr35
private def hr17 := hr35 ++ hr34
private theorem eq17 : hr17.reverse=pr17 := by simp only [hr17,List.reverse_append,eq34,eq35,pr17]
private def pr8 := pr16 ++ pr17
private def hr8 := hr17 ++ hr16
private theorem eq8 : hr8.reverse=pr8 := by simp only [hr8,List.reverse_append,eq16,eq17,pr8]
private def pr288 : List ℕ := [0, 1, 0, 3, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0]
private def hr288 : List ℕ := [0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 3, 0, 1, 0]
private theorem eq288 : hr288.reverse=pr288 := rfl
private def pr289 : List ℕ := [1, 2, 0, 2, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1]
private def hr289 : List ℕ := [1, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 2, 0, 2, 1]
private theorem eq289 : hr289.reverse=pr289 := rfl
private def pr144 := pr288 ++ pr289
private def hr144 := hr289 ++ hr288
private theorem eq144 : hr144.reverse=pr144 := by simp only [hr144,List.reverse_append,eq288,eq289,pr144]
private def pr290 : List ℕ := [2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0]
private def hr290 : List ℕ := [0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 1, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2]
private theorem eq290 : hr290.reverse=pr290 := rfl
private def pr291 : List ℕ := [2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0]
private def hr291 : List ℕ := [0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 2, 1, 0, 2]
private theorem eq291 : hr291.reverse=pr291 := rfl
private def pr145 := pr290 ++ pr291
private def hr145 := hr291 ++ hr290
private theorem eq145 : hr145.reverse=pr145 := by simp only [hr145,List.reverse_append,eq290,eq291,pr145]
private def pr72 := pr144 ++ pr145
private def hr72 := hr145 ++ hr144
private theorem eq72 : hr72.reverse=pr72 := by simp only [hr72,List.reverse_append,eq144,eq145,pr72]
private def pr292 : List ℕ := [2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 3]
private def hr292 : List ℕ := [3, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2]
private theorem eq292 : hr292.reverse=pr292 := rfl
private def pr293 : List ℕ := [0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2]
private def hr293 : List ℕ := [2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0]
private theorem eq293 : hr293.reverse=pr293 := rfl
private def pr146 := pr292 ++ pr293
private def hr146 := hr293 ++ hr292
private theorem eq146 : hr146.reverse=pr146 := by simp only [hr146,List.reverse_append,eq292,eq293,pr146]
private def pr294 : List ℕ := [0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0]
private def hr294 : List ℕ := [0, 2, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 1, 0, 1, 2, 0, 2, 1, 0]
private theorem eq294 : hr294.reverse=pr294 := rfl
private def pr295 : List ℕ := [2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1]
private def hr295 : List ℕ := [1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2]
private theorem eq295 : hr295.reverse=pr295 := rfl
private def pr147 := pr294 ++ pr295
private def hr147 := hr295 ++ hr294
private theorem eq147 : hr147.reverse=pr147 := by simp only [hr147,List.reverse_append,eq294,eq295,pr147]
private def pr73 := pr146 ++ pr147
private def hr73 := hr147 ++ hr146
private theorem eq73 : hr73.reverse=pr73 := by simp only [hr73,List.reverse_append,eq146,eq147,pr73]
private def pr36 := pr72 ++ pr73
private def hr36 := hr73 ++ hr72
private theorem eq36 : hr36.reverse=pr36 := by simp only [hr36,List.reverse_append,eq72,eq73,pr36]
private def pr296 : List ℕ := [0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 3, 0, 1, 0, 2, 0]
private def hr296 : List ℕ := [0, 2, 0, 1, 0, 3, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 2, 1, 0, 2, 0]
private theorem eq296 : hr296.reverse=pr296 := rfl
private def pr297 : List ℕ := [1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2]
private def hr297 : List ℕ := [2, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 3, 0, 1]
private theorem eq297 : hr297.reverse=pr297 := rfl
private def pr148 := pr296 ++ pr297
private def hr148 := hr297 ++ hr296
private theorem eq148 : hr148.reverse=pr148 := by simp only [hr148,List.reverse_append,eq296,eq297,pr148]
private def pr298 : List ℕ := [0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2]
private def hr298 : List ℕ := [2, 1, 0, 1, 2, 0, 2, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 3, 0, 1, 0]
private theorem eq298 : hr298.reverse=pr298 := rfl
private def pr299 : List ℕ := [0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 2, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0]
private def hr299 : List ℕ := [0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 2, 0, 2, 1, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0]
private theorem eq299 : hr299.reverse=pr299 := rfl
private def pr149 := pr298 ++ pr299
private def hr149 := hr299 ++ hr298
private theorem eq149 : hr149.reverse=pr149 := by simp only [hr149,List.reverse_append,eq298,eq299,pr149]
private def pr74 := pr148 ++ pr149
private def hr74 := hr149 ++ hr148
private theorem eq74 : hr74.reverse=pr74 := by simp only [hr74,List.reverse_append,eq148,eq149,pr74]
private def pr300 : List ℕ := [1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3]
private def hr300 : List ℕ := [3, 1, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1]
private theorem eq300 : hr300.reverse=pr300 := rfl
private def pr301 : List ℕ := [0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2]
private def hr301 : List ℕ := [2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0]
private theorem eq301 : hr301.reverse=pr301 := rfl
private def pr150 := pr300 ++ pr301
private def hr150 := hr301 ++ hr300
private theorem eq150 : hr150.reverse=pr150 := by simp only [hr150,List.reverse_append,eq300,eq301,pr150]
private def pr302 : List ℕ := [0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2]
private def hr302 : List ℕ := [2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0]
private theorem eq302 : hr302.reverse=pr302 := rfl
private def pr303 : List ℕ := [1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2]
private def hr303 : List ℕ := [2, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1]
private theorem eq303 : hr303.reverse=pr303 := rfl
private def pr151 := pr302 ++ pr303
private def hr151 := hr303 ++ hr302
private theorem eq151 : hr151.reverse=pr151 := by simp only [hr151,List.reverse_append,eq302,eq303,pr151]
private def pr75 := pr150 ++ pr151
private def hr75 := hr151 ++ hr150
private theorem eq75 : hr75.reverse=pr75 := by simp only [hr75,List.reverse_append,eq150,eq151,pr75]
private def pr37 := pr74 ++ pr75
private def hr37 := hr75 ++ hr74
private theorem eq37 : hr37.reverse=pr37 := by simp only [hr37,List.reverse_append,eq74,eq75,pr37]
private def pr18 := pr36 ++ pr37
private def hr18 := hr37 ++ hr36
private theorem eq18 : hr18.reverse=pr18 := by simp only [hr18,List.reverse_append,eq36,eq37,pr18]
private def pr304 : List ℕ := [0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0, 2, 0, 1]
private def hr304 : List ℕ := [1, 0, 2, 0, 1, 0, 3, 1, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0]
private theorem eq304 : hr304.reverse=pr304 := rfl
private def pr305 : List ℕ := [0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 3]
private def hr305 : List ℕ := [3, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 3, 0]
private theorem eq305 : hr305.reverse=pr305 := rfl
private def pr152 := pr304 ++ pr305
private def hr152 := hr305 ++ hr304
private theorem eq152 : hr152.reverse=pr152 := by simp only [hr152,List.reverse_append,eq304,eq305,pr152]
private def pr306 : List ℕ := [0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2]
private def hr306 : List ℕ := [2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0]
private theorem eq306 : hr306.reverse=pr306 := rfl
private def pr307 : List ℕ := [0, 1, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2]
private def hr307 : List ℕ := [2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 2, 1, 0]
private theorem eq307 : hr307.reverse=pr307 := rfl
private def pr153 := pr306 ++ pr307
private def hr153 := hr307 ++ hr306
private theorem eq153 : hr153.reverse=pr153 := by simp only [hr153,List.reverse_append,eq306,eq307,pr153]
private def pr76 := pr152 ++ pr153
private def hr76 := hr153 ++ hr152
private theorem eq76 : hr76.reverse=pr76 := by simp only [hr76,List.reverse_append,eq152,eq153,pr76]
private def pr308 : List ℕ := [0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0]
private def hr308 : List ℕ := [0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 2, 0, 1, 0]
private theorem eq308 : hr308.reverse=pr308 := rfl
private def pr309 : List ℕ := [2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 3, 0, 1, 0, 2, 0]
private def hr309 : List ℕ := [0, 2, 0, 1, 0, 3, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 2, 1, 0, 2]
private theorem eq309 : hr309.reverse=pr309 := rfl
private def pr154 := pr308 ++ pr309
private def hr154 := hr309 ++ hr308
private theorem eq154 : hr154.reverse=pr154 := by simp only [hr154,List.reverse_append,eq308,eq309,pr154]
private def pr310 : List ℕ := [1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2]
private def hr310 : List ℕ := [2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 3, 0, 1]
private theorem eq310 : hr310.reverse=pr310 := rfl
private def pr311 : List ℕ := [1, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2]
private def hr311 : List ℕ := [2, 1, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 1, 0, 1]
private theorem eq311 : hr311.reverse=pr311 := rfl
private def pr155 := pr310 ++ pr311
private def hr155 := hr311 ++ hr310
private theorem eq155 : hr155.reverse=pr155 := by simp only [hr155,List.reverse_append,eq310,eq311,pr155]
private def pr77 := pr154 ++ pr155
private def hr77 := hr155 ++ hr154
private theorem eq77 : hr77.reverse=pr77 := by simp only [hr77,List.reverse_append,eq154,eq155,pr77]
private def pr38 := pr76 ++ pr77
private def hr38 := hr77 ++ hr76
private theorem eq38 : hr38.reverse=pr38 := by simp only [hr38,List.reverse_append,eq76,eq77,pr38]
private def pr312 : List ℕ := [0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0]
private def hr312 : List ℕ := [0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0]
private theorem eq312 : hr312.reverse=pr312 := rfl
private def pr313 : List ℕ := [1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1]
private def hr313 : List ℕ := [1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 2, 1]
private theorem eq313 : hr313.reverse=pr313 := rfl
private def pr156 := pr312 ++ pr313
private def hr156 := hr313 ++ hr312
private theorem eq156 : hr156.reverse=pr156 := by simp only [hr156,List.reverse_append,eq312,eq313,pr156]
private def pr314 : List ℕ := [0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0]
private def hr314 : List ℕ := [0, 3, 1, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 2, 1, 0, 2, 0]
private theorem eq314 : hr314.reverse=pr314 := rfl
private def pr315 : List ℕ := [1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0]
private def hr315 : List ℕ := [0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1]
private theorem eq315 : hr315.reverse=pr315 := rfl
private def pr157 := pr314 ++ pr315
private def hr157 := hr315 ++ hr314
private theorem eq157 : hr157.reverse=pr157 := by simp only [hr157,List.reverse_append,eq314,eq315,pr157]
private def pr78 := pr156 ++ pr157
private def hr78 := hr157 ++ hr156
private theorem eq78 : hr78.reverse=pr78 := by simp only [hr78,List.reverse_append,eq156,eq157,pr78]
private def pr316 : List ℕ := [1, 2, 0, 2, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1]
private def hr316 : List ℕ := [1, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 2, 0, 2, 1]
private theorem eq316 : hr316.reverse=pr316 := rfl
private def pr317 : List ℕ := [2, 0, 1, 0, 2, 0, 1, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0]
private def hr317 : List ℕ := [0, 3, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 2, 1, 0, 2, 0, 1, 0, 2]
private theorem eq317 : hr317.reverse=pr317 := rfl
private def pr158 := pr316 ++ pr317
private def hr158 := hr317 ++ hr316
private theorem eq158 : hr158.reverse=pr158 := by simp only [hr158,List.reverse_append,eq316,eq317,pr158]
private def pr318 : List ℕ := [1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3]
private def hr318 : List ℕ := [3, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1]
private theorem eq318 : hr318.reverse=pr318 := rfl
private def pr319 : List ℕ := [0, 1, 0, 3, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0]
private def hr319 : List ℕ := [0, 3, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 1, 0, 1, 2, 0, 2, 1, 0, 2, 0, 3, 0, 1, 0]
private theorem eq319 : hr319.reverse=pr319 := rfl
private def pr159 := pr318 ++ pr319
private def hr159 := hr319 ++ hr318
private theorem eq159 : hr159.reverse=pr159 := by simp only [hr159,List.reverse_append,eq318,eq319,pr159]
private def pr79 := pr158 ++ pr159
private def hr79 := hr159 ++ hr158
private theorem eq79 : hr79.reverse=pr79 := by simp only [hr79,List.reverse_append,eq158,eq159,pr79]
private def pr39 := pr78 ++ pr79
private def hr39 := hr79 ++ hr78
private theorem eq39 : hr39.reverse=pr39 := by simp only [hr39,List.reverse_append,eq78,eq79,pr39]
private def pr19 := pr38 ++ pr39
private def hr19 := hr39 ++ hr38
private theorem eq19 : hr19.reverse=pr19 := by simp only [hr19,List.reverse_append,eq38,eq39,pr19]
private def pr9 := pr18 ++ pr19
private def hr9 := hr19 ++ hr18
private theorem eq9 : hr9.reverse=pr9 := by simp only [hr9,List.reverse_append,eq18,eq19,pr9]
private def pr4 := pr8 ++ pr9
private def hr4 := hr9 ++ hr8
private theorem eq4 : hr4.reverse=pr4 := by simp only [hr4,List.reverse_append,eq8,eq9,pr4]
private def pr320 : List ℕ := [1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3]
private def hr320 : List ℕ := [3, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1]
private theorem eq320 : hr320.reverse=pr320 := rfl
private def pr321 : List ℕ := [0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1]
private def hr321 : List ℕ := [1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0]
private theorem eq321 : hr321.reverse=pr321 := rfl
private def pr160 := pr320 ++ pr321
private def hr160 := hr321 ++ hr320
private theorem eq160 : hr160.reverse=pr160 := by simp only [hr160,List.reverse_append,eq320,eq321,pr160]
private def pr322 : List ℕ := [0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2]
private def hr322 : List ℕ := [2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0]
private theorem eq322 : hr322.reverse=pr322 := rfl
private def pr323 : List ℕ := [0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0]
private def hr323 : List ℕ := [0, 1, 0, 3, 1, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 2, 1, 0]
private theorem eq323 : hr323.reverse=pr323 := rfl
private def pr161 := pr322 ++ pr323
private def hr161 := hr323 ++ hr322
private theorem eq161 : hr161.reverse=pr161 := by simp only [hr161,List.reverse_append,eq322,eq323,pr161]
private def pr80 := pr160 ++ pr161
private def hr80 := hr161 ++ hr160
private theorem eq80 : hr80.reverse=pr80 := by simp only [hr80,List.reverse_append,eq160,eq161,pr80]
private def pr324 : List ℕ := [2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2]
private def hr324 : List ℕ := [2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2]
private theorem eq324 : hr324.reverse=pr324 := rfl
private def pr325 : List ℕ := [0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1]
private def hr325 : List ℕ := [1, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0]
private theorem eq325 : hr325.reverse=pr325 := rfl
private def pr162 := pr324 ++ pr325
private def hr162 := hr325 ++ hr324
private theorem eq162 : hr162.reverse=pr162 := by simp only [hr162,List.reverse_append,eq324,eq325,pr162]
private def pr326 : List ℕ := [2, 0, 1, 0, 2, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2]
private def hr326 : List ℕ := [2, 0, 2, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 1, 0, 2, 0, 1, 0, 2]
private theorem eq326 : hr326.reverse=pr326 := rfl
private def pr327 : List ℕ := [1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3]
private def hr327 : List ℕ := [3, 0, 1, 0, 2, 0, 1, 0, 3, 1, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1]
private theorem eq327 : hr327.reverse=pr327 := rfl
private def pr163 := pr326 ++ pr327
private def hr163 := hr327 ++ hr326
private theorem eq163 : hr163.reverse=pr163 := by simp only [hr163,List.reverse_append,eq326,eq327,pr163]
private def pr81 := pr162 ++ pr163
private def hr81 := hr163 ++ hr162
private theorem eq81 : hr81.reverse=pr81 := by simp only [hr81,List.reverse_append,eq162,eq163,pr81]
private def pr40 := pr80 ++ pr81
private def hr40 := hr81 ++ hr80
private theorem eq40 : hr40.reverse=pr40 := by simp only [hr40,List.reverse_append,eq80,eq81,pr40]
private def pr328 : List ℕ := [0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 3, 0, 1]
private def hr328 : List ℕ := [1, 0, 3, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0]
private theorem eq328 : hr328.reverse=pr328 := rfl
private def pr329 : List ℕ := [0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1]
private def hr329 : List ℕ := [1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0]
private theorem eq329 : hr329.reverse=pr329 := rfl
private def pr164 := pr328 ++ pr329
private def hr164 := hr329 ++ hr328
private theorem eq164 : hr164.reverse=pr164 := by simp only [hr164,List.reverse_append,eq328,eq329,pr164]
private def pr330 : List ℕ := [2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1]
private def hr330 : List ℕ := [1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 2]
private theorem eq330 : hr330.reverse=pr330 := rfl
private def pr331 : List ℕ := [0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0]
private def hr331 : List ℕ := [0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 2, 0]
private theorem eq331 : hr331.reverse=pr331 := rfl
private def pr165 := pr330 ++ pr331
private def hr165 := hr331 ++ hr330
private theorem eq165 : hr165.reverse=pr165 := by simp only [hr165,List.reverse_append,eq330,eq331,pr165]
private def pr82 := pr164 ++ pr165
private def hr82 := hr165 ++ hr164
private theorem eq82 : hr82.reverse=pr82 := by simp only [hr82,List.reverse_append,eq164,eq165,pr82]
private def pr332 : List ℕ := [1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 2, 3, 0]
private def hr332 : List ℕ := [0, 3, 2, 0, 2, 1, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 2, 1]
private theorem eq332 : hr332.reverse=pr332 := rfl
private def pr333 : List ℕ := [1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0]
private def hr333 : List ℕ := [0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1]
private theorem eq333 : hr333.reverse=pr333 := rfl
private def pr166 := pr332 ++ pr333
private def hr166 := hr333 ++ hr332
private theorem eq166 : hr166.reverse=pr166 := by simp only [hr166,List.reverse_append,eq332,eq333,pr166]
private def pr334 : List ℕ := [1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2]
private def hr334 : List ℕ := [2, 0, 2, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 1, 0, 1, 2, 0, 2, 1]
private theorem eq334 : hr334.reverse=pr334 := rfl
private def pr335 : List ℕ := [1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0]
private def hr335 : List ℕ := [0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1]
private theorem eq335 : hr335.reverse=pr335 := rfl
private def pr167 := pr334 ++ pr335
private def hr167 := hr335 ++ hr334
private theorem eq167 : hr167.reverse=pr167 := by simp only [hr167,List.reverse_append,eq334,eq335,pr167]
private def pr83 := pr166 ++ pr167
private def hr83 := hr167 ++ hr166
private theorem eq83 : hr83.reverse=pr83 := by simp only [hr83,List.reverse_append,eq166,eq167,pr83]
private def pr41 := pr82 ++ pr83
private def hr41 := hr83 ++ hr82
private theorem eq41 : hr41.reverse=pr41 := by simp only [hr41,List.reverse_append,eq82,eq83,pr41]
private def pr20 := pr40 ++ pr41
private def hr20 := hr41 ++ hr40
private theorem eq20 : hr20.reverse=pr20 := by simp only [hr20,List.reverse_append,eq40,eq41,pr20]
private def pr336 : List ℕ := [1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 3, 0, 1, 0, 2, 0, 1]
private def hr336 : List ℕ := [1, 0, 2, 0, 1, 0, 3, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1]
private theorem eq336 : hr336.reverse=pr336 := rfl
private def pr337 : List ℕ := [0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1]
private def hr337 : List ℕ := [1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 3, 0]
private theorem eq337 : hr337.reverse=pr337 := rfl
private def pr168 := pr336 ++ pr337
private def hr168 := hr337 ++ hr336
private theorem eq168 : hr168.reverse=pr168 := by simp only [hr168,List.reverse_append,eq336,eq337,pr168]
private def pr338 : List ℕ := [0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0]
private def hr338 : List ℕ := [0, 2, 1, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 1, 0]
private theorem eq338 : hr338.reverse=pr338 := rfl
private def pr339 : List ℕ := [1, 0, 2, 0, 1, 2, 0, 2, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0]
private def hr339 : List ℕ := [0, 2, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 2, 0, 2, 1, 0, 2, 0, 1]
private theorem eq339 : hr339.reverse=pr339 := rfl
private def pr169 := pr338 ++ pr339
private def hr169 := hr339 ++ hr338
private theorem eq169 : hr169.reverse=pr169 := by simp only [hr169,List.reverse_append,eq338,eq339,pr169]
private def pr84 := pr168 ++ pr169
private def hr84 := hr169 ++ hr168
private theorem eq84 : hr84.reverse=pr84 := by simp only [hr84,List.reverse_append,eq168,eq169,pr84]
private def pr340 : List ℕ := [2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0]
private def hr340 : List ℕ := [0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2]
private theorem eq340 : hr340.reverse=pr340 := rfl
private def pr341 : List ℕ := [2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1]
private def hr341 : List ℕ := [1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2]
private theorem eq341 : hr341.reverse=pr341 := rfl
private def pr170 := pr340 ++ pr341
private def hr170 := hr341 ++ hr340
private theorem eq170 : hr170.reverse=pr170 := by simp only [hr170,List.reverse_append,eq340,eq341,pr170]
private def pr342 : List ℕ := [0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1]
private def hr342 : List ℕ := [1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 2, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0]
private theorem eq342 : hr342.reverse=pr342 := rfl
private def pr343 : List ℕ := [2, 0, 2, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2]
private def hr343 : List ℕ := [2, 1, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 2, 0, 2]
private theorem eq343 : hr343.reverse=pr343 := rfl
private def pr171 := pr342 ++ pr343
private def hr171 := hr343 ++ hr342
private theorem eq171 : hr171.reverse=pr171 := by simp only [hr171,List.reverse_append,eq342,eq343,pr171]
private def pr85 := pr170 ++ pr171
private def hr85 := hr171 ++ hr170
private theorem eq85 : hr85.reverse=pr85 := by simp only [hr85,List.reverse_append,eq170,eq171,pr85]
private def pr42 := pr84 ++ pr85
private def hr42 := hr85 ++ hr84
private theorem eq42 : hr42.reverse=pr42 := by simp only [hr42,List.reverse_append,eq84,eq85,pr42]
private def pr344 : List ℕ := [0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2]
private def hr344 : List ℕ := [2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 1, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0]
private theorem eq344 : hr344.reverse=pr344 := rfl
private def pr345 : List ℕ := [0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2]
private def hr345 : List ℕ := [2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 2, 1, 0]
private theorem eq345 : hr345.reverse=pr345 := rfl
private def pr172 := pr344 ++ pr345
private def hr172 := hr345 ++ hr344
private theorem eq172 : hr172.reverse=pr172 := by simp only [hr172,List.reverse_append,eq344,eq345,pr172]
private def pr346 : List ℕ := [1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 3, 0]
private def hr346 : List ℕ := [0, 3, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1]
private theorem eq346 : hr346.reverse=pr346 := rfl
private def pr347 : List ℕ := [1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0]
private def hr347 : List ℕ := [0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1]
private theorem eq347 : hr347.reverse=pr347 := rfl
private def pr173 := pr346 ++ pr347
private def hr173 := hr347 ++ hr346
private theorem eq173 : hr173.reverse=pr173 := by simp only [hr173,List.reverse_append,eq346,eq347,pr173]
private def pr86 := pr172 ++ pr173
private def hr86 := hr173 ++ hr172
private theorem eq86 : hr86.reverse=pr86 := by simp only [hr86,List.reverse_append,eq172,eq173,pr86]
private def pr348 : List ℕ := [1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2]
private def hr348 : List ℕ := [2, 0, 2, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 1, 0, 1, 2, 0, 2, 1]
private theorem eq348 : hr348.reverse=pr348 := rfl
private def pr349 : List ℕ := [1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0]
private def hr349 : List ℕ := [0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1]
private theorem eq349 : hr349.reverse=pr349 := rfl
private def pr174 := pr348 ++ pr349
private def hr174 := hr349 ++ hr348
private theorem eq174 : hr174.reverse=pr174 := by simp only [hr174,List.reverse_append,eq348,eq349,pr174]
private def pr350 : List ℕ := [2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 3, 0, 1, 0, 2, 0, 1]
private def hr350 : List ℕ := [1, 0, 2, 0, 1, 0, 3, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 2, 1, 0, 2]
private theorem eq350 : hr350.reverse=pr350 := rfl
private def pr351 : List ℕ := [0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1]
private def hr351 : List ℕ := [1, 0, 2, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 3, 0]
private theorem eq351 : hr351.reverse=pr351 := rfl
private def pr175 := pr350 ++ pr351
private def hr175 := hr351 ++ hr350
private theorem eq175 : hr175.reverse=pr175 := by simp only [hr175,List.reverse_append,eq350,eq351,pr175]
private def pr87 := pr174 ++ pr175
private def hr87 := hr175 ++ hr174
private theorem eq87 : hr87.reverse=pr87 := by simp only [hr87,List.reverse_append,eq174,eq175,pr87]
private def pr43 := pr86 ++ pr87
private def hr43 := hr87 ++ hr86
private theorem eq43 : hr43.reverse=pr43 := by simp only [hr43,List.reverse_append,eq86,eq87,pr43]
private def pr21 := pr42 ++ pr43
private def hr21 := hr43 ++ hr42
private theorem eq21 : hr21.reverse=pr21 := by simp only [hr21,List.reverse_append,eq42,eq43,pr21]
private def pr10 := pr20 ++ pr21
private def hr10 := hr21 ++ hr20
private theorem eq10 : hr10.reverse=pr10 := by simp only [hr10,List.reverse_append,eq20,eq21,pr10]
private def pr352 : List ℕ := [0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1]
private def hr352 : List ℕ := [1, 0, 2, 1, 0, 1, 2, 0, 2, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 3, 0]
private theorem eq352 : hr352.reverse=pr352 := rfl
private def pr353 : List ℕ := [0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1]
private def hr353 : List ℕ := [1, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0]
private theorem eq353 : hr353.reverse=pr353 := rfl
private def pr176 := pr352 ++ pr353
private def hr176 := hr353 ++ hr352
private theorem eq176 : hr176.reverse=pr176 := by simp only [hr176,List.reverse_append,eq352,eq353,pr176]
private def pr354 : List ℕ := [2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1]
private def hr354 : List ℕ := [1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2]
private theorem eq354 : hr354.reverse=pr354 := rfl
private def pr355 : List ℕ := [2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0, 2, 0]
private def hr355 : List ℕ := [0, 2, 0, 1, 0, 3, 1, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 2]
private theorem eq355 : hr355.reverse=pr355 := rfl
private def pr177 := pr354 ++ pr355
private def hr177 := hr355 ++ hr354
private theorem eq177 : hr177.reverse=pr177 := by simp only [hr177,List.reverse_append,eq354,eq355,pr177]
private def pr88 := pr176 ++ pr177
private def hr88 := hr177 ++ hr176
private theorem eq88 : hr88.reverse=pr88 := by simp only [hr88,List.reverse_append,eq176,eq177,pr88]
private def pr356 : List ℕ := [1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2]
private def hr356 : List ℕ := [2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 3, 0, 1]
private theorem eq356 : hr356.reverse=pr356 := rfl
private def pr357 : List ℕ := [1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0]
private def hr357 : List ℕ := [0, 2, 1, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1]
private theorem eq357 : hr357.reverse=pr357 := rfl
private def pr178 := pr356 ++ pr357
private def hr178 := hr357 ++ hr356
private theorem eq178 : hr178.reverse=pr178 := by simp only [hr178,List.reverse_append,eq356,eq357,pr178]
private def pr358 : List ℕ := [1, 0, 2, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0]
private def hr358 : List ℕ := [0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 1, 0, 2, 0, 1]
private theorem eq358 : hr358.reverse=pr358 := rfl
private def pr359 : List ℕ := [1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1]
private def hr359 : List ℕ := [1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 1, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1]
private theorem eq359 : hr359.reverse=pr359 := rfl
private def pr179 := pr358 ++ pr359
private def hr179 := hr359 ++ hr358
private theorem eq179 : hr179.reverse=pr179 := by simp only [hr179,List.reverse_append,eq358,eq359,pr179]
private def pr89 := pr178 ++ pr179
private def hr89 := hr179 ++ hr178
private theorem eq89 : hr89.reverse=pr89 := by simp only [hr89,List.reverse_append,eq178,eq179,pr89]
private def pr44 := pr88 ++ pr89
private def hr44 := hr89 ++ hr88
private theorem eq44 : hr44.reverse=pr44 := by simp only [hr44,List.reverse_append,eq88,eq89,pr44]
private def pr360 : List ℕ := [0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 3, 0, 1, 0, 2]
private def hr360 : List ℕ := [2, 0, 1, 0, 3, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 2, 1, 0, 2, 0]
private theorem eq360 : hr360.reverse=pr360 := rfl
private def pr361 : List ℕ := [0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0]
private def hr361 : List ℕ := [0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0]
private theorem eq361 : hr361.reverse=pr361 := rfl
private def pr180 := pr360 ++ pr361
private def hr180 := hr361 ++ hr360
private theorem eq180 : hr180.reverse=pr180 := by simp only [hr180,List.reverse_append,eq360,eq361,pr180]
private def pr362 : List ℕ := [3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2]
private def hr362 : List ℕ := [2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3]
private theorem eq362 : hr362.reverse=pr362 := rfl
private def pr363 : List ℕ := [0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 2]
private def hr363 : List ℕ := [2, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0]
private theorem eq363 : hr363.reverse=pr363 := rfl
private def pr181 := pr362 ++ pr363
private def hr181 := hr363 ++ hr362
private theorem eq181 : hr181.reverse=pr181 := by simp only [hr181,List.reverse_append,eq362,eq363,pr181]
private def pr90 := pr180 ++ pr181
private def hr90 := hr181 ++ hr180
private theorem eq90 : hr90.reverse=pr90 := by simp only [hr90,List.reverse_append,eq180,eq181,pr90]
private def pr364 : List ℕ := [0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 2, 3, 0, 1, 0]
private def hr364 : List ℕ := [0, 1, 0, 3, 2, 0, 2, 1, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0]
private theorem eq364 : hr364.reverse=pr364 := rfl
private def pr365 : List ℕ := [2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2]
private def hr365 : List ℕ := [2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2]
private theorem eq365 : hr365.reverse=pr365 := rfl
private def pr182 := pr364 ++ pr365
private def hr182 := hr365 ++ hr364
private theorem eq182 : hr182.reverse=pr182 := by simp only [hr182,List.reverse_append,eq364,eq365,pr182]
private def pr366 : List ℕ := [0, 2, 1, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0]
private def hr366 : List ℕ := [0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 1, 0, 1, 2, 0]
private theorem eq366 : hr366.reverse=pr366 := rfl
private def pr367 : List ℕ := [1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2]
private def hr367 : List ℕ := [2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1]
private theorem eq367 : hr367.reverse=pr367 := rfl
private def pr183 := pr366 ++ pr367
private def hr183 := hr367 ++ hr366
private theorem eq183 : hr183.reverse=pr183 := by simp only [hr183,List.reverse_append,eq366,eq367,pr183]
private def pr91 := pr182 ++ pr183
private def hr91 := hr183 ++ hr182
private theorem eq91 : hr91.reverse=pr91 := by simp only [hr91,List.reverse_append,eq182,eq183,pr91]
private def pr45 := pr90 ++ pr91
private def hr45 := hr91 ++ hr90
private theorem eq45 : hr45.reverse=pr45 := by simp only [hr45,List.reverse_append,eq90,eq91,pr45]
private def pr22 := pr44 ++ pr45
private def hr22 := hr45 ++ hr44
private theorem eq22 : hr22.reverse=pr22 := by simp only [hr22,List.reverse_append,eq44,eq45,pr22]
private def pr368 : List ℕ := [0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0]
private def hr368 : List ℕ := [0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 2, 1, 0]
private theorem eq368 : hr368.reverse=pr368 := rfl
private def pr369 : List ℕ := [1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3]
private def hr369 : List ℕ := [3, 1, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1]
private theorem eq369 : hr369.reverse=pr369 := rfl
private def pr184 := pr368 ++ pr369
private def hr184 := hr369 ++ hr368
private theorem eq184 : hr184.reverse=pr184 := by simp only [hr184,List.reverse_append,eq368,eq369,pr184]
private def pr370 : List ℕ := [0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2]
private def hr370 : List ℕ := [2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0]
private theorem eq370 : hr370.reverse=pr370 := rfl
private def pr371 : List ℕ := [0, 1, 2, 0, 2, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0]
private def hr371 : List ℕ := [0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 2, 0, 2, 1, 0]
private theorem eq371 : hr371.reverse=pr371 := rfl
private def pr185 := pr370 ++ pr371
private def hr185 := hr371 ++ hr370
private theorem eq185 : hr185.reverse=pr185 := by simp only [hr185,List.reverse_append,eq370,eq371,pr185]
private def pr92 := pr184 ++ pr185
private def hr92 := hr185 ++ hr184
private theorem eq92 : hr92.reverse=pr92 := by simp only [hr92,List.reverse_append,eq184,eq185,pr92]
private def pr372 : List ℕ := [1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3]
private def hr372 : List ℕ := [3, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1]
private theorem eq372 : hr372.reverse=pr372 := rfl
private def pr373 : List ℕ := [0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0]
private def hr373 : List ℕ := [0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0]
private theorem eq373 : hr373.reverse=pr373 := rfl
private def pr186 := pr372 ++ pr373
private def hr186 := hr373 ++ hr372
private theorem eq186 : hr186.reverse=pr186 := by simp only [hr186,List.reverse_append,eq372,eq373,pr186]
private def pr374 : List ℕ := [3, 0, 1, 0, 3, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2]
private def hr374 : List ℕ := [2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 2, 1, 0, 2, 0, 3, 0, 1, 0, 3]
private theorem eq374 : hr374.reverse=pr374 := rfl
private def pr375 : List ℕ := [3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0]
private def hr375 : List ℕ := [0, 1, 0, 2, 1, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3]
private theorem eq375 : hr375.reverse=pr375 := rfl
private def pr187 := pr374 ++ pr375
private def hr187 := hr375 ++ hr374
private theorem eq187 : hr187.reverse=pr187 := by simp only [hr187,List.reverse_append,eq374,eq375,pr187]
private def pr93 := pr186 ++ pr187
private def hr93 := hr187 ++ hr186
private theorem eq93 : hr93.reverse=pr93 := by simp only [hr93,List.reverse_append,eq186,eq187,pr93]
private def pr46 := pr92 ++ pr93
private def hr46 := hr93 ++ hr92
private theorem eq46 : hr46.reverse=pr46 := by simp only [hr46,List.reverse_append,eq92,eq93,pr46]
private def pr376 : List ℕ := [2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2]
private def hr376 : List ℕ := [2, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 1, 0, 1, 2, 0, 2, 1, 0, 2]
private theorem eq376 : hr376.reverse=pr376 := rfl
private def pr377 : List ℕ := [0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1]
private def hr377 : List ℕ := [1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0]
private theorem eq377 : hr377.reverse=pr377 := rfl
private def pr188 := pr376 ++ pr377
private def hr188 := hr377 ++ hr376
private theorem eq188 : hr188.reverse=pr188 := by simp only [hr188,List.reverse_append,eq376,eq377,pr188]
private def pr378 : List ℕ := [2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 3, 0, 1, 0, 2]
private def hr378 : List ℕ := [2, 0, 1, 0, 3, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2]
private theorem eq378 : hr378.reverse=pr378 := rfl
private def pr379 : List ℕ := [0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0]
private def hr379 : List ℕ := [0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0]
private theorem eq379 : hr379.reverse=pr379 := rfl
private def pr189 := pr378 ++ pr379
private def hr189 := hr379 ++ hr378
private theorem eq189 : hr189.reverse=pr189 := by simp only [hr189,List.reverse_append,eq378,eq379,pr189]
private def pr94 := pr188 ++ pr189
private def hr94 := hr189 ++ hr188
private theorem eq94 : hr94.reverse=pr94 := by simp only [hr94,List.reverse_append,eq188,eq189,pr94]
private def pr380 : List ℕ := [2, 1, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1]
private def hr380 : List ℕ := [1, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 1, 0, 1, 2]
private theorem eq380 : hr380.reverse=pr380 := rfl
private def pr381 : List ℕ := [2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1]
private def hr381 : List ℕ := [1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2]
private theorem eq381 : hr381.reverse=pr381 := rfl
private def pr190 := pr380 ++ pr381
private def hr190 := hr381 ++ hr380
private theorem eq190 : hr190.reverse=pr190 := by simp only [hr190,List.reverse_append,eq380,eq381,pr190]
private def pr382 : List ℕ := [2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0]
private def hr382 : List ℕ := [0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 2]
private theorem eq382 : hr382.reverse=pr382 := rfl
private def pr383 : List ℕ := [1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0]
private def hr383 : List ℕ := [0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1]
private theorem eq383 : hr383.reverse=pr383 := rfl
private def pr191 := pr382 ++ pr383
private def hr191 := hr383 ++ hr382
private theorem eq191 : hr191.reverse=pr191 := by simp only [hr191,List.reverse_append,eq382,eq383,pr191]
private def pr95 := pr190 ++ pr191
private def hr95 := hr191 ++ hr190
private theorem eq95 : hr95.reverse=pr95 := by simp only [hr95,List.reverse_append,eq190,eq191,pr95]
private def pr47 := pr94 ++ pr95
private def hr47 := hr95 ++ hr94
private theorem eq47 : hr47.reverse=pr47 := by simp only [hr47,List.reverse_append,eq94,eq95,pr47]
private def pr23 := pr46 ++ pr47
private def hr23 := hr47 ++ hr46
private theorem eq23 : hr23.reverse=pr23 := by simp only [hr23,List.reverse_append,eq46,eq47,pr23]
private def pr11 := pr22 ++ pr23
private def hr11 := hr23 ++ hr22
private theorem eq11 : hr11.reverse=pr11 := by simp only [hr11,List.reverse_append,eq22,eq23,pr11]
private def pr5 := pr10 ++ pr11
private def hr5 := hr11 ++ hr10
private theorem eq5 : hr5.reverse=pr5 := by simp only [hr5,List.reverse_append,eq10,eq11,pr5]
private def pr2 := pr4 ++ pr5
private def hr2 := hr5 ++ hr4
private theorem eq2 : hr2.reverse=pr2 := by simp only [hr2,List.reverse_append,eq4,eq5,pr2]
private def pr384 : List ℕ := [1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 3, 0]
private def hr384 : List ℕ := [0, 3, 0, 1, 0, 2, 1, 0, 1, 2, 0, 2, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1]
private theorem eq384 : hr384.reverse=pr384 := rfl
private def pr385 : List ℕ := [1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3]
private def hr385 : List ℕ := [3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1]
private theorem eq385 : hr385.reverse=pr385 := rfl
private def pr192 := pr384 ++ pr385
private def hr192 := hr385 ++ hr384
private theorem eq192 : hr192.reverse=pr192 := by simp only [hr192,List.reverse_append,eq384,eq385,pr192]
private def pr386 : List ℕ := [0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0]
private def hr386 : List ℕ := [0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0]
private theorem eq386 : hr386.reverse=pr386 := rfl
private def pr387 : List ℕ := [1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1]
private def hr387 : List ℕ := [1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1]
private theorem eq387 : hr387.reverse=pr387 := rfl
private def pr193 := pr386 ++ pr387
private def hr193 := hr387 ++ hr386
private theorem eq193 : hr193.reverse=pr193 := by simp only [hr193,List.reverse_append,eq386,eq387,pr193]
private def pr96 := pr192 ++ pr193
private def hr96 := hr193 ++ hr192
private theorem eq96 : hr96.reverse=pr96 := by simp only [hr96,List.reverse_append,eq192,eq193,pr96]
private def pr388 : List ℕ := [0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0]
private def hr388 : List ℕ := [0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 2, 0]
private theorem eq388 : hr388.reverse=pr388 := rfl
private def pr389 : List ℕ := [1, 0, 2, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 2]
private def hr389 : List ℕ := [2, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 2, 0, 1]
private theorem eq389 : hr389.reverse=pr389 := rfl
private def pr194 := pr388 ++ pr389
private def hr194 := hr389 ++ hr388
private theorem eq194 : hr194.reverse=pr194 := by simp only [hr194,List.reverse_append,eq388,eq389,pr194]
private def pr390 : List ℕ := [0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0]
private def hr390 : List ℕ := [0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 3, 0, 1, 0]
private theorem eq390 : hr390.reverse=pr390 := rfl
private def pr391 : List ℕ := [2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2]
private def hr391 : List ℕ := [2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2]
private theorem eq391 : hr391.reverse=pr391 := rfl
private def pr195 := pr390 ++ pr391
private def hr195 := hr391 ++ hr390
private theorem eq195 : hr195.reverse=pr195 := by simp only [hr195,List.reverse_append,eq390,eq391,pr195]
private def pr97 := pr194 ++ pr195
private def hr97 := hr195 ++ hr194
private theorem eq97 : hr97.reverse=pr97 := by simp only [hr97,List.reverse_append,eq194,eq195,pr97]
private def pr48 := pr96 ++ pr97
private def hr48 := hr97 ++ hr96
private theorem eq48 : hr48.reverse=pr48 := by simp only [hr48,List.reverse_append,eq96,eq97,pr48]
private def pr392 : List ℕ := [0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0]
private def hr392 : List ℕ := [0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0]
private theorem eq392 : hr392.reverse=pr392 := rfl
private def pr393 : List ℕ := [3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2]
private def hr393 : List ℕ := [2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3]
private theorem eq393 : hr393.reverse=pr393 := rfl
private def pr196 := pr392 ++ pr393
private def hr196 := hr393 ++ hr392
private theorem eq196 : hr196.reverse=pr196 := by simp only [hr196,List.reverse_append,eq392,eq393,pr196]
private def pr394 : List ℕ := [0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0]
private def hr394 : List ℕ := [0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0]
private theorem eq394 : hr394.reverse=pr394 := rfl
private def pr395 : List ℕ := [3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1]
private def hr395 : List ℕ := [1, 0, 2, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 3]
private theorem eq395 : hr395.reverse=pr395 := rfl
private def pr197 := pr394 ++ pr395
private def hr197 := hr395 ++ hr394
private theorem eq197 : hr197.reverse=pr197 := by simp only [hr197,List.reverse_append,eq394,eq395,pr197]
private def pr98 := pr196 ++ pr197
private def hr98 := hr197 ++ hr196
private theorem eq98 : hr98.reverse=pr98 := by simp only [hr98,List.reverse_append,eq196,eq197,pr98]
private def pr396 : List ℕ := [0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 4, 0, 1, 0, 2, 0]
private def hr396 : List ℕ := [0, 2, 0, 1, 0, 4, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 3, 0]
private theorem eq396 : hr396.reverse=pr396 := rfl
private def pr397 : List ℕ := [1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3]
private def hr397 : List ℕ := [3, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1]
private theorem eq397 : hr397.reverse=pr397 := rfl
private def pr198 := pr396 ++ pr397
private def hr198 := hr397 ++ hr396
private theorem eq198 : hr198.reverse=pr198 := by simp only [hr198,List.reverse_append,eq396,eq397,pr198]
private def pr398 : List ℕ := [0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0]
private def hr398 : List ℕ := [0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0]
private theorem eq398 : hr398.reverse=pr398 := rfl
private def pr399 : List ℕ := [3, 0, 1, 0, 3, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1]
private def hr399 : List ℕ := [1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 3, 0, 1, 0, 3]
private theorem eq399 : hr399.reverse=pr399 := rfl
private def pr199 := pr398 ++ pr399
private def hr199 := hr399 ++ hr398
private theorem eq199 : hr199.reverse=pr199 := by simp only [hr199,List.reverse_append,eq398,eq399,pr199]
private def pr99 := pr198 ++ pr199
private def hr99 := hr199 ++ hr198
private theorem eq99 : hr99.reverse=pr99 := by simp only [hr99,List.reverse_append,eq198,eq199,pr99]
private def pr49 := pr98 ++ pr99
private def hr49 := hr99 ++ hr98
private theorem eq49 : hr49.reverse=pr49 := by simp only [hr49,List.reverse_append,eq98,eq99,pr49]
private def pr24 := pr48 ++ pr49
private def hr24 := hr49 ++ hr48
private theorem eq24 : hr24.reverse=pr24 := by simp only [hr24,List.reverse_append,eq48,eq49,pr24]
private def pr400 : List ℕ := [0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0]
private def hr400 : List ℕ := [0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0]
private theorem eq400 : hr400.reverse=pr400 := rfl
private def pr401 : List ℕ := [1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3]
private def hr401 : List ℕ := [3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 3, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1]
private theorem eq401 : hr401.reverse=pr401 := rfl
private def pr200 := pr400 ++ pr401
private def hr200 := hr401 ++ hr400
private theorem eq200 : hr200.reverse=pr200 := by simp only [hr200,List.reverse_append,eq400,eq401,pr200]
private def pr402 : List ℕ := [0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 4, 0, 1, 0, 2, 0]
private def hr402 : List ℕ := [0, 2, 0, 1, 0, 4, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0]
private theorem eq402 : hr402.reverse=pr402 := rfl
private def pr403 : List ℕ := [1, 0, 4, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1]
private def hr403 : List ℕ := [1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 4, 0, 1]
private theorem eq403 : hr403.reverse=pr403 := rfl
private def pr201 := pr402 ++ pr403
private def hr201 := hr403 ++ hr402
private theorem eq201 : hr201.reverse=pr201 := by simp only [hr201,List.reverse_append,eq402,eq403,pr201]
private def pr100 := pr200 ++ pr201
private def hr100 := hr201 ++ hr200
private theorem eq100 : hr100.reverse=pr100 := by simp only [hr100,List.reverse_append,eq200,eq201,pr100]
private def pr404 : List ℕ := [0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 4, 0, 1, 0]
private def hr404 : List ℕ := [0, 1, 0, 4, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0]
private theorem eq404 : hr404.reverse=pr404 := rfl
private def pr405 : List ℕ := [2, 0, 1, 0, 4, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2]
private def hr405 : List ℕ := [2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 3, 0, 1, 0, 4, 0, 1, 0, 2]
private theorem eq405 : hr405.reverse=pr405 := rfl
private def pr202 := pr404 ++ pr405
private def hr202 := hr405 ++ hr404
private theorem eq202 : hr202.reverse=pr202 := by simp only [hr202,List.reverse_append,eq404,eq405,pr202]
private def pr406 : List ℕ := [0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0]
private def hr406 : List ℕ := [0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0]
private theorem eq406 : hr406.reverse=pr406 := rfl
private def pr407 : List ℕ := [2, 0, 3, 0, 1, 0, 3, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4]
private def hr407 : List ℕ := [4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 3, 0, 1, 0, 3, 0, 2]
private theorem eq407 : hr407.reverse=pr407 := rfl
private def pr203 := pr406 ++ pr407
private def hr203 := hr407 ++ hr406
private theorem eq203 : hr203.reverse=pr203 := by simp only [hr203,List.reverse_append,eq406,eq407,pr203]
private def pr101 := pr202 ++ pr203
private def hr101 := hr203 ++ hr202
private theorem eq101 : hr101.reverse=pr101 := by simp only [hr101,List.reverse_append,eq202,eq203,pr101]
private def pr50 := pr100 ++ pr101
private def hr50 := hr101 ++ hr100
private theorem eq50 : hr50.reverse=pr50 := by simp only [hr50,List.reverse_append,eq100,eq101,pr50]
private def pr408 : List ℕ := [0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0]
private def hr408 : List ℕ := [0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0]
private theorem eq408 : hr408.reverse=pr408 := rfl
private def pr409 : List ℕ := [3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2]
private def hr409 : List ℕ := [2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3]
private theorem eq409 : hr409.reverse=pr409 := rfl
private def pr204 := pr408 ++ pr409
private def hr204 := hr409 ++ hr408
private theorem eq204 : hr204.reverse=pr204 := by simp only [hr204,List.reverse_append,eq408,eq409,pr204]
private def pr410 : List ℕ := [0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0]
private def hr410 : List ℕ := [0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0]
private theorem eq410 : hr410.reverse=pr410 := rfl
private def pr411 : List ℕ := [3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1]
private def hr411 : List ℕ := [1, 0, 2, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 3]
private theorem eq411 : hr411.reverse=pr411 := rfl
private def pr205 := pr410 ++ pr411
private def hr205 := hr411 ++ hr410
private theorem eq205 : hr205.reverse=pr205 := by simp only [hr205,List.reverse_append,eq410,eq411,pr205]
private def pr102 := pr204 ++ pr205
private def hr102 := hr205 ++ hr204
private theorem eq102 : hr102.reverse=pr102 := by simp only [hr102,List.reverse_append,eq204,eq205,pr102]
private def pr412 : List ℕ := [0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0]
private def hr412 : List ℕ := [0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 3, 0]
private theorem eq412 : hr412.reverse=pr412 := rfl
private def pr413 : List ℕ := [3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1]
private def hr413 : List ℕ := [1, 0, 3, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3]
private theorem eq413 : hr413.reverse=pr413 := rfl
private def pr206 := pr412 ++ pr413
private def hr206 := hr413 ++ hr412
private theorem eq206 : hr206.reverse=pr206 := by simp only [hr206,List.reverse_append,eq412,eq413,pr206]
private def pr414 : List ℕ := [0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 4, 0]
private def hr414 : List ℕ := [0, 4, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0]
private theorem eq414 : hr414.reverse=pr414 := rfl
private def pr415 : List ℕ := [1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0]
private def hr415 : List ℕ := [0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1]
private theorem eq415 : hr415.reverse=pr415 := rfl
private def pr207 := pr414 ++ pr415
private def hr207 := hr415 ++ hr414
private theorem eq207 : hr207.reverse=pr207 := by simp only [hr207,List.reverse_append,eq414,eq415,pr207]
private def pr103 := pr206 ++ pr207
private def hr103 := hr207 ++ hr206
private theorem eq103 : hr103.reverse=pr103 := by simp only [hr103,List.reverse_append,eq206,eq207,pr103]
private def pr51 := pr102 ++ pr103
private def hr51 := hr103 ++ hr102
private theorem eq51 : hr51.reverse=pr51 := by simp only [hr51,List.reverse_append,eq102,eq103,pr51]
private def pr25 := pr50 ++ pr51
private def hr25 := hr51 ++ hr50
private theorem eq25 : hr25.reverse=pr25 := by simp only [hr25,List.reverse_append,eq50,eq51,pr25]
private def pr12 := pr24 ++ pr25
private def hr12 := hr25 ++ hr24
private theorem eq12 : hr12.reverse=pr12 := by simp only [hr12,List.reverse_append,eq24,eq25,pr12]
private def pr416 : List ℕ := [2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1]
private def hr416 : List ℕ := [1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2]
private theorem eq416 : hr416.reverse=pr416 := rfl
private def pr417 : List ℕ := [0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0]
private def hr417 : List ℕ := [0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0]
private theorem eq417 : hr417.reverse=pr417 := rfl
private def pr208 := pr416 ++ pr417
private def hr208 := hr417 ++ hr416
private theorem eq208 : hr208.reverse=pr208 := by simp only [hr208,List.reverse_append,eq416,eq417,pr208]
private def pr418 : List ℕ := [1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3]
private def hr418 : List ℕ := [3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1]
private theorem eq418 : hr418.reverse=pr418 := rfl
private def pr419 : List ℕ := [0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0]
private def hr419 : List ℕ := [0, 1, 0, 3, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0]
private theorem eq419 : hr419.reverse=pr419 := rfl
private def pr209 := pr418 ++ pr419
private def hr209 := hr419 ++ hr418
private theorem eq209 : hr209.reverse=pr209 := by simp only [hr209,List.reverse_append,eq418,eq419,pr209]
private def pr104 := pr208 ++ pr209
private def hr104 := hr209 ++ hr208
private theorem eq104 : hr104.reverse=pr104 := by simp only [hr104,List.reverse_append,eq208,eq209,pr104]
private def pr420 : List ℕ := [3, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1]
private def hr420 : List ℕ := [1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 3]
private theorem eq420 : hr420.reverse=pr420 := rfl
private def pr421 : List ℕ := [0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0]
private def hr421 : List ℕ := [0, 2, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 3, 0]
private theorem eq421 : hr421.reverse=pr421 := rfl
private def pr210 := pr420 ++ pr421
private def hr210 := hr421 ++ hr420
private theorem eq210 : hr210.reverse=pr210 := by simp only [hr210,List.reverse_append,eq420,eq421,pr210]
private def pr422 : List ℕ := [1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2]
private def hr422 : List ℕ := [2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 3, 0, 2, 0, 1, 0, 3, 0, 1]
private theorem eq422 : hr422.reverse=pr422 := rfl
private def pr423 : List ℕ := [0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 4, 0]
private def hr423 : List ℕ := [0, 4, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0]
private theorem eq423 : hr423.reverse=pr423 := rfl
private def pr211 := pr422 ++ pr423
private def hr211 := hr423 ++ hr422
private theorem eq211 : hr211.reverse=pr211 := by simp only [hr211,List.reverse_append,eq422,eq423,pr211]
private def pr105 := pr210 ++ pr211
private def hr105 := hr211 ++ hr210
private theorem eq105 : hr105.reverse=pr105 := by simp only [hr105,List.reverse_append,eq210,eq211,pr105]
private def pr52 := pr104 ++ pr105
private def hr52 := hr105 ++ hr104
private theorem eq52 : hr52.reverse=pr52 := by simp only [hr52,List.reverse_append,eq104,eq105,pr52]
private def pr424 : List ℕ := [1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1]
private def hr424 : List ℕ := [1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1]
private theorem eq424 : hr424.reverse=pr424 := rfl
private def pr425 : List ℕ := [0, 2, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0]
private def hr425 : List ℕ := [0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 2, 0]
private theorem eq425 : hr425.reverse=pr425 := rfl
private def pr212 := pr424 ++ pr425
private def hr212 := hr425 ++ hr424
private theorem eq212 : hr212.reverse=pr212 := by simp only [hr212,List.reverse_append,eq424,eq425,pr212]
private def pr426 : List ℕ := [4, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1]
private def hr426 : List ℕ := [1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 3, 0, 1, 0, 4]
private theorem eq426 : hr426.reverse=pr426 := rfl
private def pr427 : List ℕ := [0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 4, 0, 1, 0, 2, 0, 1, 0]
private def hr427 : List ℕ := [0, 1, 0, 2, 0, 1, 0, 4, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0]
private theorem eq427 : hr427.reverse=pr427 := rfl
private def pr213 := pr426 ++ pr427
private def hr213 := hr427 ++ hr426
private theorem eq213 : hr213.reverse=pr213 := by simp only [hr213,List.reverse_append,eq426,eq427,pr213]
private def pr106 := pr212 ++ pr213
private def hr106 := hr213 ++ hr212
private theorem eq106 : hr106.reverse=pr106 := by simp only [hr106,List.reverse_append,eq212,eq213,pr106]
private def pr428 : List ℕ := [3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1]
private def hr428 : List ℕ := [1, 0, 3, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3]
private theorem eq428 : hr428.reverse=pr428 := rfl
private def pr429 : List ℕ := [0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0]
private def hr429 : List ℕ := [0, 3, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0]
private theorem eq429 : hr429.reverse=pr429 := rfl
private def pr214 := pr428 ++ pr429
private def hr214 := hr429 ++ hr428
private theorem eq214 : hr214.reverse=pr214 := by simp only [hr214,List.reverse_append,eq428,eq429,pr214]
private def pr430 : List ℕ := [1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1]
private def hr430 : List ℕ := [1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1]
private theorem eq430 : hr430.reverse=pr430 := rfl
private def pr431 : List ℕ := [0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2]
private def hr431 : List ℕ := [2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0]
private theorem eq431 : hr431.reverse=pr431 := rfl
private def pr215 := pr430 ++ pr431
private def hr215 := hr431 ++ hr430
private theorem eq215 : hr215.reverse=pr215 := by simp only [hr215,List.reverse_append,eq430,eq431,pr215]
private def pr107 := pr214 ++ pr215
private def hr107 := hr215 ++ hr214
private theorem eq107 : hr107.reverse=pr107 := by simp only [hr107,List.reverse_append,eq214,eq215,pr107]
private def pr53 := pr106 ++ pr107
private def hr53 := hr107 ++ hr106
private theorem eq53 : hr53.reverse=pr53 := by simp only [hr53,List.reverse_append,eq106,eq107,pr53]
private def pr26 := pr52 ++ pr53
private def hr26 := hr53 ++ hr52
private theorem eq26 : hr26.reverse=pr26 := by simp only [hr26,List.reverse_append,eq52,eq53,pr26]
private def pr432 : List ℕ := [0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0]
private def hr432 : List ℕ := [0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0]
private theorem eq432 : hr432.reverse=pr432 := rfl
private def pr433 : List ℕ := [3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3]
private def hr433 : List ℕ := [3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3]
private theorem eq433 : hr433.reverse=pr433 := rfl
private def pr216 := pr432 ++ pr433
private def hr216 := hr433 ++ hr432
private theorem eq216 : hr216.reverse=pr216 := by simp only [hr216,List.reverse_append,eq432,eq433,pr216]
private def pr434 : List ℕ := [0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0]
private def hr434 : List ℕ := [0, 1, 0, 2, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0]
private theorem eq434 : hr434.reverse=pr434 := rfl
private def pr435 : List ℕ := [3, 0, 1, 0, 2, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1]
private def hr435 : List ℕ := [1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 2, 0, 1, 0, 3]
private theorem eq435 : hr435.reverse=pr435 := rfl
private def pr217 := pr434 ++ pr435
private def hr217 := hr435 ++ hr434
private theorem eq217 : hr217.reverse=pr217 := by simp only [hr217,List.reverse_append,eq434,eq435,pr217]
private def pr108 := pr216 ++ pr217
private def hr108 := hr217 ++ hr216
private theorem eq108 : hr108.reverse=pr108 := by simp only [hr108,List.reverse_append,eq216,eq217,pr108]
private def pr436 : List ℕ := [0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0]
private def hr436 : List ℕ := [0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0]
private theorem eq436 : hr436.reverse=pr436 := rfl
private def pr437 : List ℕ := [1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 4]
private def hr437 : List ℕ := [4, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1]
private theorem eq437 : hr437.reverse=pr437 := rfl
private def pr218 := pr436 ++ pr437
private def hr218 := hr437 ++ hr436
private theorem eq218 : hr218.reverse=pr218 := by simp only [hr218,List.reverse_append,eq436,eq437,pr218]
private def pr438 : List ℕ := [0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0]
private def hr438 : List ℕ := [0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0]
private theorem eq438 : hr438.reverse=pr438 := rfl
private def pr439 : List ℕ := [1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3]
private def hr439 : List ℕ := [3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1]
private theorem eq439 : hr439.reverse=pr439 := rfl
private def pr219 := pr438 ++ pr439
private def hr219 := hr439 ++ hr438
private theorem eq219 : hr219.reverse=pr219 := by simp only [hr219,List.reverse_append,eq438,eq439,pr219]
private def pr109 := pr218 ++ pr219
private def hr109 := hr219 ++ hr218
private theorem eq109 : hr109.reverse=pr109 := by simp only [hr109,List.reverse_append,eq218,eq219,pr109]
private def pr54 := pr108 ++ pr109
private def hr54 := hr109 ++ hr108
private theorem eq54 : hr54.reverse=pr54 := by simp only [hr54,List.reverse_append,eq108,eq109,pr54]
private def pr440 : List ℕ := [0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0]
private def hr440 : List ℕ := [0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0]
private theorem eq440 : hr440.reverse=pr440 := rfl
private def pr441 : List ℕ := [1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1]
private def hr441 : List ℕ := [1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1]
private theorem eq441 : hr441.reverse=pr441 := rfl
private def pr220 := pr440 ++ pr441
private def hr220 := hr441 ++ hr440
private theorem eq220 : hr220.reverse=pr220 := by simp only [hr220,List.reverse_append,eq440,eq441,pr220]
private def pr442 : List ℕ := [0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 4, 0, 1, 0]
private def hr442 : List ℕ := [0, 1, 0, 4, 0, 1, 0, 3, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 2, 0]
private theorem eq442 : hr442.reverse=pr442 := rfl
private def pr443 : List ℕ := [2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 4]
private def hr443 : List ℕ := [4, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2]
private theorem eq443 : hr443.reverse=pr443 := rfl
private def pr221 := pr442 ++ pr443
private def hr221 := hr443 ++ hr442
private theorem eq221 : hr221.reverse=pr221 := by simp only [hr221,List.reverse_append,eq442,eq443,pr221]
private def pr110 := pr220 ++ pr221
private def hr110 := hr221 ++ hr220
private theorem eq110 : hr110.reverse=pr110 := by simp only [hr110,List.reverse_append,eq220,eq221,pr110]
private def pr444 : List ℕ := [0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 4, 0]
private def hr444 : List ℕ := [0, 4, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0]
private theorem eq444 : hr444.reverse=pr444 := rfl
private def pr445 : List ℕ := [1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1]
private def hr445 : List ℕ := [1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1]
private theorem eq445 : hr445.reverse=pr445 := rfl
private def pr222 := pr444 ++ pr445
private def hr222 := hr445 ++ hr444
private theorem eq222 : hr222.reverse=pr222 := by simp only [hr222,List.reverse_append,eq444,eq445,pr222]
private def pr446 : List ℕ := [0, 4, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0]
private def hr446 : List ℕ := [0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 3, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 4, 0]
private theorem eq446 : hr446.reverse=pr446 := rfl
private def pr447 : List ℕ := [2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0]
private def hr447 : List ℕ := [0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2]
private theorem eq447 : hr447.reverse=pr447 := rfl
private def pr223 := pr446 ++ pr447
private def hr223 := hr447 ++ hr446
private theorem eq223 : hr223.reverse=pr223 := by simp only [hr223,List.reverse_append,eq446,eq447,pr223]
private def pr111 := pr222 ++ pr223
private def hr111 := hr223 ++ hr222
private theorem eq111 : hr111.reverse=pr111 := by simp only [hr111,List.reverse_append,eq222,eq223,pr111]
private def pr55 := pr110 ++ pr111
private def hr55 := hr111 ++ hr110
private theorem eq55 : hr55.reverse=pr55 := by simp only [hr55,List.reverse_append,eq110,eq111,pr55]
private def pr27 := pr54 ++ pr55
private def hr27 := hr55 ++ hr54
private theorem eq27 : hr27.reverse=pr27 := by simp only [hr27,List.reverse_append,eq54,eq55,pr27]
private def pr13 := pr26 ++ pr27
private def hr13 := hr27 ++ hr26
private theorem eq13 : hr13.reverse=pr13 := by simp only [hr13,List.reverse_append,eq26,eq27,pr13]
private def pr6 := pr12 ++ pr13
private def hr6 := hr13 ++ hr12
private theorem eq6 : hr6.reverse=pr6 := by simp only [hr6,List.reverse_append,eq12,eq13,pr6]
private def pr448 : List ℕ := [2, 0, 1, 0, 4, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3]
private def hr448 : List ℕ := [3, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 2, 0, 1, 0, 4, 0, 1, 0, 2]
private theorem eq448 : hr448.reverse=pr448 := rfl
private def pr449 : List ℕ := [0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0]
private def hr449 : List ℕ := [0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0]
private theorem eq449 : hr449.reverse=pr449 := rfl
private def pr224 := pr448 ++ pr449
private def hr224 := hr449 ++ hr448
private theorem eq224 : hr224.reverse=pr224 := by simp only [hr224,List.reverse_append,eq448,eq449,pr224]
private def pr450 : List ℕ := [3, 0, 1, 0, 3, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1]
private def hr450 : List ℕ := [1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 3, 0, 1, 0, 3]
private theorem eq450 : hr450.reverse=pr450 := rfl
private def pr451 : List ℕ := [0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0]
private def hr451 : List ℕ := [0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0]
private theorem eq451 : hr451.reverse=pr451 := rfl
private def pr225 := pr450 ++ pr451
private def hr225 := hr451 ++ hr450
private theorem eq225 : hr225.reverse=pr225 := by simp only [hr225,List.reverse_append,eq450,eq451,pr225]
private def pr112 := pr224 ++ pr225
private def hr112 := hr225 ++ hr224
private theorem eq112 : hr112.reverse=pr112 := by simp only [hr112,List.reverse_append,eq224,eq225,pr112]
private def pr452 : List ℕ := [1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 4]
private def hr452 : List ℕ := [4, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1]
private theorem eq452 : hr452.reverse=pr452 := rfl
private def pr453 : List ℕ := [0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0]
private def hr453 : List ℕ := [0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0]
private theorem eq453 : hr453.reverse=pr453 := rfl
private def pr226 := pr452 ++ pr453
private def hr226 := hr453 ++ hr452
private theorem eq226 : hr226.reverse=pr226 := by simp only [hr226,List.reverse_append,eq452,eq453,pr226]
private def pr454 : List ℕ := [1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3]
private def hr454 : List ℕ := [3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1]
private theorem eq454 : hr454.reverse=pr454 := rfl
private def pr455 : List ℕ := [0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0]
private def hr455 : List ℕ := [0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0]
private theorem eq455 : hr455.reverse=pr455 := rfl
private def pr227 := pr454 ++ pr455
private def hr227 := hr455 ++ hr454
private theorem eq227 : hr227.reverse=pr227 := by simp only [hr227,List.reverse_append,eq454,eq455,pr227]
private def pr113 := pr226 ++ pr227
private def hr113 := hr227 ++ hr226
private theorem eq113 : hr113.reverse=pr113 := by simp only [hr113,List.reverse_append,eq226,eq227,pr113]
private def pr56 := pr112 ++ pr113
private def hr56 := hr113 ++ hr112
private theorem eq56 : hr56.reverse=pr56 := by simp only [hr56,List.reverse_append,eq112,eq113,pr56]
private def pr456 : List ℕ := [2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3]
private def hr456 : List ℕ := [3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2]
private theorem eq456 : hr456.reverse=pr456 := rfl
private def pr457 : List ℕ := [0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 4, 0, 1, 0]
private def hr457 : List ℕ := [0, 1, 0, 4, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0]
private theorem eq457 : hr457.reverse=pr457 := rfl
private def pr228 := pr456 ++ pr457
private def hr228 := hr457 ++ hr456
private theorem eq228 : hr228.reverse=pr228 := by simp only [hr228,List.reverse_append,eq456,eq457,pr228]
private def pr458 : List ℕ := [2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2]
private def hr458 : List ℕ := [2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2]
private theorem eq458 : hr458.reverse=pr458 := rfl
private def pr459 : List ℕ := [0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0]
private def hr459 : List ℕ := [0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0]
private theorem eq459 : hr459.reverse=pr459 := rfl
private def pr229 := pr458 ++ pr459
private def hr229 := hr459 ++ hr458
private theorem eq229 : hr229.reverse=pr229 := by simp only [hr229,List.reverse_append,eq458,eq459,pr229]
private def pr114 := pr228 ++ pr229
private def hr114 := hr229 ++ hr228
private theorem eq114 : hr114.reverse=pr114 := by simp only [hr114,List.reverse_append,eq228,eq229,pr114]
private def pr460 : List ℕ := [2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1]
private def hr460 : List ℕ := [1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2]
private theorem eq460 : hr460.reverse=pr460 := rfl
private def pr461 : List ℕ := [0, 2, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0]
private def hr461 : List ℕ := [0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 2, 0]
private theorem eq461 : hr461.reverse=pr461 := rfl
private def pr230 := pr460 ++ pr461
private def hr230 := hr461 ++ hr460
private theorem eq230 : hr230.reverse=pr230 := by simp only [hr230,List.reverse_append,eq460,eq461,pr230]
private def pr462 : List ℕ := [2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3]
private def hr462 : List ℕ := [3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2]
private theorem eq462 : hr462.reverse=pr462 := rfl
private def pr463 : List ℕ := [0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0]
private def hr463 : List ℕ := [0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0]
private theorem eq463 : hr463.reverse=pr463 := rfl
private def pr231 := pr462 ++ pr463
private def hr231 := hr463 ++ hr462
private theorem eq231 : hr231.reverse=pr231 := by simp only [hr231,List.reverse_append,eq462,eq463,pr231]
private def pr115 := pr230 ++ pr231
private def hr115 := hr231 ++ hr230
private theorem eq115 : hr115.reverse=pr115 := by simp only [hr115,List.reverse_append,eq230,eq231,pr115]
private def pr57 := pr114 ++ pr115
private def hr57 := hr115 ++ hr114
private theorem eq57 : hr57.reverse=pr57 := by simp only [hr57,List.reverse_append,eq114,eq115,pr57]
private def pr28 := pr56 ++ pr57
private def hr28 := hr57 ++ hr56
private theorem eq28 : hr28.reverse=pr28 := by simp only [hr28,List.reverse_append,eq56,eq57,pr28]
private def pr464 : List ℕ := [3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1]
private def hr464 : List ℕ := [1, 0, 2, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 3]
private theorem eq464 : hr464.reverse=pr464 := rfl
private def pr465 : List ℕ := [0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0]
private def hr465 : List ℕ := [0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 3, 0, 2, 0, 1, 0, 3, 0]
private theorem eq465 : hr465.reverse=pr465 := rfl
private def pr232 := pr464 ++ pr465
private def hr232 := hr465 ++ hr464
private theorem eq232 : hr232.reverse=pr232 := by simp only [hr232,List.reverse_append,eq464,eq465,pr232]
private def pr466 : List ℕ := [1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1]
private def hr466 : List ℕ := [1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1]
private theorem eq466 : hr466.reverse=pr466 := rfl
private def pr467 : List ℕ := [0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0]
private def hr467 : List ℕ := [0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0]
private theorem eq467 : hr467.reverse=pr467 := rfl
private def pr233 := pr466 ++ pr467
private def hr233 := hr467 ++ hr466
private theorem eq233 : hr233.reverse=pr233 := by simp only [hr233,List.reverse_append,eq466,eq467,pr233]
private def pr116 := pr232 ++ pr233
private def hr116 := hr233 ++ hr232
private theorem eq116 : hr116.reverse=pr116 := by simp only [hr116,List.reverse_append,eq232,eq233,pr116]
private def pr468 : List ℕ := [2, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 4]
private def hr468 : List ℕ := [4, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 2]
private theorem eq468 : hr468.reverse=pr468 := rfl
private def pr469 : List ℕ := [0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0]
private def hr469 : List ℕ := [0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 3, 0, 1, 0]
private theorem eq469 : hr469.reverse=pr469 := rfl
private def pr234 := pr468 ++ pr469
private def hr234 := hr469 ++ hr468
private theorem eq234 : hr234.reverse=pr234 := by simp only [hr234,List.reverse_append,eq468,eq469,pr234]
private def pr470 : List ℕ := [2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1]
private def hr470 : List ℕ := [1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2]
private theorem eq470 : hr470.reverse=pr470 := rfl
private def pr471 : List ℕ := [0, 3, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 2, 0]
private def hr471 : List ℕ := [0, 2, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 3, 0]
private theorem eq471 : hr471.reverse=pr471 := rfl
private def pr235 := pr470 ++ pr471
private def hr235 := hr471 ++ hr470
private theorem eq235 : hr235.reverse=pr235 := by simp only [hr235,List.reverse_append,eq470,eq471,pr235]
private def pr117 := pr234 ++ pr235
private def hr117 := hr235 ++ hr234
private theorem eq117 : hr117.reverse=pr117 := by simp only [hr117,List.reverse_append,eq234,eq235,pr117]
private def pr58 := pr116 ++ pr117
private def hr58 := hr117 ++ hr116
private theorem eq58 : hr58.reverse=pr58 := by simp only [hr58,List.reverse_append,eq116,eq117,pr58]
private def pr472 : List ℕ := [1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2]
private def hr472 : List ℕ := [2, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 3, 0, 1]
private theorem eq472 : hr472.reverse=pr472 := rfl
private def pr473 : List ℕ := [0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 4, 0, 1, 0]
private def hr473 : List ℕ := [0, 1, 0, 4, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 3, 0, 1, 0]
private theorem eq473 : hr473.reverse=pr473 := rfl
private def pr236 := pr472 ++ pr473
private def hr236 := hr473 ++ hr472
private theorem eq236 : hr236.reverse=pr236 := by simp only [hr236,List.reverse_append,eq472,eq473,pr236]
private def pr474 : List ℕ := [2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2]
private def hr474 : List ℕ := [2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2]
private theorem eq474 : hr474.reverse=pr474 := rfl
private def pr475 : List ℕ := [0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0]
private def hr475 : List ℕ := [0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0]
private theorem eq475 : hr475.reverse=pr475 := rfl
private def pr237 := pr474 ++ pr475
private def hr237 := hr475 ++ hr474
private theorem eq237 : hr237.reverse=pr237 := by simp only [hr237,List.reverse_append,eq474,eq475,pr237]
private def pr118 := pr236 ++ pr237
private def hr118 := hr237 ++ hr236
private theorem eq118 : hr118.reverse=pr118 := by simp only [hr118,List.reverse_append,eq236,eq237,pr118]
private def pr476 : List ℕ := [2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 2, 0, 1]
private def hr476 : List ℕ := [1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2]
private theorem eq476 : hr476.reverse=pr476 := rfl
private def pr477 : List ℕ := [0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0]
private def hr477 : List ℕ := [0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 2, 0]
private theorem eq477 : hr477.reverse=pr477 := rfl
private def pr238 := pr476 ++ pr477
private def hr238 := hr477 ++ hr476
private theorem eq238 : hr238.reverse=pr238 := by simp only [hr238,List.reverse_append,eq476,eq477,pr238]
private def pr478 : List ℕ := [1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 4, 0, 1, 0, 2, 0, 1]
private def hr478 : List ℕ := [1, 0, 2, 0, 1, 0, 4, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 2, 0, 1]
private theorem eq478 : hr478.reverse=pr478 := rfl
private def pr479 : List ℕ := [0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1]
private def hr479 : List ℕ := [1, 0, 3, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0]
private theorem eq479 : hr479.reverse=pr479 := rfl
private def pr239 := pr478 ++ pr479
private def hr239 := hr479 ++ hr478
private theorem eq239 : hr239.reverse=pr239 := by simp only [hr239,List.reverse_append,eq478,eq479,pr239]
private def pr119 := pr238 ++ pr239
private def hr119 := hr239 ++ hr238
private theorem eq119 : hr119.reverse=pr119 := by simp only [hr119,List.reverse_append,eq238,eq239,pr119]
private def pr59 := pr118 ++ pr119
private def hr59 := hr119 ++ hr118
private theorem eq59 : hr59.reverse=pr59 := by simp only [hr59,List.reverse_append,eq118,eq119,pr59]
private def pr29 := pr58 ++ pr59
private def hr29 := hr59 ++ hr58
private theorem eq29 : hr29.reverse=pr29 := by simp only [hr29,List.reverse_append,eq58,eq59,pr29]
private def pr14 := pr28 ++ pr29
private def hr14 := hr29 ++ hr28
private theorem eq14 : hr14.reverse=pr14 := by simp only [hr14,List.reverse_append,eq28,eq29,pr14]
private def pr480 : List ℕ := [0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0]
private def hr480 : List ℕ := [0, 3, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0]
private theorem eq480 : hr480.reverse=pr480 := rfl
private def pr481 : List ℕ := [1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1]
private def hr481 : List ℕ := [1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1]
private theorem eq481 : hr481.reverse=pr481 := rfl
private def pr240 := pr480 ++ pr481
private def hr240 := hr481 ++ hr480
private theorem eq240 : hr240.reverse=pr240 := by simp only [hr240,List.reverse_append,eq480,eq481,pr240]
private def pr482 : List ℕ := [0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0]
private def hr482 : List ℕ := [0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0]
private theorem eq482 : hr482.reverse=pr482 := rfl
private def pr483 : List ℕ := [2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 4, 0, 1]
private def hr483 : List ℕ := [1, 0, 4, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 2]
private theorem eq483 : hr483.reverse=pr483 := rfl
private def pr241 := pr482 ++ pr483
private def hr241 := hr483 ++ hr482
private theorem eq241 : hr241.reverse=pr241 := by simp only [hr241,List.reverse_append,eq482,eq483,pr241]
private def pr120 := pr240 ++ pr241
private def hr120 := hr241 ++ hr240
private theorem eq120 : hr120.reverse=pr120 := by simp only [hr120,List.reverse_append,eq240,eq241,pr120]
private def pr484 : List ℕ := [0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0]
private def hr484 : List ℕ := [0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0]
private theorem eq484 : hr484.reverse=pr484 := rfl
private def pr485 : List ℕ := [2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1]
private def hr485 : List ℕ := [1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2]
private theorem eq485 : hr485.reverse=pr485 := rfl
private def pr242 := pr484 ++ pr485
private def hr242 := hr485 ++ hr484
private theorem eq242 : hr242.reverse=pr242 := by simp only [hr242,List.reverse_append,eq484,eq485,pr242]
private def pr486 : List ℕ := [0, 2, 0, 3, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0]
private def hr486 : List ℕ := [0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 3, 0, 2, 0]
private theorem eq486 : hr486.reverse=pr486 := rfl
private def pr487 : List ℕ := [1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 3, 0, 1]
private def hr487 : List ℕ := [1, 0, 3, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1]
private theorem eq487 : hr487.reverse=pr487 := rfl
private def pr243 := pr486 ++ pr487
private def hr243 := hr487 ++ hr486
private theorem eq243 : hr243.reverse=pr243 := by simp only [hr243,List.reverse_append,eq486,eq487,pr243]
private def pr121 := pr242 ++ pr243
private def hr121 := hr243 ++ hr242
private theorem eq121 : hr121.reverse=pr121 := by simp only [hr121,List.reverse_append,eq242,eq243,pr121]
private def pr60 := pr120 ++ pr121
private def hr60 := hr121 ++ hr120
private theorem eq60 : hr60.reverse=pr60 := by simp only [hr60,List.reverse_append,eq120,eq121,pr60]
private def pr488 : List ℕ := [0, 2, 0, 1, 0, 3, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0]
private def hr488 : List ℕ := [0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 3, 0, 1, 0, 2, 0]
private theorem eq488 : hr488.reverse=pr488 := rfl
private def pr489 : List ℕ := [4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 3]
private def hr489 : List ℕ := [3, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4]
private theorem eq489 : hr489.reverse=pr489 := rfl
private def pr244 := pr488 ++ pr489
private def hr244 := hr489 ++ hr488
private theorem eq244 : hr244.reverse=pr244 := by simp only [hr244,List.reverse_append,eq488,eq489,pr244]
private def pr490 : List ℕ := [0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0]
private def hr490 : List ℕ := [0, 1, 0, 2, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0]
private theorem eq490 : hr490.reverse=pr490 := rfl
private def pr491 : List ℕ := [3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2]
private def hr491 : List ℕ := [2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 3]
private theorem eq491 : hr491.reverse=pr491 := rfl
private def pr245 := pr490 ++ pr491
private def hr245 := hr491 ++ hr490
private theorem eq245 : hr245.reverse=pr245 := by simp only [hr245,List.reverse_append,eq490,eq491,pr245]
private def pr122 := pr244 ++ pr245
private def hr122 := hr245 ++ hr244
private theorem eq122 : hr122.reverse=pr122 := by simp only [hr122,List.reverse_append,eq244,eq245,pr122]
private def pr492 : List ℕ := [0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0]
private def hr492 : List ℕ := [0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0]
private theorem eq492 : hr492.reverse=pr492 := rfl
private def pr493 : List ℕ := [1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2]
private def hr493 : List ℕ := [2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 2, 0, 1]
private theorem eq493 : hr493.reverse=pr493 := rfl
private def pr246 := pr492 ++ pr493
private def hr246 := hr493 ++ hr492
private theorem eq246 : hr246.reverse=pr246 := by simp only [hr246,List.reverse_append,eq492,eq493,pr246]
private def pr494 : List ℕ := [0, 1, 0, 2, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0]
private def hr494 : List ℕ := [0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 2, 0, 1, 0]
private theorem eq494 : hr494.reverse=pr494 := rfl
private def pr495 : List ℕ := [2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0]
private def hr495 : List ℕ := [0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2]
private theorem eq495 : hr495.reverse=pr495 := rfl
private def pr247 := pr494 ++ pr495
private def hr247 := hr495 ++ hr494
private theorem eq247 : hr247.reverse=pr247 := by simp only [hr247,List.reverse_append,eq494,eq495,pr247]
private def pr123 := pr246 ++ pr247
private def hr123 := hr247 ++ hr246
private theorem eq123 : hr123.reverse=pr123 := by simp only [hr123,List.reverse_append,eq246,eq247,pr123]
private def pr61 := pr122 ++ pr123
private def hr61 := hr123 ++ hr122
private theorem eq61 : hr61.reverse=pr61 := by simp only [hr61,List.reverse_append,eq122,eq123,pr61]
private def pr30 := pr60 ++ pr61
private def hr30 := hr61 ++ hr60
private theorem eq30 : hr30.reverse=pr30 := by simp only [hr30,List.reverse_append,eq60,eq61,pr30]
private def pr496 : List ℕ := [2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2]
private def hr496 : List ℕ := [2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2]
private theorem eq496 : hr496.reverse=pr496 := rfl
private def pr497 : List ℕ := [0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0]
private def hr497 : List ℕ := [0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0]
private theorem eq497 : hr497.reverse=pr497 := rfl
private def pr248 := pr496 ++ pr497
private def hr248 := hr497 ++ hr496
private theorem eq248 : hr248.reverse=pr248 := by simp only [hr248,List.reverse_append,eq496,eq497,pr248]
private def pr498 : List ℕ := [3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2]
private def hr498 : List ℕ := [2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3]
private theorem eq498 : hr498.reverse=pr498 := rfl
private def pr499 : List ℕ := [0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0]
private def hr499 : List ℕ := [0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0]
private theorem eq499 : hr499.reverse=pr499 := rfl
private def pr249 := pr498 ++ pr499
private def hr249 := hr499 ++ hr498
private theorem eq249 : hr249.reverse=pr249 := by simp only [hr249,List.reverse_append,eq498,eq499,pr249]
private def pr124 := pr248 ++ pr249
private def hr124 := hr249 ++ hr248
private theorem eq124 : hr124.reverse=pr124 := by simp only [hr124,List.reverse_append,eq248,eq249,pr124]
private def pr500 : List ℕ := [3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1]
private def hr500 : List ℕ := [1, 0, 2, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 3]
private theorem eq500 : hr500.reverse=pr500 := rfl
private def pr501 : List ℕ := [0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 4, 0, 1, 0, 2, 0]
private def hr501 : List ℕ := [0, 2, 0, 1, 0, 4, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 3, 0]
private theorem eq501 : hr501.reverse=pr501 := rfl
private def pr250 := pr500 ++ pr501
private def hr250 := hr501 ++ hr500
private theorem eq250 : hr250.reverse=pr250 := by simp only [hr250,List.reverse_append,eq500,eq501,pr250]
private def pr502 : List ℕ := [1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3]
private def hr502 : List ℕ := [3, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1]
private theorem eq502 : hr502.reverse=pr502 := rfl
private def pr503 : List ℕ := [0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0]
private def hr503 : List ℕ := [0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0]
private theorem eq503 : hr503.reverse=pr503 := rfl
private def pr251 := pr502 ++ pr503
private def hr251 := hr503 ++ hr502
private theorem eq251 : hr251.reverse=pr251 := by simp only [hr251,List.reverse_append,eq502,eq503,pr251]
private def pr125 := pr250 ++ pr251
private def hr125 := hr251 ++ hr250
private theorem eq125 : hr125.reverse=pr125 := by simp only [hr125,List.reverse_append,eq250,eq251,pr125]
private def pr62 := pr124 ++ pr125
private def hr62 := hr125 ++ hr124
private theorem eq62 : hr62.reverse=pr62 := by simp only [hr62,List.reverse_append,eq124,eq125,pr62]
private def pr504 : List ℕ := [3, 0, 1, 0, 3, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1]
private def hr504 : List ℕ := [1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 3, 0, 1, 0, 3]
private theorem eq504 : hr504.reverse=pr504 := rfl
private def pr505 : List ℕ := [0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0]
private def hr505 : List ℕ := [0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0]
private theorem eq505 : hr505.reverse=pr505 := rfl
private def pr252 := pr504 ++ pr505
private def hr252 := hr505 ++ hr504
private theorem eq252 : hr252.reverse=pr252 := by simp only [hr252,List.reverse_append,eq504,eq505,pr252]
private def pr506 : List ℕ := [1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3]
private def hr506 : List ℕ := [3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 3, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1]
private theorem eq506 : hr506.reverse=pr506 := rfl
private def pr507 : List ℕ := [0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 4, 0, 1, 0, 2, 0]
private def hr507 : List ℕ := [0, 2, 0, 1, 0, 4, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0]
private theorem eq507 : hr507.reverse=pr507 := rfl
private def pr253 := pr506 ++ pr507
private def hr253 := hr507 ++ hr506
private theorem eq253 : hr253.reverse=pr253 := by simp only [hr253,List.reverse_append,eq506,eq507,pr253]
private def pr126 := pr252 ++ pr253
private def hr126 := hr253 ++ hr252
private theorem eq126 : hr126.reverse=pr126 := by simp only [hr126,List.reverse_append,eq252,eq253,pr126]
private def pr508 : List ℕ := [1, 0, 4, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1]
private def hr508 : List ℕ := [1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 4, 0, 1]
private theorem eq508 : hr508.reverse=pr508 := rfl
private def pr509 : List ℕ := [0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 4, 0, 1, 0]
private def hr509 : List ℕ := [0, 1, 0, 4, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0]
private theorem eq509 : hr509.reverse=pr509 := rfl
private def pr254 := pr508 ++ pr509
private def hr254 := hr509 ++ hr508
private theorem eq254 : hr254.reverse=pr254 := by simp only [hr254,List.reverse_append,eq508,eq509,pr254]
private def pr510 : List ℕ := [2, 0, 1, 0, 4, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2]
private def hr510 : List ℕ := [2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 3, 0, 1, 0, 4, 0, 1, 0, 2]
private theorem eq510 : hr510.reverse=pr510 := rfl
private def pr511 : List ℕ := [0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4]
private def hr511 : List ℕ := [4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0]
private theorem eq511 : hr511.reverse=pr511 := rfl
private def pr255 := pr510 ++ pr511
private def hr255 := hr511 ++ hr510
private theorem eq255 : hr255.reverse=pr255 := by simp only [hr255,List.reverse_append,eq510,eq511,pr255]
private def pr127 := pr254 ++ pr255
private def hr127 := hr255 ++ hr254
private theorem eq127 : hr127.reverse=pr127 := by simp only [hr127,List.reverse_append,eq254,eq255,pr127]
private def pr63 := pr126 ++ pr127
private def hr63 := hr127 ++ hr126
private theorem eq63 : hr63.reverse=pr63 := by simp only [hr63,List.reverse_append,eq126,eq127,pr63]
private def pr31 := pr62 ++ pr63
private def hr31 := hr63 ++ hr62
private theorem eq31 : hr31.reverse=pr31 := by simp only [hr31,List.reverse_append,eq62,eq63,pr31]
private def pr15 := pr30 ++ pr31
private def hr15 := hr31 ++ hr30
private theorem eq15 : hr15.reverse=pr15 := by simp only [hr15,List.reverse_append,eq30,eq31,pr15]
private def pr7 := pr14 ++ pr15
private def hr7 := hr15 ++ hr14
private theorem eq7 : hr7.reverse=pr7 := by simp only [hr7,List.reverse_append,eq14,eq15,pr7]
private def pr3 := pr6 ++ pr7
private def hr3 := hr7 ++ hr6
private theorem eq3 : hr3.reverse=pr3 := by simp only [hr3,List.reverse_append,eq6,eq7,pr3]
private def pr1 := pr2 ++ pr3
private def hr1 := hr3 ++ hr2
private theorem eq1 : hr1.reverse=pr1 := by simp only [hr1,List.reverse_append,eq2,eq3,pr1]
private def past0 := pr1
private def hist0 := hr1
private theorem hrev0 : hist0.reverse=past0 := eq1
private def row0 : List (List ℕ) := [[], [1], [], [1, 2], [], [1, 16, 2], [], [1], [1598, 1]]
private def v0 : List ℕ := [0, 1, 0, 2, 0, 3, 0, 1, 2]
private def past1 := past0 ++ v0
private def hist1 := v0.reverse ++ hist0
private theorem hrev1 : hist1.reverse = past1 := by simp only [hist1,List.reverse_append,List.reverse_reverse,hrev0,past1]
private theorem cert0 : certBlock hist0 row0 := by decide
private theorem f0 : Forced past0 v0 := by have e := block_sound cert0;rw [hrev0,show row0.map List.length=v0 by decide] at e;exact e
private def tail1 : List ℕ := []
private theorem forced1 : Forced past1 tail1 := trivial
private def tail0 := v0 ++ tail1
private theorem forced0 : Forced past0 tail0 := force_cat.mpr ⟨f0,forced1⟩
private theorem ForceNine : Forced (Z++big B 0) (gHead++[2]) := by
 rw [show (Z++big B 0) = past0 by rfl,show (gHead++[2]) = tail0 by rfl];exact forced0
#print axioms ForceNine
end OMA.S_oeis_a356677
