import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib
namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

theorem lsb_pow2 (m : Nat) (hm : m ≠ 0) :
    ∃ j, m.testBit j = true ∧ m ^^^ (m &&& (m - 1)) = 2 ^ j := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hodd : m % 2 = 1
    · refine ⟨0, by simp [Nat.testBit_zero, hodd], ?_⟩
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
      cases k with
      | zero =>
        have h0 : (m - 1) % 2 = 0 := by omega
        simp [Nat.testBit_zero, hodd, h0]
      | succ k =>
        have hdiv : (m - 1) / 2 = m / 2 := by omega
        rw [Nat.testBit_succ, Nat.testBit_succ, hdiv]
        cases (m / 2).testBit k <;> simp
    · have heven : m % 2 = 0 := by omega
      have hk_pos : m / 2 ≠ 0 := by omega
      have hk_lt : m / 2 < m := by omega
      obtain ⟨j, hj_bit, hj_eq⟩ := ih (m / 2) hk_lt hk_pos
      refine ⟨j + 1, by simp [Nat.testBit_succ, hj_bit], ?_⟩
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
      cases k with
      | zero =>
        have h0 : (m - 1) % 2 = 1 := by omega
        simp [Nat.testBit_zero, heven, h0]
      | succ k =>
        have hdiv : (m - 1) / 2 = m / 2 - 1 := by omega
        have hk_eq := congrArg (fun v => v.testBit k) hj_eq
        rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow] at hk_eq
        rw [Nat.testBit_succ, Nat.testBit_succ, hdiv, hk_eq]
        simp

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

end ReplayFast
namespace CollectiveLeaf
open ReplayFast

def rootDec (w : Nat) : Nat := (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
def prevDec (w : Nat) : Nat := (List.range 39).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
def refAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 22 then (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0x2ac0a7028409a02540930248091024008f023408b02280890220087020407f01e007301bc06d01b006a019c0630188061018005f017805d017005b01680590154054014404d013004b0124048011c0460114043010803f00f803d00f003b00bc02e00ac024006c01a00640180058014 else 0x4dc13504d013304c413004bc12e04b412c04a8129049c1260494124048c122043c10d043010b042810904201050410103040810104000ff03b40eb03a40e8039c0e603740dc036c0da03640d8035c0d603540d403480d103400cf03380cb03280c803140c402ec0b602c80b102bc0ad) else (if page < 3 then 0x78c1e007741dc07681d407341cb07281c9071c1c6070c1c207041c006fc1be06e01a506901a3067c19e0668199065c1960654194064418e063418c062c18806181850610183060416e05b016b05a01660590161057c15e055c145050c142050414004fc13e04f413c04ec13a04e4138 else (if page < 4 then 0x9b826a09a42680994264098825f09782590960252094024f093824a092423f08e823908cc23208bc22d087c21c08682190860211083820b081c2050810203080820108001ff07f81fd07f01fa07e41f807dc1f607d41f407cc1f207c41f007bc1ee07b41ec07ac1ea07a01e707941e4 else 0xbdc2eb0ba02e60b942df0b702da0b5c2d60b502d30b482d10b382cd0b302cb0b242c80b1c2c60b142c40b002be0af42bb0ad82b50ac82b10ac02ae0ab42ac0aac2aa0aa42a80a9c2a60a942a40a8c2a20a842a00a7c29e0a7429a0a602970a582950a502930a3428709e027109c026f))) else (if page < 8 then (if page < 6 then 0xe243880e1c3860de03770dd43730dc436e0db436c0dac36a0da43680d9c3660d943620d843600d7c35e0d483510d4034f0d3834d0d0033e0cf43370cd43340ccc3320cc032e0ca43280c9c3260c943240c5c3160c543140c4c3060c143040c0c3020c043000bf82fd0bf02fb0be82f9 else (if page < 7 then 0x10cc43210bc42d10b042b107841d106c416103040b102840910203fc0fec3fa0fe43f80fdc3f60fd43f40fcc3f20fc43f00f643d80f5c3d60f4c3d00f383cd0f2c3ca0f203c70f183c30f083ba0ee43b80edc3b60ed43b40ecc3b20ec03ae0eb43ac0eac3aa0ea439d0e6c3990e5038a else 0x12cc4b212c04af12b04ab12984981258494124048f123848d12244881218484120c47e11f447c11ec47a11e447811d447411cc47211b4463118845c116c45a1164458115c4541148450113c44d113044a11244481114444110c442110043f10f843d10f043b10e843910e043710d8435)) else (if page < 9 then 0x14e453814dc5231488521148051f147851d147051b1464518145c516144c512144450f143450c142c50a14245071418505140850013f04f013b84ed13b04eb13a84e913a04e713904e313884df13604d713344cc132c4ca13244c613084bf12f84bd12f04bb12e44b812dc4b612d44b4 else (if page < 10 then 0x17005bb16d85b516d05b316c85b116b85ac16ac5aa16a45a016785971654594164058f163858d163058716185851610582160458015fc57e15f457c15e057715d857515b456c15ac56a15a4568159c565158c561158055f157855d153854d1528546150454014fc53e14f453c14ec53a else 0x1968659194c651193064a192064719186451910643190864018c463018bc62e18b062a18a4628189c626189461a18646171834609180460017fc5fe17f45fc17ec5fa17e45f817dc5f517d05f317c85ef17b85ed17ac5ea17a45e417805dd175c5d517445cf17385c8171c5c4170c5c2)))) else (if page < 16 then (if page < 13 then (if page < 12 then 0x1bd46f41bc86f11bc06ef1bb86ed1ba46e81b9c6e61b946e41b886d81b486cc1b186c51b046bf1af46bc1aec6ba1ae46b81adc6b61ad06b31ac86b11ab06ab1aa86a71a546921a246831a0868019f067319c867119bc66e19a866919a066719986651990662198065f197865d197065b else 0x1ecc7af1eb47971e4c7921e4478f1e387891e187851e107821de07771dd87741dc076e1d947611d8075f1d687591d607561d5474f1d287441d0c7421d047401ce87381c987251c907231c887211c8071f1c7871d1c7071b1c687191c607171c4c7121c447101c307081c087011c006fe) else (if page < 14 then 0x20908232088821207481c2064814201c8001ff47fc1fec7fa1fe47f81fdc7f61fd47f31fc87f11fb87ed1fb07eb1fa87e61f807dc1f6c7da1f647d81f5c7d61f507d31f487d11f407cf1f387cd1f2c7ca1f207c71f187c51f107c31f087c11efc7be1ef47bc1eec7ba1ee47b81ed87b5 else (if page < 15 then 0x23908e223848df23688d923608d723588d523508d323488d0233c8ce23348cb22ec8b622b48ac22ac8aa22a48a82264896224c891224088f223888d223088b22288892220887220c88121d087321c887121c086f216085721508532148851214084f211884520d082b20a08272098825 else 0x262497c25ec97525cc97225c096f25b896d25ac96a2598965257495c256c95a2564958255c9562554954254094e253493e24f493824bc92e24b492c24ac92a247091b2468919246091724589152450913244890624048ff23e88f923e08f723d48f123c08ef23b88ed23b08eb23a88e8))) else (if page < 19 then (if page < 17 then 0x28eca3a28e4a3828dca3628c4a3028bca2c28aca2928a0a272858a142840a0f2838a0c2828a09281ca06280c9fa27e09f627b49e4278c9e227849e0277c9de27749db27689d727589d527509d227409ce27349be26e49b626d09b026b09ab26a89a5267c99e267099b26689972654994 else (if page < 18 then 0x2a34a8c2a2ca892a1ca862a14a842a0ca822a00a7f29f8a7d29e4a7829dca7629d4a7429cca7229c4a7029b8a6d29b0a6b29a8a6929a0a672998a652990a632988a612980a5f2978a5c296ca5a2964a582944a4f2934a4c2924a48291ca462914a44290ca422904a4028fca3e28f4a3c else 0x3b20ec03ad8eaa3a78e9d3a70e993a5ce953a4ce913a3ce8d3a30e7b39e8e693954e3f38e4e283838e0337c8ddc3754dce3734da0363cd663498d053404cfe33dccf63338cbd327cc9d324cc8b3204c7531a4c67315cc45301cbd12e8cb5e2cc4b2d2ca8b232c88af02b7cab72a3ca8e)) else (if page < 20 then 0x42e50b842cd0b142b90ad42b10aa42a50a842990a542890a1428108641f907941cd07241a9065417d05e417505b41690594161057415504f412904440f503640a1024408501a406501040150013ff8ff73fd8fdf3f6cfd83f44fd03e94f7f3de0f713dc0f363c20f013be8ef93b50ed2 else (if page < 21 then 0x471d1c5470d1c246e51b746d51b346a51a846951a3468119b465d1964635189462118045ed17945d516e45b116b458515e4571158453d14d450d14144ed13344c51264491119445d10c44290ff43f90f443cd0f243b90e9439d0e543890dc43690d8433d0cd43310c5430d0c242f50ba else 0x4b2d2c64b152c44b092b94ad52b44ac52b04a9d2a54a8d2a14a6d2984a512934a3528c4a192834a0527c49e527349c526a4999260497525849492504931243490924048e923948dd223488521d484d211483520348011fd47f11f647c11ec47ad1e247851dd476d1d8474d1d1473d1ce))))) else (if page < 33 then (if page < 27 then (if page < 24 then (if page < 23 then 0x4fb53ec4fad3ea4fa53e84f9d3e64f953e44f8d3b54ec53ab4e9139c4e4d38d4e293824dfd37d4dcd3724dc536a4d993644d893584d593544d293494d1933f4cf53394ce13304cb932c4ca93224c8131f4c793184c593144c2d3084c1d3064bfd2fb4be12f64bbd2e74b952d74b592d5 else 0x50e943950e143750d943550d143350c943150c142f50b942d50b142a50a5428509d4265095424508d422508141f507941d507141b5069418505941550514135049410503d40e50294055011403500940150013ff4ff93fd4ff13fb4fe93f94fe13f74fd93f54fd13f34fc93f14fbd3ee) else (if page < 25 then 0x524148e523548c522d48a5225488521d48652154835209481520147f51f947c51ed47851d547451cd47251c547051bd46e51b54635189461518145f517945d517145b5169459516145751594525145450513d44e512d44a5125448511944551114435109441510143f50f943d50f143b else (if page < 26 then 0x53ad4ea53a14e753994e553914e353894e153814de53754dc536d4da53654d8535d4d653554d4534d4d253454d0533d4ce53354cc532d4ca53254c8531d4c653094c152fd4ba52dd4b352c14af52b54ab52a94a552914a2528149f527949d527149b526949952614975259495524d491 else 0x55f957d55cd57255c156b55a9569558155c5561555554d551553954b5521546551154354f953b54e953654d553354c952e54a95285499521548151e547151b546951854595155449510543d50e543150b542950954215055411503540950154014ff53f94fd53ed4fa53d94ef53b54ec))) else (if page < 30 then (if page < 28 then 0x59dd67659cd67259b966b5995663597565c5951653594564d59316495921642590163d58d162f58b162b58a16275899624588161e5861617584960f581560357fd5fe57e95f357915e057755dc576d5d157315cb57155c156fd5b956d15ae56a95a756915a3568558e561d5865611582 else (if page < 29 then 0x5cb572c5c9d7255c917235c7971c5c697195c5d7165c4d7125c4170a5c0d7025bf96fc5bed6f75bd96f45bcd6f25ba56e55b856de5b656d85b516d05b396cc5b296bf5ab96ac5aad6a65a916a25a796985a5d6965a516925a4168f5a3968c5a2d6885a1d6855a0567f59f567c59e5678 else 0x5ec17ae5eb57ab5ea17a65e917a35e897a15e6d7975e4d78f5e3978b5e117835e097815df977b5ddd7765dd57745dc576b5da97695d997655d917635d857605d7d75e5d6d7595d5174f5d3974d5d3174b5d257475d197455d0d7415d0173e5cf173b5ce57385cdd7365cd17315cbd72e)) else (if page < 31 then 0x616d85a6165858614d85261458506131849612183f60d183260c582e60b182b60a98276089821608181c6065814604d812602d80a602580360098005ffd7fd5ff17fa5fe57f85fd97f55fc97f15fc17eb5fa57e85f957e25f817dd5f5d7d45f357cb5f297c95f1d7c65ef57bc5ed97b4 else (if page < 32 then 0x648d9226485920647991b64699196459914644590e643190b642190063f98fa63e58f3639d8e563918df63698d9635d8d663558d263418ce63258c863118c162f98b662d58b362c98ae628d89f627189b624588a620d88061f187a61d587361c987061b986861998636189860617d85e else 0x68a9a296891a206879a1b685da146829a0768059fd67e99f967d59f367c99ef67b99eb67a99e767999e5677d9de674d9d167319c966e59b666c99ac66ad9a3667d987660d98165f597965e197365c996e65b59666575958655d950653594a650193e64f193964e193364b592c64ad92a)))) else (if page < 39 then (if page < 36 then (if page < 34 then 0x6bc9af16bc1aec6ba9ae96b9dae66b91ae36b85ae06b79adc6b65ad76b59ad46b45ac86b1dac66b05abf6af5aba6ae1aaf6ab9aad6aa5aa56a91aa36a89a9e6a75a9b6a65a946a4da916a31a8669eda7a69e5a6f69a9a686995a646981a5b6961a556941a4f6931a45690da3668d5a34 else (if page < 35 then 0x6ee9bb96ed9bb56ecdbad6ea5ba86e85b9a6e65b986e2db8a6e11b7f6df1b7a6de1b6a6da1b636d71b596d61b526d45b4d6d29b496d19b446d09b416cf5b3a6ce1b356ccdb326cc5b306cb5b2a6c9db256c8db226c85b206c7db1a6c5db156c4db116c41b0a6c1dafa6be1af66bd1af3 else 0x7191c5e7161c557131c4b7125c477115c44710dc3f70f5c3c70bdc277095c237089c1d7071c1b7069c187059c14704dc11703dc0d702dc0a7021c077019c027005bfe6ff5bfb6fe5bf76fd1bef6fb9bed6fb1be86f9dbe46f81bd96f61bd66f45bcd6f31bca6f15bc46f09bbe6ef5bbb)) else (if page < 37 then 0x7539d4c7529d4874fdd3c74e1d3374bdd2e74b1d287499d207461d137435d0c7429d09741dd047405cf773d9cf573d1cf273b9ced73a9ce973a1ce2736dcd87351cd37345ccb72f1cba72cdcb272b9cad72b1caa729dca47285c9e7265c977259c8f720dc8171f1c7171b9c6d71a5c67 else (if page < 38 then 0x77e5df877d9df477cddf177b9de97795de47785de07775dd97759dd37749dcd7731dcb7729dc9771ddc67711dc17701dbf76f1dba76e1db676c9dae76b5dac76adda9769dda57691da37685d9e7675d9a765dd917639d8d7631d897621d857611d7275a5d68759dd5d7565d587549d51 else 0x7c31efd7bedef47bc9eea7b91ee17b81edf7b79ed67b49ecb7b25ec77b11ec37aedeb67ab1ea97a9de9e7a65e947a41e8e7a2de857a01e7d79d5e7379c1e6d79ade6a7991e5d7971e3f78f9e3278c1e2f78b5e267889e1f7871e1a7861e177859e107839e0d7829e08781de0377f5dfa))) else (if page < 42 then (if page < 40 then 0x8126044810e04180fe03a80aa028808e021807a01d806200c801dffd7fe9ff97fe1ff67fc5fef7f9dfe67f75fd97f39fcc7f29fc97f15fc47f0dfc07ef9fbd7eb9fa97e8df8e7e31f857dedf787dd9f737db9f6d7d9df667d8df577d0df397cd5f337ca5f277c65f187c59f127c39f0d else (if page < 41 then 0x855e154854a14b852a147851a145851214084f613b84e213584ca12b84aa1298486119845210684020fb83d60f283be0ec83a60e783920e3837a0d6834e0d0833a0c782fe0bd82ee0b782da0b082a60a3827209b826208f822e07681ca06b81a6060817a05d815e054814604f813604c else 0x8a7229a8a662978a522828a0627d89e627889b226989a2262895a25388fe23d88ce22d88ae22a889a21f88662188852210882e20787f61fa87da1f487ce1f287c61ef877a1dd87721db876a1d587521d3872e1c687161c086fe1bd86a61a5868a1a0866e197861218185f616d858a15f)) else (if page < 43 then 0x90023fe8ff23fa8fd63f08fae3e58f7e3dd8f6e3c98f223b58ed23a58e823918e4238f8e3a38a8e263888e1237f8dfa37c8de236e8d8235a8d3a34d8d1e3348cc632e8c663188c463098c162fd8bee2f48bce2eb8b862df8b722db8b622d68b522d38aba2ad8ab22ab8a9e2a48a7a29d else (if page < 44 then 0x924248e923648c922e48a9226487920a48191fa47c91ee47491ca46f91ba46a91a64669196463918a45f917245b916a458915a454914e452914644c912e44a9122445911244290fa43a90e243290ba42b90aa429909641b906a419905a415904a411903e40d903240b902a4079016401 else 0x252692fe4be92f64bc92e64b892de4b492ce4b292c64b092be4ae92b24ab929a4a4928e4a1928249f927a49c926e49a9266498925a4959252493924a491))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def rhs (i : Nat) : Nat :=
  let r := refAt i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r) else prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet) (r-5054))

noncomputable def seedValue (i : Nat) : Nat := rhs (if i<2851 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
noncomputable def s0 : Store4 := build4 6 seedValue

theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg0 : ∀ i : Fin 64, refAt (0+i.val)<9511 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg1 : ∀ i : Fin 64, refAt (64+i.val)<9511 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg2 : ∀ i : Fin 64, refAt (128+i.val)<9511 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg3 : ∀ i : Fin 64, refAt (192+i.val)<9511 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg4 : ∀ i : Fin 64, refAt (256+i.val)<9511 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg5 : ∀ i : Fin 64, refAt (320+i.val)<9511 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg6 : ∀ i : Fin 64, refAt (384+i.val)<9511 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg7 : ∀ i : Fin 64, refAt (448+i.val)<9511 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg8 : ∀ i : Fin 64, refAt (512+i.val)<9511 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg9 : ∀ i : Fin 64, refAt (576+i.val)<9511 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg10 : ∀ i : Fin 64, refAt (640+i.val)<9511 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg11 : ∀ i : Fin 64, refAt (704+i.val)<9511 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg12 : ∀ i : Fin 64, refAt (768+i.val)<9511 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg13 : ∀ i : Fin 64, refAt (832+i.val)<9511 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg14 : ∀ i : Fin 64, refAt (896+i.val)<9511 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg15 : ∀ i : Fin 64, refAt (960+i.val)<9511 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg16 : ∀ i : Fin 64, refAt (1024+i.val)<9511 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg17 : ∀ i : Fin 64, refAt (1088+i.val)<9511 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg18 : ∀ i : Fin 64, refAt (1152+i.val)<9511 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg19 : ∀ i : Fin 64, refAt (1216+i.val)<9511 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg20 : ∀ i : Fin 64, refAt (1280+i.val)<9511 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg21 : ∀ i : Fin 64, refAt (1344+i.val)<9511 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg22 : ∀ i : Fin 64, refAt (1408+i.val)<9511 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg23 : ∀ i : Fin 64, refAt (1472+i.val)<9511 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg24 : ∀ i : Fin 64, refAt (1536+i.val)<9511 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg25 : ∀ i : Fin 64, refAt (1600+i.val)<9511 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg26 : ∀ i : Fin 64, refAt (1664+i.val)<9511 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg27 : ∀ i : Fin 64, refAt (1728+i.val)<9511 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg28 : ∀ i : Fin 64, refAt (1792+i.val)<9511 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg29 : ∀ i : Fin 64, refAt (1856+i.val)<9511 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg30 : ∀ i : Fin 64, refAt (1920+i.val)<9511 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg31 : ∀ i : Fin 64, refAt (1984+i.val)<9511 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg32 : ∀ i : Fin 64, refAt (2048+i.val)<9511 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg33 : ∀ i : Fin 64, refAt (2112+i.val)<9511 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg34 : ∀ i : Fin 64, refAt (2176+i.val)<9511 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg35 : ∀ i : Fin 64, refAt (2240+i.val)<9511 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg36 : ∀ i : Fin 64, refAt (2304+i.val)<9511 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg37 : ∀ i : Fin 64, refAt (2368+i.val)<9511 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg38 : ∀ i : Fin 64, refAt (2432+i.val)<9511 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg39 : ∀ i : Fin 64, refAt (2496+i.val)<9511 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg40 : ∀ i : Fin 64, refAt (2560+i.val)<9511 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg41 : ∀ i : Fin 64, refAt (2624+i.val)<9511 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg42 : ∀ i : Fin 64, refAt (2688+i.val)<9511 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg43 : ∀ i : Fin 64, refAt (2752+i.val)<9511 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg44 : ∀ i : Fin 35, refAt (2816+i.val)<9511 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inEq (i : Nat) (hi : i<2851) : refAt i<9511 := by
  by_cases he0_22 : i<1408
  · by_cases he0_11 : i<704
    · by_cases he0_5 : i<320
      · by_cases he0_2 : i<128
        · by_cases he0_1 : i<64
          · have h := inPg0 ⟨i-0,by omega⟩
            rw [show 0+(i-0)=i by omega] at h
            exact h
          · have h := inPg1 ⟨i-64,by omega⟩
            rw [show 64+(i-64)=i by omega] at h
            exact h
        · by_cases he2_3 : i<192
          · have h := inPg2 ⟨i-128,by omega⟩
            rw [show 128+(i-128)=i by omega] at h
            exact h
          · by_cases he3_4 : i<256
            · have h := inPg3 ⟨i-192,by omega⟩
              rw [show 192+(i-192)=i by omega] at h
              exact h
            · have h := inPg4 ⟨i-256,by omega⟩
              rw [show 256+(i-256)=i by omega] at h
              exact h
      · by_cases he5_8 : i<512
        · by_cases he5_6 : i<384
          · have h := inPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
          · by_cases he6_7 : i<448
            · have h := inPg6 ⟨i-384,by omega⟩
              rw [show 384+(i-384)=i by omega] at h
              exact h
            · have h := inPg7 ⟨i-448,by omega⟩
              rw [show 448+(i-448)=i by omega] at h
              exact h
        · by_cases he8_9 : i<576
          · have h := inPg8 ⟨i-512,by omega⟩
            rw [show 512+(i-512)=i by omega] at h
            exact h
          · by_cases he9_10 : i<640
            · have h := inPg9 ⟨i-576,by omega⟩
              rw [show 576+(i-576)=i by omega] at h
              exact h
            · have h := inPg10 ⟨i-640,by omega⟩
              rw [show 640+(i-640)=i by omega] at h
              exact h
    · by_cases he11_16 : i<1024
      · by_cases he11_13 : i<832
        · by_cases he11_12 : i<768
          · have h := inPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
          · have h := inPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
        · by_cases he13_14 : i<896
          · have h := inPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
          · by_cases he14_15 : i<960
            · have h := inPg14 ⟨i-896,by omega⟩
              rw [show 896+(i-896)=i by omega] at h
              exact h
            · have h := inPg15 ⟨i-960,by omega⟩
              rw [show 960+(i-960)=i by omega] at h
              exact h
      · by_cases he16_19 : i<1216
        · by_cases he16_17 : i<1088
          · have h := inPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
          · by_cases he17_18 : i<1152
            · have h := inPg17 ⟨i-1088,by omega⟩
              rw [show 1088+(i-1088)=i by omega] at h
              exact h
            · have h := inPg18 ⟨i-1152,by omega⟩
              rw [show 1152+(i-1152)=i by omega] at h
              exact h
        · by_cases he19_20 : i<1280
          · have h := inPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
          · by_cases he20_21 : i<1344
            · have h := inPg20 ⟨i-1280,by omega⟩
              rw [show 1280+(i-1280)=i by omega] at h
              exact h
            · have h := inPg21 ⟨i-1344,by omega⟩
              rw [show 1344+(i-1344)=i by omega] at h
              exact h
  · by_cases he22_33 : i<2112
    · by_cases he22_27 : i<1728
      · by_cases he22_24 : i<1536
        · by_cases he22_23 : i<1472
          · have h := inPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
          · have h := inPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
        · by_cases he24_25 : i<1600
          · have h := inPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
          · by_cases he25_26 : i<1664
            · have h := inPg25 ⟨i-1600,by omega⟩
              rw [show 1600+(i-1600)=i by omega] at h
              exact h
            · have h := inPg26 ⟨i-1664,by omega⟩
              rw [show 1664+(i-1664)=i by omega] at h
              exact h
      · by_cases he27_30 : i<1920
        · by_cases he27_28 : i<1792
          · have h := inPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
          · by_cases he28_29 : i<1856
            · have h := inPg28 ⟨i-1792,by omega⟩
              rw [show 1792+(i-1792)=i by omega] at h
              exact h
            · have h := inPg29 ⟨i-1856,by omega⟩
              rw [show 1856+(i-1856)=i by omega] at h
              exact h
        · by_cases he30_31 : i<1984
          · have h := inPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
          · by_cases he31_32 : i<2048
            · have h := inPg31 ⟨i-1984,by omega⟩
              rw [show 1984+(i-1984)=i by omega] at h
              exact h
            · have h := inPg32 ⟨i-2048,by omega⟩
              rw [show 2048+(i-2048)=i by omega] at h
              exact h
    · by_cases he33_39 : i<2496
      · by_cases he33_36 : i<2304
        · by_cases he33_34 : i<2176
          · have h := inPg33 ⟨i-2112,by omega⟩
            rw [show 2112+(i-2112)=i by omega] at h
            exact h
          · by_cases he34_35 : i<2240
            · have h := inPg34 ⟨i-2176,by omega⟩
              rw [show 2176+(i-2176)=i by omega] at h
              exact h
            · have h := inPg35 ⟨i-2240,by omega⟩
              rw [show 2240+(i-2240)=i by omega] at h
              exact h
        · by_cases he36_37 : i<2368
          · have h := inPg36 ⟨i-2304,by omega⟩
            rw [show 2304+(i-2304)=i by omega] at h
            exact h
          · by_cases he37_38 : i<2432
            · have h := inPg37 ⟨i-2368,by omega⟩
              rw [show 2368+(i-2368)=i by omega] at h
              exact h
            · have h := inPg38 ⟨i-2432,by omega⟩
              rw [show 2432+(i-2432)=i by omega] at h
              exact h
      · by_cases he39_42 : i<2688
        · by_cases he39_40 : i<2560
          · have h := inPg39 ⟨i-2496,by omega⟩
            rw [show 2496+(i-2496)=i by omega] at h
            exact h
          · by_cases he40_41 : i<2624
            · have h := inPg40 ⟨i-2560,by omega⟩
              rw [show 2560+(i-2560)=i by omega] at h
              exact h
            · have h := inPg41 ⟨i-2624,by omega⟩
              rw [show 2624+(i-2624)=i by omega] at h
              exact h
        · by_cases he42_43 : i<2752
          · have h := inPg42 ⟨i-2688,by omega⟩
            rw [show 2688+(i-2688)=i by omega] at h
            exact h
          · by_cases he43_44 : i<2816
            · have h := inPg43 ⟨i-2752,by omega⟩
              rw [show 2752+(i-2752)=i by omega] at h
              exact h
            · have h := inPg44 ⟨i-2816,by omega⟩
              rw [show 2816+(i-2816)=i by omega] at h
              exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedOk (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 4457, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet) j))) (i : Nat) (iok : i<2851) : Sat f (rhs i) := by
  have e := inEq i iok
  unfold rhs
  split
  · exact hr _ (by assumption)
  · exact hi _ (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem seedInit (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 4457, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet) j))) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  split
  · exact seedOk f hr hi _ (by assumption)
  · exact seedOk f hr hi 0 (by decide)

def p0 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 173602881011264649 235810633181758598 400762236764494386 397516143640390770) (.w4 237785368232302946 140533183342255554 107033327430209178 220749316860087246)) (.seq (.w4 235808850955669902 392274854136320482 356146722119685994 209488333422924746) (.w4 70461138868038 326870074321602246 161078344110777610 241165924969557130))) (.seq (.seq (.w4 175863678764526566 173603353718755862 401078788788661374 3027456206640073) (.w4 401207981387354558 346571165494094937 326305306628925170 230464674534203378)) (.seq (.w4 225818215787074426 139121530628942850 107174064916860442 175295282932419554) (.w4 174444703182826634 119981898209635174 400332757424608070 217797922789593990)))) (.seq (.seq (.seq (.w4 156997494024379078 400375157338737486 172197615186684825 266911831481586554) (.w4 241160148224383766 164456950069924206 367013156701149314 173599694047354765)) (.seq (.w4 241158601984386498 164456950052367334 234542174002190042 400721963913517570) (.w4 162904229087094974 14568703340751039 4865942701539662 1454790394976666))) (.seq (.seq (.w4 1628860100575566 136027881791522174 13867429354737338 160232780851118494) (.w4 400759969021762814 241158657739401406 170227358873627622 157983180113384002)) (.seq (.w4 172199255734292962 104643620471638934 328837902720108898 132930820716960050) (.seq (.w4 81278397124512026 252002630023322110 220889955532082042 101828398384098374) (.w4 110976528395998086 263361964790844638 225961405666625826 113089390499535386)))))) (.seq (.seq (.seq (.seq (.w4 103375157796219350 80856962052065794 234119292297873674 227367814235624390) (.w4 174447503506083178 156997863176481638 399354754438205830 101410617300069490)) (.seq (.w4 221878073008531702 263400270724798618 138700267598974494 81419104547834230) (.w4 234119292297873662 397516143415471078 209352449568741762 241165491160026194))) (.seq (.seq (.w4 345592681757189275 161077240238379574 80856962342132730 366272794621708554) (.w4 110975197104640586 156997493880728642 400339972966648654 230186661611771698)) (.seq (.w4 329719689559092198 349946563250823325 145744984389127322 82686433486245034) (.seq (.w4 107174872370710794 110975046586272730 220753525874956450 170649416731135586) (.w4 329684281858790138 162071349071122830 385556725442358358 329719689559086022))))) (.seq (.seq (.seq (.w4 370918372970932601 114070880481385118 103516277549107722 292103133205958594) (.w4 251994542481542122 110975046586277118 170790102643054722 220190687671161586)) (.seq (.w4 158125279256975470 292147972683534726 81279380937316861 271560428164320618) (.w4 113797523228140694 326022710734162170 208927909019331558 120826520529736646))) (.seq (.seq (.w4 241165491160034338 226950704207669499 328844405193513678 120827413763787754) (.w4 329686481048243282 229760325978100678 156997493867878206 227408814214810446)) (.seq (.w4 106193803191855577 274907004420951006 177263846758753250 376968757834877994) (.seq (.w4 81276137971715050 164743604831453186 231731634264413094 230186661418572206) (.w4 164005863644670950 382501375912913526 329548389244539429 326161566891846262))))))) (.seq (.seq (.seq (.seq (.seq (.w4 158403438419053610 209211067844467398 326025459359226250 172617705964874255) (.w4 79872074708492754 141940648585145402 251993713603186614 113790698314075262)) (.seq (.w4 68472063081384826 72853458061594 339109458610948374 395409333114313214) (.w4 162071349071122830 209352449425349038 382358520986802306 113648977256456657))) (.seq (.seq (.w4 266742786946043942 107175787198745062 371345563289331966 141515498205940630) (.w4 263958164248957274 397099196585807678 40748367233091806 129270391883241566)) (.seq (.w4 326028448570614098 215119121409705250 241165753376903650 113192071225218874) (.w4 114072182099616210 81137646808272914 106189705681636954 329680034300497846)))) (.seq (.seq (.seq (.w4 219205340563574370 326029952035660950 158130635102431706 162071349071122798) (.w4 377007485824347222 261001569969577333 220753491685084742 175575366268422394)) (.seq (.w4 376970729274551366 109576273687063666 159952989605137494 27631400656114242) (.w4 263960458750134434 29626540587810970 104078415783465614 286194422435745606))) (.seq (.seq (.w4 112382430055571922 81700549753383994 373874500344946214 221454756648917782) (.w4 251993713600174238 140108608651209330 103375157801455454 220890754380269866)) (.seq (.w4 175575366180345986 159953522230635590 156997494007208322 162071349071122822) (.seq (.w4 227362655979514994 365153804488649814 137572297546727426 286194422084476662) (.w4 116324595905663882 396399292965915858 281690973016361182 141515876243018626)))))) (.seq (.seq (.seq (.seq (.w4 395409333167265942 159390151312085382 175575035556332678 103374204358563970) (.w4 155448831657316022 159955184601204986 155312916421126770 128426503728077022)) (.seq (.w4 243975327463189562 128566850471794818 327715978881241410 41879597209556818) (.w4 104362102535554898 230610441605419490 334080975324516746 225820135628155905))) (.seq (.seq (.w4 81841351427171606 175719350663059966 175856355901378950 175295282861249090) (.w4 106612923165378858 80856953477601438 224030564515523654 18790883861929717)) (.seq (.w4 116324595905663882 234263959714335954 298188797070480326 327748836551368649) (.seq (.w4 64820606557030181 327718544157376514 128424236028203470 227227617924686126) (.w4 234126821450386326 223988641313923354 382320153937514890 241160715225471386))))) (.seq (.seq (.seq (.w4 162062325397269478 175575035556332678 103374951681299318 398782140848213574) (.w4 127723589519186079 221737266829139194 80860423922060870 164463925096551286)) (.seq (.w4 244822972627391366 56229516486585094 329508481319240018 173886482037936986) (.w4 174345575602526918 224020587214215389 286763273506457689 158401003143238034))) (.seq (.seq (.w4 378937085769614606 352346543456063846 69878471529405818 8655679817450778) (.w4 340374790260981778 156993207317899806 209066782493315582 209357513190348602)) (.seq (.w4 379395324111690126 37085464239351149 351863078323270 337103164472886826) (.seq (.w4 32159647847744674 244814654143136826 215128828087182538 21181848873010898) (.w4 207101542957776910 209213288012260322 344033149128612230 903))))))))
def a0 : List (Nat × Nat) := [(998,4908925018471643548231264000835723),(1689,3958659966248465103649980718135674976312991761),(2850,344185114059493213886778417169),(2844,628933992631288545372535160861),(1664,15643667733605501927559),(2847,103275278940061637622243683171966114328927327603490820),(733,25812680713543180487211980861268404003136886338038909347414028),(996,11074673543159252880470190654013492),(1615,628933992631288538221548830749),(2717,5152162891428447340670064194887753),(2691,2832473701166942990590471038079934855928881181),(2342,735051788139945042256888915458869100183604),(975,42203480421779177272980235157299535638134770507916),(2716,345760119081982979958642794235915470905373),(2678,2832466897347293066025461612343868487750811677),(2373,1557195080308973909763972565569406616517628517869190340637),(2118,2599302520944268036702086190193510375335944174440530010141),(2328,170160127109540202268407521068519602233349),(1575,12756296861936687116014380803859441421509198915357491168026653),(1238,76773652463976786514485306),(1591,5887568255496147433143358172309763772666454027),(2695,8393541416634873265914984441151952247980288880713449388144222632602107918),(394,472342832311900828202928270821224823930906),(225,403924876827433436719971838162925899980260149135083556505233953976922726534791172)]
noncomputable def s1 := ReplayFast.carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s0,ReplayFast.get4 s0 0) p0).1 a0 = true := by
  simp only [s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : ReplayFast.Good4 f s0) : ReplayFast.Good4 f s1 := ReplayFast.splice4 h ok0

def p1 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 160236655106524037 37050113466762814 212268051146094 42011413959870086) (.w4 13729531141588615 340373617742905758 49330184084194950 31746811461960350)) (.seq (.w4 156997558133000230 209212656828089478 344033149128612230 37050113612781374) (.w4 634484811441518 53833740749701130 336584120913167006 174303737987409302))) (.seq (.seq (.w4 221738301882050098 395409333311835474 400332602802770318 377012734113285254) (.w4 37085464239351149 392305750967780406 40745429239923358 37119871331538758)) (.seq (.w4 14566749036815681 37094625365786870 40748293917311310 221768830490318666) (.w4 73255496996432781 230888570890422018 209770469993162246 344280072148162370)))) (.seq (.seq (.seq (.w4 269729961442213974 167135789976719842 230605425231729530 56793974100264070) (.w4 81420869852667674 208929820350810374 12037945270014918 400229592305173402)) (.seq (.w4 54959778284635669 19070352739991554 156997768785236502 175434169252385662) (.w4 8799638672148103 158551069540164054 37937220674590478 13863087132181390))) (.seq (.seq (.w4 223422555929380010 215124284123454882 2605131775288890 12035295452538418) (.w4 158963983284507082 157004799763749574 56793974100264070 81420869867347738)) (.seq (.w4 126886345633237254 164458899896469754 159813819842107186 175721893541882991) (.seq (.w4 230742507481926890 215120513242958990 266913562353408206 395409333124146294) (.w4 280144368019902862 113788739754724330 80715417148664278 178109667545782782)))))) (.seq (.seq (.seq (.seq (.w4 397516697468081994 343758937039743111 279715760469771762 209634882112913822) (.w4 113058287289309586 249884184585506022 13761880892965254 230468535720155105)) (.seq (.w4 209640555840481414 4297464085714658 48909668081537822 337425496495426486) (.w4 222299752896471086 14566332193777798 395409333281423750 107314068085343366))) (.seq (.seq (.w4 376828097628145930 234119275118136854 159813819842105922 227373625339219282) (.w4 208927909244251250 365049364493970466 248060068941464861 42293554502895062)) (.seq (.w4 111117502112666134 241438380499078234 395409333179719726 209494127444690054) (.seq (.w4 81278384263726670 2606106773622294 52565458655805563 45111727327479566) (.w4 395409333108280410 209494127444693426 396390329471239815 158123337783118814))))) (.seq (.seq (.seq (.w4 159815967355245510 634738226660999 230322154905601202 264665503522163598) (.w4 18790883554169366 116182346582266762 223427508115542434 11335718077399162)) (.seq (.w4 2614782725527318 40748367076596422 81419912089634382 113789414065637638) (.w4 376827122671226754 396109073488612886 234119275118136658 159812436892128198))) (.seq (.seq (.w4 227373625339220334 397516143640390770 260973628205373234 111120903787973534) (.w4 172165790322725262 158400943039122318 283661379222578990 365013128067224442)) (.seq (.w4 107324547772124498 164458899896994058 159813794072305434 395409333311838026) (.seq (.w4 399354754438205838 215093571934432370 61019947124328194 344032792432280338) (.w4 341791858892931298 209628581295891526 241159035873990466 385555368071474150))))))) (.seq (.seq (.seq (.seq (.seq (.w4 107034099651154266 397796978398662594 220892365152136262 104643577512141086) (.w4 19356230191745934 156300747034661766 141519509928583455 106332006541757482)) (.seq (.w4 398782140813216734 175856317301461438 158824048024064578 103375157808139406) (.w4 221035039527602474 81419104548624590 81278362765172782 178114160146458162))) (.seq (.seq (.w4 175294943398135250 241157348034291846 400339916856699878 80009852740764806) (.w4 385555368230464598 53524534349605338 254535724220483746 32451980798787926)) (.seq (.w4 241159035681441234 40748367075552230 356173840362187470 241160805570651453) (.w4 399775286768020174 392453833186279758 275357687371471558 344006010239387210)))) (.seq (.seq (.seq (.w4 40748294155740274 175687560332510794 400610869167984578 212740510523026) (.w4 392869143286710274 159390031326421986 80009853047080070 46244490648398947)) (.seq (.w4 344181492790136758 230605420779213690 158130635102432354 220892506806747686) (.w4 159819587892612066 391187675760143054 8094452292725722 356759408149274))) (.seq (.seq (.w4 231025941132549370 229197998649711010 175863558635198874 220892257893945922) (.w4 142648900567536010 175434641744662466 400614146177172954 212740510523026)) (.seq (.w4 392869143286710274 80865887282602978 356142955383172166 101835639813509958) (.seq (.w4 159397422747823138 80009852837627014 164457121916595286 366665446145731278) (.w4 45955890367102978 29637166521721222 81417914929974878 81281154767329490)))))) (.seq (.seq (.seq (.seq (.w4 227227600796327282 266912608991251350 241158567747067130 19356307502476262) (.w4 220894224783053702 159819587892612678 130686213901363918 162066152277222678)) (.seq (.w4 60559231222223282 278873139253151422 172901375349425670 115478659149664874) (.w4 238351093682736358 139688883037739634 298159513835079962 101830515803101586))) (.seq (.seq (.w4 56651741806137854 164457121779352102 144610924144299094 385555226656180474) (.w4 338827876227651907 172901375371321078 51865288587945442 175434186606057874)) (.seq (.w4 243976401230044710 161219111664295750 140111112719244582 398782140813216634) (.seq (.w4 395409333166477758 162062325397000590 80009852740764806 111124013272601478) (.w4 54969965770086723 392869143273080306 12035295082251626 209488741727277514))))) (.seq (.seq (.seq (.w4 241160629274744650 400332577032973286 56658605337678258 5287862094900310) (.w4 161216362766865182 106893363122080654 81278384263733118 209633924506786302)) (.seq (.w4 395409333124011850 164457121799672206 334501487011637966 76847903090217) (.w4 341220130089273430 65940403163039634 172199762492195658 104078566097096642))) (.seq (.seq (.w4 283659669906723706 159819587892612066 392451784232740130 101828398589090502) (.w4 40755720064281634 399345064915174986 111117265889597758 376977128900465174)) (.seq (.w4 215117253155398947 328417378120575886 32444880954533794 173606634864187206) (.seq (.w4 81278384263733118 231026022579771902 162913849952639386 80014628844806430) (.w4 277840422 0 0 0))))))))
def a1 : List (Nat × Nat) := [(225,1140297916706747430770738217212350047056753073697224671261),(263,20771499893776569431991746293393498123),(1575,20771499851686608096288816946823274507),(230,26919402498122535514204471976651931677),(2843,190083635586712120421234341445819026180281390980300829),(2537,3178152937786068752265963415486022680097947659),(97,21896271958050821215911327842681492527524528514631085863419916),(2678,42207045776470145984776609917288480797),(2791,5760513841765745213585155533406214),(2788,2832466894854909426954030742599389642502676486),(2119,856060591000202800012591358882572002296466002747592919600488056635421)]
noncomputable def s2 := ReplayFast.carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s1,ReplayFast.get4 s1 0) p1).1 a1 = true := by
  simp only [s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : ReplayFast.Good4 f s1) : ReplayFast.Good4 f s2 := ReplayFast.splice4 h ok1

def p2 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 241165190725837085 40755720283565030 385808145469610302 338548952486970014) (.w4 252274574398661142 171068854842102446 225539184619363630 225116328009078890)) (.seq (.w4 217942328177268998 229759161803549670 385555565781783282 244394589408631047) (.w4 107596277382717538 111257316118694882 220049714003775886 293760974605851182))) (.seq (.seq (.w4 100708992410001702 351353899301802030 135182427122370826 362195895694068714) (.w4 111119125603880274 220753401611882842 385555561451164410 225677757554693938)) (.seq (.w4 157004172533635186 399347569233300302 166961350916910194 294927044219183822) (.w4 209357513191528890 229759161897266150 313532907007841010 14717338958502977)))) (.seq (.seq (.seq (.w4 7951670239757810 396950668166234334 241158894023414290 208929562472681838) (.w4 230188229110736434 336574066563525651 70375236501922 313532730726875362)) (.seq (.w4 215119040033008353 56232617705275394 209212656828092874 280853424290208134) (.w4 231302644118004430 230182551289403834 81420586517176111 164040836420931554))) (.seq (.seq (.w4 327995861443744338 329967612371603938 7256981109805398 40750862323098318) (.w4 385557408343988610 395408362618557382 294960540718143886 241158675052700821)) (.seq (.w4 330004175326882790 294924974241293365 221602735627239966 400335145259174242) (.seq (.w4 344039801964004486 396957110693467966 378842321461914074 172477917445825193) (.w4 62848340474665710 235810689259475426 81278384284310066 56224989843333803)))))) (.seq (.seq (.seq (.seq (.w4 209212656929413090 230182551289403786 11752862643298495 272831520546034326) (.w4 296613785254435422 231590595905390814 177125153709172274 339951405333555918)) (.seq (.w4 89301211642272454 81278384284307302 160232093731589814 235812862402044270) (.w4 208929828936684454 27374817224662810 166141178651673606 172484475875821858))) (.seq (.seq (.w4 363040380805124390 226103826812310446 294920322719096058 102676035889991282) (.w4 45953390685653882 72853458061594 339953883541080342 176984536504539698)) (.seq (.w4 378803499205726794 208936567692274706 395409333155731842 400332602578775074) (.w4 399349561765859762 259280015226376530 318701333173971846 111819501616567090)))) (.seq (.seq (.seq (.w4 370925738851238422 88034960671576682 172203000895572258 226102804778124186) (.w4 301115821560107466 157841884594772678 40748367299545934 111117613763467582)) (.seq (.w4 144892519546291790 90144841711028982 81982720251595642 80857559324100886) (.w4 209774661892770038 208929820291306358 235817165887974514 104646372715108914))) (.seq (.seq (.w4 375422153265713990 162349882033246122 397516143515078262 227366276860416510) (.w4 80715417133978502 234119292298529770 84518211334509510 400332804454558170)) (.seq (.w4 236342617671537538 175578845121422362 167127290248630726 13728469982709506) (.seq (.w4 633763273311958 5287910367363074 157983085680200962 119986759993207802) (.w4 397516143414680262 111117008239527046 399344356422784834 81419650068057066))))))) (.seq (.seq (.seq (.seq (.seq (.w4 81139042645772550 80857559324100862 170227427664922870 230322262333002306) (.w4 230608873763051926 301113210208332774 208936305612100470 101835549714058499)) (.seq (.w4 227373629844433954 376967941850862310 45959639019919154 5287910087131138) (.w4 230464666091067202 209776264017937766 262973251123642902 160659842584356174))) (.seq (.seq (.w4 159397272497623354 81420818309123110 127164522132474118 235108753978886402) (.w4 238482137257152022 81983849932331638 209774661892770070 170227010998314254)) (.seq (.w4 144187985787949958 88174723111129994 398360602666536170 172903282488449654) (.w4 396112560945174802 392451784232733954 301113210323802522 101828389777118082)))) (.seq (.seq (.seq (.w4 227362655982005282 111117613763472470 103374165616431126 81983849797191930) (.w4 209774661892770070 170233496314385270 301155257937367618 49901930152002957)) (.seq (.w4 344041330872360958 209774172263220666 63544709206972226 99715509721336030) (.w4 267195479723149706 258896632464216718 233277302685106498 14995597193970054))) (.seq (.seq (.w4 60167370068927454 335730801037739418 111117613656117646 98729081295804226) (.w4 376828097628145930 175431716688039446 227366173689716498 395412472806452310)) (.seq (.w4 392451784232741882 178110436266936570 400332980552931146 376967941882188354) (.seq (.w4 47644431214512974 82263756290361030 262689144185629466 164456541894808206) (.w4 286157194583806298 272826916402177886 352766806207569314 138700069781574022)))))) (.seq (.seq (.seq (.seq (.w4 113789414064457994 81841351392693942 80715417148664278 239855909426764286) (.w4 155307862193810306 75092201184107166 15270041180112842 52289334977954182)) (.seq (.w4 159390151364252102 209491142457361542 155588018586457926 103374165616429814) (.w4 81982720276106402 80996900682008854 63547904585574870 301116397042075870))) (.seq (.seq (.w4 241165873478308178 396109073695843890 234119275118136658 170227341742904262) (.w4 376967941840776306 173611823167638350 337385640320117650 241164447382832494)) (.seq (.w4 175294943763572274 88319150172997986 13728255270233895 352617779235325326) (.seq (.w4 392451784232733134 397516143636719154 56792337734370438 80857559324101794) (.w4 209774661892770038 63555193180066534 376967941850866030 285744263695374130))))) (.seq (.seq (.seq (.w4 392307271555160082 56793973943109006 160234546388441011 53552476499941346) (.w4 213721844117309903 358956262115709246 286757990868390390 213430692605003214)) (.seq (.w4 72501265902478 392453532387838414 63545413647012730 155589569297191406) (.w4 81278362764773626 209630222090443262 84518211334510402 101835639760292950))) (.seq (.seq (.w4 159397422747823138 156019693023331462 164456950069930458 151928581050046258) (.w4 178110453589674350 84975019761144254 215546036916389973 359380699452868066)) (.seq (.w4 8094031456051126 356733611999654 231025941132549538 395409333175523746) (.seq (.w4 170227358765355518 175295278420529730 15271445634393655 173604646436800598) (.w4 285665312510253758 0 0 0))))))))
def a2 : List (Nat × Nat) := [(2678,628933992631288545922290974749),(2227,5537407341263806724691589230329867),(2344,76774353440261486437539856),(2095,2535583482824643584363085361815564),(1484,628933992631288538222152810525),(1988,33897849476000295244253265948571836428),(1516,5753869952403808152555758075699038772934049799),(627,5731620943750610118618005543110125924322541602),(2139,628933992631288548671070044189),(603,48967251736148198852477005),(2445,23203658042377556286861395045757640044405732769799),(2029,687705016382558590604427022901005305325406072918622345120434193823035649277099482212693499918332331422876032684571526332547315367947)]
noncomputable def s3 := ReplayFast.carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s2,ReplayFast.get4 s2 0) p2).1 a2 = true := by
  simp only [s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : ReplayFast.Good4 f s2) : ReplayFast.Good4 f s3 := ReplayFast.splice4 h ok2

def p3 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 162064009143194497 81278384294795394 234119283708333598 261004868573272046) (.w4 220892506801509254 161367077580611511 68891462599910514 76350102465742318)) (.seq (.w4 79870133176830070 162064009143194094 175289123878405254 398782140848213526) (.w4 234119292298530718 344037809112421318 213997929154946614 173573225373046762))) (.seq (.seq (.w4 161357555828851878 68892407492707594 492587713889774 75648725786361858) (.w4 164456950069924274 159954681917936502 77758863890420206 41870113833814902)) (.seq (.w4 348115476916378463 378380895883956878 172202287998899014 161926643225137514) (.w4 79869472022929282 132927139757625838 234119292298530718 220754896211219398)))) (.seq (.seq (.seq (.w4 164456950069927162 346291709169834118 214003417979490754 366169118620719038) (.w4 497952133292429 240873841609216518 175712371370430422 220755467174226086)) (.seq (.w4 398782140848213526 234119283708333598 175859456936448966 175295282850894566) (.w4 395409333109728882 285672420530919362 140390410047785845 331230620490596354))) (.seq (.seq (.w4 176002105476583170 374718860739416378 111264432913062590 162071284776375170) (.w4 80858430986194454 81420586367003718 80996900715563270 209916494545623550)) (.seq (.w4 220754896110424514 164456950069927162 75053010693855366 79879698051835362) (.seq (.w4 233138772929876290 162066577416595058 344033372290617778 213997929154946614) (.w4 290526078246524906 161498705330242418 36242053164736579 306319857295892214)))))) (.seq (.seq (.seq (.seq (.w4 56647275165721922 323496110272748482 175289785290527086 81139042827048938) (.w4 164456950124185854 46097933692507078 342062471957120986 340514355236765942)) (.seq (.w4 230327454575953982 213997877471679354 272965728515107814 175712951238592726) (.w4 335449450615349314 209918680681486738 221175738279074502 398782140848216226))) (.seq (.seq (.w4 175295304493114930 156997863176472942 156013882001265174 399354840454474202) (.w4 161080945890012134 241165353892654082 162342983478389734 162064580167801534)) (.seq (.w4 240912311445559426 250021426102997789 31041281321144826 159390151441844446) (.w4 240839225047585654 46093724475788378 212551549782142 15270466311094294)))) (.seq (.seq (.seq (.w4 212308976077701546 161083974864545086 396392489849134330 250160887748954166) (.w4 158130635102429110 175852735463230286 221175738467025438 144611641294391594)) (.seq (.w4 221601679129381114 162908433886417782 227372916653236590 81278384294800470) (.w4 127158818328874882 178110436267198722 400334161658843878 285212571229921207))) (.seq (.seq (.w4 215127951933378954 382313522408783894 175429723778259350 266919154316284386) (.w4 211600529592752918 241164185610424778 175852735463238630 107037635410723358)) (.seq (.w4 221601679129381114 170227010914161526 208933990697734510 400334724497477970) (.seq (.w4 61016265306385494 243968880743088130 285668331672117334 172201416145048389) (.w4 175719582544371238 492832735436466 335452719135267606 230469304726527946))))))) (.seq (.seq (.seq (.seq (.seq (.w4 395409333124143506 164457121742785358 107036209427710494 398782140848212858) (.w4 382354981920379622 156856056233536361 258613778638120606 340094625249296798)) (.seq (.w4 234121701849368838 159955360572054778 221883153926400626 220894263490582682) (.w4 19072521848166530 170227011115487766 376970123725575046 241165903543075974))) (.seq (.seq (.w4 399347414614485990 111262384304204915 236798016301240710 18789728514251071) (.w4 102391593135313722 239890190929824618 235672154923274630 220329745816558154)) (.seq (.w4 4434822486852771 158403434172580382 79879672462116002 46093793243370414) (.w4 144892399010906338 81979593729835018 242149403673299194 81278362765174266)))) (.seq (.seq (.seq (.w4 331655036137443786 101835639760299214 280142839136195070 230321927111640198) (.w4 220329939156408726 65946608494287390 79869106658290522 109569544347915046)) (.seq (.w4 241158520386161750 352296104864742 335458809398762678 161075350655668682) (.w4 389211953110392882 18793739817921666 102813805560007914 210194593850793714))) (.seq (.seq (.w4 178246496653219666 230605764469402654 170649232054884754 157841884594772678) (.w4 236798003416337230 242175276685664026 237788130671668249 161078069181359370)) (.seq (.w4 356988351126770518 101835639760294346 280145149829388878 230605034220099702) (.seq (.w4 400335175313331146 117843357754010710 161922116407726510 392308233745409346) (.w4 74622921408758 311385354543104010 63126078599529970 326863807007625698)))))) (.seq (.seq (.seq (.seq (.w4 13863057213433762 220333087371759982 218220130799654726 335877062068605262) (.w4 209488995005305802 397525223202167522 107287401880296134 311393888675631202)) (.seq (.w4 326863806845227862 235245819563023046 230605034222198554 400335175313331146) (.w4 397208573514427478 345020420324003154 252703980934729370 3038000391852490))) (.seq (.seq (.w4 241163936381605750 236516579909503822 40750226911074846 178251066509170742) (.w4 399354840468232010 103937771753417762 177972537785126418 162343130285937598)) (.seq (.w4 218218915485784118 235249942458208646 400335175313332810 167519452010720342) (.seq (.w4 158267343697419614 239890310942234918 119981902133534026 85219703948247454) (.w4 174173140987218982 81419104548618242 81849146692935610 161078945318635766))))) (.seq (.seq (.seq (.w4 164884084712610302 158130635102425846 236934669202035054 280145197073242654) (.w4 56793978238081142 399354754716211938 63127327534585910 11900085535057830)) (.seq (.w4 209634882110296522 344032869956126286 117699493354609050 104077857389088058) (.w4 139407180421993018 32449493989796850 218079462238784334 82341116318178))) (.seq (.seq (.w4 230323293064726002 395409741328877314 242145246107081378 241165817803910258) (.w4 103517016263661623 168817759162535186 156858641863350386 13867584165976222)) (.seq (.w4 351845882211214 335449729837893106 344032869978548550 241161007283116442) (.seq (.w4 101828389777124326 209770470007183950 242140581929883458 239934420613672050) (.w4 218110901248004797 0 0 0))))))))
def a3 : List (Nat × Nat) := [(2064,1302350704466449605354330538001),(2844,76774169022374089138274333),(1615,82420736525230972036663558082252800162),(1720,42207066078687999449024098978153111581),(2839,345756131316856074510542375649340851388445),(1808,20771499854163093080495746179865509917),(1704,5152167846513630006858282619371549),(1549,4928810457302044945895226503372714223363670074)]
noncomputable def s4 := ReplayFast.carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s3,ReplayFast.get4 s3 0) p3).1 a3 = true := by
  simp only [s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : ReplayFast.Good4 f s3) : ReplayFast.Good4 f s4 := ReplayFast.splice4 h ok3

def p4 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 371905640035981365 295771185858941386 89302169279335002 81700867291024694) (.w4 344035266409072890 103515586025032582 166990087353473434 220189012633915922)) (.seq (.w4 218220186784700526 157841884594772678 220472459046623822 209776452895578654) (.w4 178248944900806763 165759978774014278 81145137173830141 278742675379655138))) (.seq (.seq (.w4 165723505851960766 241157279146776674 235245819341777894 234090654566259242) (.w4 397234050076054058 119277488915942266 236934669202033970 395801125465692738)) (.seq (.w4 118301204234047970 241160388746875438 331624061976128486 220333087461413002) (.w4 397937802054903767 19351943684757610 399350012794311030 239887631242570786)))) (.seq (.seq (.seq (.w4 167550868527950943 241158743929726934 220333087371766758 295766530126684375) (.w4 395798028686527310 397240586853616542 174139581181398354 399636220883047014)) (.seq (.w4 235254778721141658 17663128371538990 242141956270653990 19082147076844630) (.w4 145033148245056162 163610150118689370 236936378656168026 147565980709657158))) (.seq (.seq (.w4 331654692628401826 397936238463879746 19070468708046954 101830893743309350) (.w4 220333087357999650 397525223202167522 111115591059282595 242146169634622554)) (.seq (.w4 400339972743441442 325608220413827811 220333087371760326 397382273597613095) (.seq (.w4 241163189130039778 220333087372155422 357687395632982991 113513715988375854) (.w4 220195979248995486 222862702998394938 142219675244505258 80997020962328222)))))) (.seq (.seq (.seq (.seq (.w4 80856957761818486 103656314902743306 358532288603294590 280145360365751378) (.w4 220331721558399562 399347569235925582 157004799542496078 241164748144290903)) (.seq (.w4 171043450980604022 63122685896762138 53972841863644554 395409333306991934) (.w4 209494780335822950 209776264009680230 170789806542489014 316208675892566558))) (.seq (.seq (.w4 389495940636545725 50038741967903674 311245875429320170 131803142594300558) (.w4 160231380702798086 400329510104015642 395409333109198186 218360872676299150)) (.seq (.w4 230323619374766182 2610041083468182 209776264009680230 220329745887204086) (.seq (.w4 113795371267828851 80856141779636650 244399412422967690 335452693368602962) (.w4 211108436051442 49899976182138254 157004799763749574 218220667823004194))))) (.seq (.seq (.seq (.w4 2610036807899198 209776264009680230 170786511947761222 279757666408536606) (.w4 57350889630669753 61019938456932810 244432866124563954 81417060216021645)) (.seq (.w4 297458893046481234 220472458987639182 218360872735285018 380169596272318566) (.w4 168256763409926786 39054814084666046 218218266743865386 107423023899416678))) (.seq (.seq (.w4 111678837094156562 295342148508257554 156852289595052734 496294210376366) (.w4 216244798349447934 371768312603936510 7811375207748042 279720678218858498)) (.seq (.w4 241155410744247734 220049769782258662 230329086819506290 48624881878898498) (.seq (.w4 170791343982716214 169102816189159966 6939858992966770 109991314616549918) (.w4 8242783270407270 171066432241602842 63122685575507018 395409333306991934))))))) (.seq (.seq (.seq (.seq (.seq (.w4 230323615079534990 230608603137251138 169102494126772982 170650640789482610) (.w4 37090892161849462 121678066477896454 81426135481912658 160229993694301858)) (.seq (.w4 241158606378440554 218218266878225382 209494784630790246 230608603137251142) (.w4 170650606498681590 397525253051586678 215088503921775354 344319417234162718))) (.seq (.seq (.w4 241158541869124994 209494153435884518 11894029312923462 298442144238962927) (.w4 395409333111686174 220049726888546670 145323462268786802 292812202317124354)) (.seq (.w4 51582288818150606 37096502398489342 236798046364707814 210895206129275554) (.w4 119138314795943482 80440973054118542 220471939374982438 280144999480367650)))) (.seq (.seq (.seq (.w4 335178460026180294 170791975323507098 158125283507509790 218222553231067402) (.w4 37126236529693038 51592463699088125 215127758906655878 81419091877233694)) (.seq (.w4 334607400853897554 158130635102429446 280144698856771950 220049769838352442) (.w4 209634882178718098 230608603180105802 170651383827732298 397525253051586678))) (.seq (.seq (.w4 5142013506983786 138279481003541922 393434150638784366 257484189350301730) (.w4 51582288818145170 220472493420385022 280145197074160166 230608603180111934)) (.seq (.w4 170651383827732298 6936547362150518 162773954104067518 315890126703234102) (.seq (.w4 133494732664803610 220049769782250882 209776264009678922 371763292101219014) (.w4 68892566073191398 160239867597357070 220329745863219910 171249518153243026)))))) (.seq (.seq (.seq (.seq (.w4 295622549675387181 113790698327842974 99714978296695298 11332960708267314) (.w4 232290885991469418 171071384376383510 361636948596822718 56788820150918930)) (.seq (.w4 2042233486381830 53974461019783170 297453571805488446 169104628665620330) (.w4 335166408020405362 230604776514066246 170790149923346834 218360919979661426))) (.seq (.seq (.w4 397525102794840122 220471999651844462 230749348342635038 635193501226978) (.w4 209490021376524302 286763263711221574 249176386739176698 209634882181732858)) (.seq (.w4 159253157908415290 156858263894953238 44831455137572410 63548402970465066) (.seq (.w4 148973824965159822 40750269762047314 165723639211165262 119134363568778326) (.w4 234119292298530838 75648532462901802 342203209440756502 70981040543554))))) (.seq (.seq (.seq (.w4 158124965716370806 155876885299005510 395406863561988154 159253157908421318) (.w4 156858263894953238 154045695943022359 926937994564102 335593323462861070)) (.seq (.w4 157003175911293330 171917235280222266 294605412434390102 56517047464302822) (.w4 172620875485352398 156997597022198906 171918064233814134 138700430466427990))) (.seq (.seq (.w4 234119292298530838 14566654322874922 27805951134336682 209498194630084462) (.w4 398924931566472578 235248026905412858 160235920626492890 209635848699975650)) (.seq (.w4 218218232679961058 61715460095187130 149960228547531714 160376799890972142) (.seq (.w4 210795000007036290 162346123837644893 269587235382824994 59714320943615362) (.w4 133494930119263694 196581230 0 0))))))))
def a4 : List (Nat × Nat) := [(1177,497700862675379992355058327586),(2549,9261170851342506410122),(2313,1144024819156631616),(2803,10913129857633183238782379101241434),(2837,9371725205097176006685),(1736,699639490099419680057621929305676387164171),(1550,76774205915858938022494237),(529,13983145476509517062178),(318,345763276485250786624163190349619599220747),(1477,4928875791516696632268323135675513573784903691),(1551,23204026030545260551877094930734102025627280580619),(1497,1712108012539960976804460030363046225083603613469274287068885778038825),(1499,517453891715992075752441093002553251200217772767170207169414799834729834680806109389783375901)]
noncomputable def s5 := ReplayFast.carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s4,ReplayFast.get4 s4 0) p4).1 a4 = true := by
  simp only [s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : ReplayFast.Good4 f s4) : ReplayFast.Good4 f s5 := ReplayFast.splice4 h ok4

def p5 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 177822755183597421 340943684666202174 206122238826196002 234119292298531002) (.w4 71848577362893354 148131122398298114 155876885190749258 222722132865389398)) (.seq (.w4 241165753210704330 173460026024302655 117872484882387374 71534667973201170) (.w4 145316411137393666 223851202378666482 218361345194398106 399347869672999838))) (.seq (.seq (.w4 165724682848115230 81278384304098618 72561544468990 342203209410749814) (.w4 395406863549796834 397516749083449154 44837064263929778 222723734814270670)) (.seq (.w4 35968669637580863 30758736875554046 374155880856884158 335449446320243774) (.w4 156999710076901882 399347680692344642 81421058684819998 8662547674630406)))) (.seq (.seq (.seq (.w4 282954809860620702 209779523577774650 44833748558485318 160236990287251526) (.w4 218218232679961058 218354571849439418 177963655955913635 149960726747877894)) (.seq (.w4 215127758737969314 39055011880183258 121671873115789374 209781357570501706) (.w4 165723639036188482 2609933733276758 234119292298531002 337418130546301482))) (.seq (.seq (.w4 218218232679961058 241158576485374138 241164748150572283 218394266119903350) (.w4 80154580336317377 177823412483330566 398930235612532850 61431929020154994)) (.seq (.w4 2610036788763166 81421058822710478 235669681145317638 56518233013030250) (.seq (.w4 222722132688050238 241165753210704330 145322341479579982 79730233508697026) (.w4 235388403812471742 236798046364703262 335554730132184858 17803723976289214)))))) (.seq (.seq (.seq (.seq (.w4 397940516325102234 52291383623877442 236516579904793574 171917239574927178) (.w4 233837061481372190 249889650998352370 321949178734911650 248900813161567166)) (.seq (.w4 209776405803368782 89298016013588290 22166766462370038 337418130543150762) (.w4 218355585477972450 81984051627238438 80715417167530262 234119292298530838))) (.seq (.seq (.w4 165723149523425834 395408633030318266 71396688061864646 315049928060896266) (.w4 162071241767716498 41175956911100314 279012493731896550 327430879827788282)) (.seq (.w4 44973223341398978 120829797544429126 71848762032333862 22167419339736986) (.w4 70632898232890 89302358167326782 81419104548627830 81278362765169122)))) (.seq (.seq (.seq (.w4 2610788521420634 397517861400549090 280142839136194926 209634882159450230) (.w4 160236427432629014 399349983002957882 54254607816038942 100562366571021322)) (.seq (.w4 29067091274567978 282535775955524714 159530871767108710 229198002949919510) (.w4 311385947227097578 257029748570136346 85535761985637426 177974728245454745))) (.seq (.seq (.w4 292812202317121754 85503292014396226 259173511556171214 235531370331057198) (.w4 235247958309018182 147145298316429802 81139622489950458 280142886451351414)) (.seq (.w4 111819543585986678 173462615945841562 159245745866216278 235247541503729142) (.seq (.w4 30618161753330102 85503012798136406 259174748699431722 81425272128474426) (.w4 28078595722379566 215360405307970 311391809782087682 161075702592505334))))))) (.seq (.seq (.seq (.seq (.seq (.w4 344039836444599614 160234687976637594 158130635102427322 280145149981043746) (.w4 209494153268893814 30901960210356038 308006602623881766 163508956339837638)) (.seq (.w4 83672742644485073 29074435531023398 158123402180100930 167522879121988126) (.w4 111405733148952166 159533122391840830 100699479117431963 42583841870549366))) (.seq (.seq (.w4 321517397201453558 35965916705267642 67626422962160794 21894568658936834) (.w4 172624612159725458 20055768811508262 70886343902738 89302358030614546)) (.seq (.w4 61293055283760106 229338744589977146 131810633217022330 321801183022486474) (.w4 171915873815569406 397517861623634630 235249929699142742 220333087301245482)))) (.seq (.seq (.seq (.w4 209634882159450170 36664367588545126 638260126623258 343058986227793930) (.w4 232716001910130390 209634882025101790 230603814460922258 51581773395859274)) (.seq (.w4 138381255349175866 395551706942345438 163759451665926930 349667188282429834) (.w4 220331897493979178 178250422209419806 48624881879030170 398920773715956206))) (.seq (.seq (.w4 393580879637161683 5144024501129774 634987618042006 227649452385568470) (.w4 49893378858363978 1901517360268978 159533130884000802 331654924513515330)) (.seq (.w4 48624881944564682 342485796803904954 252700562193979802 241165753212670566) (.seq (.w4 62987944099480983 353714236889058 2610676738753942 36663827309072878) (.w4 209775885955180038 395408697459940366 79739861427002054 356703598944397186)))))) (.seq (.seq (.seq (.seq (.w4 137012066072072250 81419104547835750 235387703568961398 280145197074160166) (.w4 164983982273009782 99580266462251250 5146730330526254 51168748008833174)) (.seq (.w4 344314276146905142 161080620337277266 165297715660268178 236516579904793634) (.w4 230464666091067202 2612192832988370 11894029358531942 218220513317815314))) (.seq (.seq (.w4 220329595579602762 372991065262861286 159532666896713962 61016265121960430) (.w4 68476705857144574 259486318475286342 164030086214521389 29355949050239742)) (.seq (.w4 311107624983800150 50315535566314702 236938921124889618 342484757518162498) (.seq (.w4 178254150245100518 280143028090640794 161508455060674678 395649800898807226) (.w4 137012839081775622 81418159852162918 496835421341606 65515222877545106))))) (.seq (.seq (.seq (.w4 241165031765381602 230323292957515546 230608826518405194 51585218152573926) (.w4 381198416025650943 163751252788061222 5277812796494390 1901517639061846)) (.seq (.w4 372190795593486762 311386608776578766 139263376214265646 89159915515480314) (.w4 56084252068480406 235250071260432126 230464666091067202 395412425382494282))) (.seq (.seq (.w4 331652893003028574 209776938222162890 218220199727141478 117731918073539670) (.w4 638174477746838 61583159004430486 345446730299806262 311386608707641906)) (.seq (.w4 81983836947943454 241156407242066178 230464666091067202 219627548625272906) (.seq (.w4 331649813461011558 220333087307011018 230608826484196922 209781293307468814) (.w4 362515647473158643 0 0 0))))))))
def a5 : List (Nat × Nat) := [(1551,9371851282245229330496),(607,14758300578711621214347),(1177,628939736061967390237245472797),(1795,628934294862549760707458924573),(260,19915234656165059103365698533090288601193590792203),(1038,110509576626289),(1843,7484714257742050059140886000058380),(447,5152229743514708832182879474057245),(636,66632705518462422838135499681398423581),(2575,628935200597683799638927802432)]
noncomputable def s6 := ReplayFast.carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s5,ReplayFast.get4 s5 0) p5).1 a5 = true := by
  simp only [s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : ReplayFast.Good4 f s5) : ReplayFast.Good4 f s6 := ReplayFast.splice4 h ok5

def p6 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 74662910515685437 55241450661938310 61301598237556746 241160633606803370) (.w4 159533130883993998 230464666091067202 331652931498737738 220333087307011018)) (.seq (.w4 230608826484196922 209781293307468814 163751110964979179 160512855722496594) (.w4 73677768505006198 123783631124242238 163755375815365182 5277812773032502))) (.seq (.seq (.w4 81137131646554454 311385947280967946 157000028004880866 48624881903934030) (.w4 178254150296737886 62986750071214694 230608826484196922 209781293307468814)) (.seq (.w4 325882663610452466 353049633927406270 241158601908755910 219487300937001958) (.w4 280148091814484066 40748550868015222 215126869851050266 299844210714548550)))) (.seq (.seq (.seq (.w4 144892467768791182 220610804257590586 230464034730744358 62985066287136842) (.w4 395412425348286010 99722322568747466 164030429809547842 165026028861333222)) (.seq (.w4 163893673853257142 252701197811918034 220333087307011914 73784363462629434) (.w4 39055896562436158 61301684135723018 209634882159450082 154047017874456650))) (.seq (.seq (.w4 165438161191740363 89584408549073866 311385947227099158 165026029098570210) (.w4 11902739552082370 230321768263517754 395412425382500758 178254150151115350)) (.seq (.w4 165724794422499738 56125733033680666 104080232659489333 216950499869003034) (.seq (.w4 392310759086168518 63122007126902154 322364266103375438 159538074335521074) (.w4 342486161826322246 399347624902203486 178254150151115350 75426263538074)))))) (.seq (.seq (.seq (.seq (.w4 494120981169650 230323293064726014 81421187666349370 371762991370669946) (.w4 252706227277203002 221773756827901722 164172898064337637 232851937904890414)) (.seq (.w4 154182933108691410 294364631131168198 49896359565794978 221736948805600694) (.w4 81421058774339578 356097932986034 53974469899255822 56095234578125282))) (.seq (.seq (.w4 241155608448535654 230323292971670046 395412425382494282 178254150296737886) (.w4 165724794422499738 63021869963091738 70375414244677 19219680156647650)) (.seq (.w4 2610041083463238 350622514631606398 335454368553828690 212740524418542) (.w4 295337857691746306 335734314666361374 62984984582882750 342494799005553202)))) (.seq (.seq (.seq (.w4 230323932917208010 209494148925037582 399354690143459146 218220199727141302) (.w4 322504844711072359 348578298316268750 342073041953826001 7951674859131362)) (.seq (.w4 230464361214050502 160239471342885274 53558038482588130 210062617764364290) (.w4 4714841471784686 230323623725695114 40752149948373402 138146019056751054))) (.seq (.seq (.w4 135322129722445642 160663166859287106 292918890297758134 215400690036999354) (.w4 166148316773163190 16823393704542234 220505775736626 342066689682636802)) (.seq (.w4 141094221971793358 177268987939857926 232007341161129590 243275385115185634) (.seq (.w4 163194981158159206 220470101272632006 230605407832579866 371061567291855782) (.w4 335563908420669910 45114467507181462 160375322597196934 135323310887215290))))))) (.seq (.seq (.seq (.seq (.seq (.w4 236657304508238610 159530846101508530 258469158614902391 232710719065363374) (.w4 104366247409293774 162341184606769554 389783063387776286 158123638469896522)) (.seq (.w4 371061605962027374 89302706071212502 81278384298723766 80715417116936706) (.w4 72458465253886 342062471905748430 160240185374999218 241160719566709970))) (.seq (.seq (.w4 161081234625337746 11341434676651214 118114679263007382 173885713183345770) (.w4 173182334918136238 159393638772704518 104641735053713071 42437659332513106)) (.seq (.w4 398893677941294250 160512349085830866 228355025219421462 24278314362802694) (.w4 16828702076371266 138697058928231706 81416639161240890 81280815432410618)))) (.seq (.seq (.seq (.w4 331655036296171978 395409333126768134 236657278812498978 176984429064167194) (.w4 160663166787328542 220329780349833654 346467171459869782 398925365025899785)) (.seq (.w4 111819527376673114 172475091473994554 89301572180445566 139401171601262858) (.w4 492592058403738 53837396018013390 359800175871460862 160240615138075966))) (.seq (.seq (.w4 236657304508242630 176984420474232602 371059252318378102 210061252106064342) (.w4 16967317709694967 173884802553155702 39057138028709582 360500848107001826)) (.seq (.w4 334608294528224930 359945968688243642 235395516209500530 164741779471800442) (.seq (.w4 220329939156277650 159530846101510686 321490593424021330 397374903344237026) (.w4 286305448265587278 331658008254026210 359941235425223974 280150101931009654)))))) (.seq (.seq (.seq (.seq (.w4 345728819347526218 165730579713299218 334615272725649466 220331768690575750) (.w4 145146520538520130 331509651631311130 88985708564650494 145182846158309626)) (.seq (.w4 29063229956363182 220329939095067334 23301083555928606 90713478286613442) (.w4 46938260937312318 70375186966858 398923161756182022 286340812050867814))) (.seq (.seq (.w4 160374441908570362 160240219809583586 331655036296176898 166151589693952806) (.w4 17663128180167318 395409333283393910 164741779471798638 176984429125376402)) (.seq (.w4 371064938774075934 220329780176425430 346467171459869782 286335528927307269) (.seq (.w4 389777363970362130 395409333269636302 280145162714290766 220329939156406858) (.w4 167383043624606238 321520055723032730 397374765912885630 345732212352296950))))) (.seq (.seq (.seq (.w4 236516579904789190 235248112860731450 399349347133887250 243124030517585507) (.w4 286336984968398550 45222491465652630 71779896066802 335449446369787914)) (.seq (.w4 346430243477066186 174728050816648190 158402755580857090 257064837329916278) (.w4 232294330558915506 236516580126822742 330669757865726390 83675474297165650))) (.seq (.seq (.w4 80856403706581798 164740409322581022 117835175676287686 173884051030872186) (.w4 159245767340659350 216255325207989634 161497850855889794 494683621885786)) (.seq (.w4 241158576429532670 230323937163417426 247810711864677286 42577872985597693) (.seq (.w4 156997777218143850 157279548668189074 9219948312592866 101159933855858694) (.w4 35968021230069037 101124680806634098 101162107273813970 0))))))))
def a6 : List (Nat × Nat) := [(2446,10948037889581578813657654705412112211675823136015417140789259),(2290,149916136770206533441396881),(2385,33897626327394417796759825910063046667),(1177,76774205915838593769046045),(2476,38883996042175825995284172509668319246),(49,18361920878079379588553235353133496352900800167948),(1728,273613942832863245511136413027070982086668),(1795,708130114626286876837009276939),(2377,33400362652098378673661510207476219983),(1031,72845197011124092434268298),(1053,42207066058877633389010331872704995369),(2456,76775091485680763205484573),(2461,174243515512636035111843702766056927109125),(631,2832468255984235091748884309972509793594875919),(1760,1489641553898177247507434068242462597895076878555882510388717343285262),(718,6314302022975675166726707029584602314896806382464375656686519792171875966575406284805)]
noncomputable def s7 := ReplayFast.carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s6,ReplayFast.get4 s6 0) p6).1 a6 = true := by
  simp only [s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : ReplayFast.Good4 f s6) : ReplayFast.Good4 f s7 := ReplayFast.splice4 h ok6

def p7 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 22593166699596601 70693064474638 53691358258595314 20767912800324411) (.w4 188382859971986242 54260110880740602 193690272227202322 195560678077961610)) (.seq (.w4 194997762450724266 118260592162313622 279157668070231146 115334674511495614) (.w4 9962247665947410 20477573031723977 54259586994865134 197531114552623386))) (.seq (.seq (.w4 193308856756278746 192043258739627370 190071795735008582 187679185416426758) (.w4 185708800447943878 184583037978350738 183879380600689982 183317538748306774)) (.seq (.w4 193027527796135266 182190582293926986 199500936973325870 218923839867389546) (.w4 167418583414544914 111396760816257494 196402251237100906 198797756242662882)))) (.seq (.seq (.seq (.w4 200627399427429918 202738526179366486 34693949290518158 22590263124885806) (.w4 351845868574362 53552253098983438 137012336568239610 160232115443535162)) (.seq (.w4 227652729462130522 236657304508244626 204427444761203126 205131145088540442) (.w4 205554392641246922 197390256988951670 230463789941725586 90148677233613350))) (.seq (.seq (.w4 220471685930486598 156295713375589970 80856403706581798 181205059137383454) (.w4 83673928110904338 179516153383950066 178814209840845794 235248112922072022)) (.seq (.w4 88880751467371050 157280867168359338 307730333146977243 14149226642213242) (.seq (.w4 353404955338734 215118953959065294 157279600143048650 206680034804968422) (.w4 230603814442047222 80856403706581798 164740409322581022 171775509836798662)))))) (.seq (.seq (.seq (.seq (.w4 126737755931514998 311391535033949058 51864223650353634 57773282448315238) (.w4 167412076488363102 88881180963970154 280150037361529638 230603814411244306)) (.seq (.w4 176989518522288610 241160410221582878 4856334560430559 53555504451846283) (.w4 7815846193865678 220333087159428730 178250439433200822 154608628716316283))) (.seq (.seq (.w4 99294140037665286 362768077620914 108862090214713366 160232759478003006) (.w4 308016146175953154 325601588933889450 167412076412863342 156148387428506370)) (.seq (.w4 4860706927748730 88880703959400994 206679412005998606 241165813303019770) (.w4 280145162713377766 230464666055807562 177125308297845146 4442243168442486)))) (.seq (.seq (.seq (.w4 230608238111031842 79729550463762559 239476881828283978 81419362390579790) (.w4 60031730924325126 331512069728174082 280148091810945734 177270933513245606)) (.seq (.w4 239506744733405214 239470168713536057 163187207384798126 340514355230474366) (.w4 331512069677721094 164743351359576774 235248112922074906 215264562092125158))) (.seq (.seq (.w4 65936409103469023 4892391039739075 41874688032445261 284794481790882222) (.w4 59467943286997758 177125308297840034 173846806256096038 314908988653250954)) (.seq (.w4 160236990068360778 253117022714171874 215264570510476806 398921654400098947) (.seq (.w4 59189599453909262 167408065034396406 286335825423827082 75648231815184414) (.w4 212663184064990 354109351732730 215405754856449638 68474051875640238))))))) (.seq (.seq (.seq (.seq (.seq (.w4 241158602204053506 176982633982661066 161360484849359390 250028103463967030) (.w4 321949049901360242 81278384298725742 286340872081316350 72677302671770)) (.seq (.w4 345862388439786958 241160719614546402 280148091810945426 50994201834494070) (.w4 162352738216382582 141099316049420462 172483896055106662 119136790124235230))) (.seq (.seq (.w4 81278384298725058 163187207469079038 340514355230474366 331512069677721094) (.w4 397382419610933958 177125166659998282 395409152736957202 123783883784820854)) (.seq (.w4 148973824842077974 59748370394847702 159108517337694530 250170190795839370) (.w4 159530734454382974 119139689323762450 235672069004790026 60031576354137606)))) (.seq (.seq (.seq (.w4 211954805702658 176987508552312314 331652781354195486 220333087306099742) (.w4 80577543579216870 258045593059791790 276058406676402838 235248112904902538)) (.seq (.w4 258084093194867626 111684338928519637 88880987687162798 394703047304091482) (.w4 89302804927158862 234119292298529206 68470619932138026 70607118995998))) (.seq (.seq (.w4 161082793852609998 331652781354198222 230606923956038686 235248112867283882) (.w4 88571111062318054 236516580037560734 318111051186248222 125472189051641414)) (.seq (.w4 15837745599548898 11329859885802534 236936670590475278 235531366020749858) (.seq (.w4 220329801763592746 35115294024436127 159106619060945895 395411940274934606) (.w4 94649556919751462 42292893165489490 326586647126315814 173178770207215030)))))) (.seq (.seq (.seq (.seq (.w4 395407305874277350 328239533243700006 327437940905412170 156010149532345278) (.w4 294357411351437634 141099874366987366 51867174074257438 157004713712228806)) (.seq (.w4 87471984785824294 146299099564806166 81841351404358502 45951234696616446) (.w4 342062471915962846 70607118995998 161082793852609998 331652781354198222))) (.seq (.seq (.w4 230606923956038686 235248112867283882 304883024346688486 207523746784938462) (.w4 157003107394715798 342490083289010614 340514355437969354 160236990227747298)) (.seq (.w4 280142998200591570 395409152777327526 371901791656125947 166144292336635106) (.seq (.w4 18939004339819158 342067265091600890 70607118995998 89300687374460422) (.w4 80862425488231946 81278362838960394 331655036296171978 230608925422332958))))) (.seq (.seq (.seq (.w4 165723419962446610 235249903969572922 241160917079497282 399347414614485990) (.w4 91552525861689403 354592317630127402 256891922990698098 174308797451272526)) (.seq (.w4 38221049370316162 338554299703164938 226386049136660910 264660985301771186) (.w4 167412312858757514 386822318962967062 397520395431644786 230188229234728730))) (.seq (.seq (.w4 385555754779743142 81419650062289386 126886345633237254 228635194586499322) (.w4 175294930676290290 91589720376414794 109708628229955577 332356687769439594)) (.seq (.w4 19070464412947302 177130260315574814 81278384281561806 178108499374447102) (.seq (.w4 164739889629959998 177261914154371627 30611346623239014 381335910847025814) (.w4 231729254892642506 177125153833163182 152021710 0))))))))
def a7 : List (Nat × Nat) := [(1377,83905371624215615717455),(2462,150420855833226281743955249723984161265076474487095302),(31,5517216534085348714407401627983883),(1701,190083727198188370237354047247340652688309550848409629),(2352,111225344823614090563149865),(34,5801009330890682330826979602972683),(2128,66469472685973141958925034785131855886),(249,6490846480831644673810768446431264),(1550,9371851308085765636125),(2519,1617776180817043230772182826776002283697124191584424848923919756197918),(650,628935201556914470578150449181),(1159,222167220976571933282525037464835506421359925537916997826429296644)]
noncomputable def s8 := ReplayFast.carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s7,ReplayFast.get4 s7 0) p7).1 a7 = true := by
  simp only [s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : ReplayFast.Good4 f s7) : ReplayFast.Good4 f s8 := ReplayFast.splice4 h ok7

def p8 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 7813393842770461 229901707434721282 209071923634705318 138704154568892186) (.w4 228635194587023626 175294930676290290 11759484243251786 159249787556399138)) (.seq (.w4 321097435254951298 299007615496299870 266918458729501130 85928313453218578) (.w4 397520395432435186 342491698231582490 138699520145304550 82545017339841270))) (.seq (.seq (.w4 80857559324101794 170651182023248118 130116835438695366 399347865301094942) (.w4 229759351020524458 14257748658951030 156993860474705670 56232728310284610)) (.seq (.w4 173889394038211718 497363967879006 215127062861127986 321238232968927842) (.w4 160237612937847414 8662380271833454 230038119808827806 280144350940043654)))) (.seq (.seq (.seq (.w4 81421234859224038 81702138598983942 80857559324100878 178110268906080502) (.w4 177122099945871166 174732603492084430 91554716335287026 241158894316622610)) (.seq (.w4 264661955919025014 173916503941752671 254814733901042605 21181509702980390) (.w4 53840054313222154 336584112405022206 385557416933926294 71045415904774))) (.seq (.seq (.w4 176984407650142670 280144350940043650 81421058906991590 170651182023248134) (.w4 172514003805737926 211993162883345 35960294457934434 161079125984483298)) (.seq (.w4 160240451906243374 174733668635054886 163189887430372082 20055768811506218) (.seq (.w4 88318179159376174 230042492444545958 231730654945810822 171776493514463618) (.w4 280143320111977034 399347448972253894 297871548176111674 22166796866494314)))))) (.seq (.seq (.seq (.seq (.w4 70375197049402 61574513080729618 35965495838316986 89025586125253139) (.w4 161086165158267178 86065967381682146 165019710974790706 241163743083696690)) (.seq (.w4 218225662811909094 228633485130802226 156300747095742266 215087275463870818) (.w4 100702588663310866 171915873745705750 158130635102425842 17667904474000470))) (.seq (.seq (.w4 230041809399650658 102113136457919182 109848794479534758 364725519823210762) (.w4 220751576108309922 84519873504420914 104359963849036587 128712080580877682)) (.seq (.w4 89018937508695014 129833685475723750 170649472561779254 175300673028950370) (.w4 178115358539454850 282953654731051763 339107594540880434 70375186956882)))) (.seq (.seq (.seq (.w4 381750675541917926 395409333119689890 175298491410223502 230041809401479670) (.w4 7780955168905614 323215292413970594 230188229140358306 111684445309075598)) (.seq (.w4 161357998161858498 29069591011863290 207381604901391978 329824868971778610) (.w4 241154530314757542 228637999330700262 239225566150859138 160375416752898445))) (.seq (.seq (.w4 250592257281435306 81137629625257546 100709357463341646 165301173285359282) (.w4 21326576390046718 163893841159848762 156999357876212302 219239171945999446)) (.seq (.w4 16228305510538809 633836250015174 21323600001433610 161079301925569338) (.seq (.w4 282959409977171362 8655800081646198 42578358227632130 385560676757209230) (.w4 231730659260176822 395409333173688706 220753410204045710 211744346724836402))))))) (.seq (.seq (.seq (.seq (.seq (.w4 17662909320466890 111819740917765062 158827532272602302 171489288858305094) (.w4 134198569331560850 45815006742913454 130541744981738758 176099044099690842)) (.seq (.w4 924807703109454 41311424627418082 14567006544923838 280982397649879286) (.w4 158260604910247014 159385560043564066 58063476203258358 124916690780491614))) (.seq (.seq (.w4 272404673988593930 215264570682448130 160237075968369022 395409006767842354) (.w4 81983102493333374 230603814464325910 397834714043585402 335589264721641877)) (.seq (.w4 914847383879722 16823101283312610 157138197121795222 5137457354184574) (.w4 161086122452256118 160236667962465046 8655387899274290 118255936280002974)))) (.seq (.seq (.seq (.w4 172901302398422122 1799262771545258 162909005159539541 171493463575167850) (.w4 22589627691213655 493227898241026 1770263128768986 158130708052642710)) (.seq (.w4 171489168590187554 138423637320608854 225258663393298682 301677375642997702) (.w4 230464996835529186 95076306101677030 220756700116748554 178248820187272054))) (.seq (.seq (.w4 5001199669287322 312054421376276538 84516214226226006 70607118995990) (.w4 241156871016753590 11617300419914726 397834013802824182 84516849738516949)) (.seq (.w4 307727489858605954 22589932400741566 29062813184360682 351921895740081338) (.seq (.w4 138420678139646750 215261121725406614 95070842927912946 272406615050489310) (.w4 272540643799403490 49190219848684002 234127942570279058 178254481176337174)))))) (.seq (.seq (.seq (.seq (.w4 303507426861975154 397525102794838906 175298491243893102 159391663194968434) (.w4 5001414407427014 301926360268221526 218781783753559650 1764117068321566)) (.seq (.w4 16687672389338298 119138233135857666 229341020922649398 161077253148580218) (.w4 250449161775025706 171497891877559714 395409332965413442 220753410204052514))) (.seq (.seq (.w4 211744346724836402 17662909320466890 22309209052840079 176137800682511522) (.w4 86353541076687354 266916074890143850 220751541745947074 206820046489986098)) (.seq (.w4 209352247499364090 44550812410941922 21049143221355758 70375200457334) (.seq (.w4 61293038104018954 289145842008359511 206960779708668410 162914794817493499) (.w4 107317710273325318 242003464979556074 241158602121878322 164456645267100014))))) (.seq (.seq (.seq (.w4 250414652815512350 215124284123457642 326030458710334258 210191793342715778) (.w4 244995171778761282 161920965102341405 49051930332961502 47365305427498978)) (.seq (.w4 494035106857602 359655096035115010 244958956506121830 119981885055369814) (.w4 42433634947896134 157004735195582894 211603703759709234 164458169693307210))) (.seq (.seq (.w4 21081827805434634 109850972268335637 121671894551825462 81427333729555342) (.w4 242000677567009658 241158602114145282 160239579930497422 365466461810922050)) (.seq (.w4 162903889760427697 227644758212280330 81423670124419042 243976135018222458) (.seq (.w4 326025133094542022 398752188845724226 369228067142043898 84516845441850854) (.w4 55807385719214974 359654795409822158 121610326 0))))))))
def a8 : List (Nat × Nat) := [(1235,86441664383091659770142731),(1245,76774316596303035959246877),(1212,23203769509357040996381784387120612172370840625156),(1226,345760949545172387954773313587579193630731),(1934,84415146007955932702986949464895692973),(35,345755632633144671871877264581667091357700),(1662,10921229153002664042501),(149,12756327522323548170178098958732243438820731761815837240172549),(2596,190084092651658477934746834635955007255653138305359877),(1792,104501291460834756660839481368835900585613936104688339594539794440),(927,2369869353003031036503602723506097597418126030123115216704718875224650765544357965580914263187461)]
noncomputable def s9 := ReplayFast.carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s8,ReplayFast.get4 s8 0) p8).1 a8 = true := by
  simp only [s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : ReplayFast.Good4 f s8) : ReplayFast.Good4 f s9 := ReplayFast.splice4 h ok8

def p9 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 16959320587436481 176134837248262154 230459409191606242 156997494024379078) (.w4 209347552957763954 104395216837613398 55807789626889085 211555391577250)) (.seq (.w4 127444936167195258 104362201518906786 172192959440690178 326025128577538758) (.w4 17662909272627074 210197750505608942 21081827804779074 14715651061653589))) (.seq (.seq (.w4 70375208983454 233842477306151546 29067121231861466 352361279166171) (.w4 243407356622864538 211744346753275874 42579504777593162 175994679732246235)) (.seq (.w4 175576616212831802 51300517784782242 359663398212666142 53130491356195674) (.w4 17099843219423862 176133449860583366 66221586151841586 58064910608302234)))) (.seq (.seq (.seq (.w4 270854650092390650 161080594743630558 158260604910245594 209352032757547606) (.w4 5002458123671282 158130635102421494 218225662810860578 157138755434125446)) (.seq (.w4 392552192950997450 107317710184188826 81427333992360858 365432334065801642) (.w4 395409333110773706 211603703759709234 71822782173762 14988557549896094))) (.seq (.seq (.w4 55802957592471534 106471777659164375 84093847027257006 235813807378077886) (.w4 230466461355544982 61010390735853538 14566787458859022 395409333156521966)) (.seq (.w4 326025128577536398 17808525847761354 275047213593593394 495830373044630) (.seq (.w4 215686770072947690 131811440640461066 178246595342569398 235813807378077886) (.w4 353361444424716686 158121147398818769 26389402241638763 54817529066361262)))))) (.seq (.seq (.seq (.seq (.w4 54969454932993990 7810932766737642 157143269145249222 17803646808822218) (.w4 5143955682559538 307727879533856118 176132982065399218 173611380976189926)) (.seq (.w4 111403482656346910 102247488396396898 80858005725580258 243979566476494198) (.w4 230603814565260358 158130635102425978 11615732913215618 17808616048628290))) (.seq (.seq (.w4 364761176844994150 364728844117157689 17805051178592238 164456988924908382) (.w4 326023183179389638 366385843434492362 370074545023159610 164034458314153738)) (.seq (.w4 215123949157159502 70418193130918 4151977258057950 386821756606808562) (.seq (.w4 230183221355161094 229761021598570890 5007156820515170 399354754711624390) (.w4 175298491244025914 7247991395221647 53839697976033398 336583760382864114))))) (.seq (.seq (.seq (.w4 231731299211488322 236097086376057542 175714158271702167 346152865747895770) (.w4 398787638346977762 395409333105918014 338443708693287278 84093847268428753)) (.seq (.w4 127447577569078342 236097086213525902 178212734928753218 173600042249166702) (.w4 176138221666501438 84099001114758098 127445760955851878 52711551787928674))) (.seq (.seq (.w4 326025132873552326 173575093694566978 176136155850287938 141942108808355538) (.w4 261000238631162254 139402966954480194 220894688636377362 79738233950413874)) (.seq (.w4 268039843660006986 128428213237786450 176137049175435450 128857061369914882) (.seq (.w4 139402966954477886 250449251881651754 161080585955777786 295337858006712322) (.w4 157004735195588226 235951280761673862 150634883092648514 175996483603859722))))))) (.seq (.seq (.seq (.seq (.seq (.w4 250449251927920582 161079430725437670 330532125696663210 241158614800598490) (.w4 164458955959507078 330569242786207474 11471421745735369 29214975446946282)) (.seq (.w4 80858942049952166 139127479300330382 250449252108672610 111538417452653818) (.w4 229623299146059714 338413875842589666 220892313737697990 164458955804845106))) (.seq (.seq (.w4 277579839843930890 127445761027934550 220892313501634150 346886072503968818) (.w4 399908839625789297 75744177367226 52717427178284546 206542849271989102)) (.seq (.w4 4584420475474718 156299308281036918 164461704803195590 298971938073940746) (.w4 89164850439850794 82721858326169902 325462243110886153 83109414744042550)))) (.seq (.seq (.seq (.w4 127581146758711554 236094333139358030 85677345623841330 79738977763007929) (.w4 175686761596781378 43137262440615462 160375743277891910 375841986106561350)) (.seq (.w4 81146494617980482 80998743237791302 234124776971243054 111396335892241826) (.w4 338408262253743722 171500558995098986 159955360630379074 156997494024379078))) (.seq (.seq (.w4 329581962853554306 76676243727821 79729009320860346 241158580536677262) (.w4 51866667310328806 206684145259554195 40047986836570114 156997613967968474)) (.seq (.w4 72522338538688982 54256150810787858 100561997082733406 112947205527242458) (.seq (.w4 149820010742354418 108300738051253222 176144947620289414 11471688311577274) (.w4 327996162099581826 334324483013814490 81278384245254090 395409333179062782)))))) (.seq (.seq (.seq (.seq (.w4 164456550777819534 57776426348909322 102249635828011898 398782140853587526) (.w4 72368366456391 342493690908845678 57777530054191106 360400560910827654)) (.seq (.w4 50885851402798497 141933759472934942 295342981587609198 4724569587910086) (.w4 157004735195582998 230603608241019014 360397936548185706 250732088361427249))) (.seq (.seq (.w4 360363108573710806 241163635872042566 80856206211617658 361489492942892102) (.w4 111397070123897366 175441346170129506 343617048243382307 775690477708606)) (.seq (.w4 160652081336090626 4724569527324231 65514848427022746 342662152720950794) (.seq (.w4 335458289855039137 268884341605765590 162343125991494542 292810939645855975) (.w4 250766053144200610 286340871872380969 61439565367936838 53972841818555826))))) (.seq (.seq (.seq (.w4 72200611505702 57779776488285706 268918852672068051 172897033120450545) (.w4 159248219999896602 165862671320944126 268884342416940778 71851863228749818)) (.seq (.w4 16960033486604226 351846092578946 53833723541653414 393019673448480782) (.w4 210059439779154830 5137084001620766 126178195764091358 107034109184117594))) (.seq (.seq (.w4 80156762156896654 360363310480167810 241160715064643142 395407207115329990) (.w4 361493526913685650 399342775986492254 398782140853588854 397519695352638310)) (.seq (.w4 9086065903701507 268879454701687690 216481399898374 53833727878692874) (.seq (.w4 342495164301771074 232568701847144106 175713200313017866 128574693028073090) (.w4 221597929350697354 361493526856538262 336695474 0))))))))
def a9 : List (Nat × Nat) := [(2138,1059748007815677146749660905617),(35,5152160415547261713026124328722461),(587,740488994506241707410359360314063786655760),(608,22107520670822730047360616230249001858342289760272),(2341,1557170384036994007722191794731130648028764331314610692125),(913,5537380101445782611352142316044317),(2560,45197037805137215332722506440080859153),(2434,85407077187843681658041006517588869134),(2441,58492887551261981548956419365984796701),(569,5664735046528258452427498838653566234632396872),(1781,2256098360914874400115967800973075510181105753432812437518),(1910,1257823553659578503771459068077),(2568,91393219389734509875292897718665553114045529807506957296851509227631188278729275139535367652668370984090187418303417452213805062)]
noncomputable def s10 := ReplayFast.carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s9,ReplayFast.get4 s9 0) p9).1 a9 = true := by
  simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : ReplayFast.Good4 f s9) : ReplayFast.Good4 f s10 := ReplayFast.splice4 h ok9

def p10 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 398782140813223969 157138231512734406 174447804195476234 175431042533759378) (.w4 399347972594672790 218218267095018530 139130124972371015 366835529796095006)) (.seq (.w4 80158685457651846 173602881264227202 217094170975601866 5420414131048890) (.w4 360363310700106526 57776426502925286 175997144856728442 161920379966037466))) (.seq (.seq (.w4 154187103625089418 175712710672983142 232148069953507862 176138337682392518) (.w4 175439228732379534 176033944208215402 66218571041283029 268039801628856662)) (.seq (.w4 144760389048536626 238205472645783058 225815767600405050 300978090441509862) (.seq (.w4 220899554908900446 175434512805733426 104502500772220266 4716293125345859) (.w4 56655512911118471 57777530169791042 178250336165892630 176032647141464474))))) (.seq (.seq (.seq (.w4 173601008298827677 172197138200856410 84095474946613610 398500631432431959) (.w4 175997591604364738 144753109041226462 80856163184873330 84093915714751470)) (.seq (.w4 160661792455070094 161075818669215082 61433479208838202 60308116207503094) (.seq (.w4 53832100072063398 492832469226006 241160096847955454 398785113023388050) (.w4 5006237665925530 157004597902250870 162945486862095114 79729369909764225)))) (.seq (.seq (.w4 142078826133263234 494683747455462 178250439553123838 230323937368810554) (.w4 241158920078562170 175288694524809582 171535945440106554 156300630917710053)) (.seq (.w4 398649207540876794 395409333267665674 175295201465281570 386829151535988878) (.seq (.w4 397513579189316454 397554879724722886 30761211004523453 238205472805815142) (.w4 170654566492345110 16963280689238862 80854307702637186 53844194661695498)))))) (.seq (.seq (.seq (.seq (.w4 178113743466595838 385560681206719966 209213296778615222 209353991316904378) (.w4 399347448972253894 175298491244025914 265056007524253838 84517687252290390)) (.seq (.w4 68332970541353815 45952767844231986 232010678345859074 5145857441765846) (.seq (.w4 53560851569387014 342526899803193818 230318482442757669 139130124972359827) (.w4 102108314199723038 104254646926904210 88596948383375665 335420873121799686)))) (.seq (.seq (.w4 391742801182393842 108696481712112922 241833445745564170 363743492819589738) (.w4 217796093000879550 270851763893111418 242000595957517350 265224360498989895)) (.seq (.w4 243515603850562610 217793795367573746 364835094073643342 128148237192075474) (.seq (.w4 243583845604042883 31290935933217729 3167845493973218 360042434485099542) (.w4 17670295728786030 96590141253943386 82826947584528606 223142222465306958))))) (.seq (.seq (.seq (.w4 75928387171752142 57639502907639326 111679172351793995 53664876688248746) (.w4 16265416975255662 16297367434893730 53693209638020413 16818660287119382)) (.seq (.w4 493995617915350 31033812601348114 215123820169955963 211129911805970) (.seq (.w4 22423546452967918 251850386106943494 340480761111316186 45950792111040558) (.w4 26677529344967942 249458579142678502 46373687660714854 61020092919251258)))) (.seq (.seq (.w4 492591966127526 8233390029471750 922479525560546 159392238763312582) (.w4 215123833008326087 70379538416254 340554354260902118 276058453934540465)) (.seq (.w4 301710893647861730 308286849099177697 66790261242660138 60587490884911122) (.seq (.w4 159955188580681398 91834128823456178 84376915430154310 127863914695788895) (.w4 81700579526641970 120122386306763450 155871559477037990 127863914695789479))))))) (.seq (.seq (.seq (.seq (.seq (.w4 128425434292719159 141661814831255570 33857584882356670 314344578364936546) (.w4 244539883847091198 206818603338238194 69461364918425430 33426818055603110)) (.seq (.w4 210057017312346422 248195154283889591 225817202131933978 155873414945250014) (.w4 86243637021184402 13980431043734657 242038086652723442 115795301239433857))) (.seq (.seq (.w4 337558868206757425 63830848518292178 282256156131894651 258183697629512662) (.w4 42996503154459530 39371937311687302 8523472150921509 319404479511730658)) (.seq (.w4 37657515248656702 1196889297715506 212263776101750 14988991333990414) (.seq (.w4 39758699322868126 209774077611803162 2745074855384898 53974933491843151) (.w4 209498156287597482 5287999400415634 98448649892429975 335449583999421167))))) (.seq (.seq (.seq (.w4 53552403229516170 68470899061358610 120973458736779734 373317090946092399) (.w4 81419594222342286 261004563508170618 235949416647953002 263647893654671130)) (.seq (.w4 234440624643312006 388198603785970249 222301651402296426 157595611020568491) (.seq (.w4 351773848228276341 206117050559309146 53832100045455842 335272280207729982) (.w4 158964128370102634 212449709050070051 229230966818281850 139545156333934865)))) (.seq (.seq (.w4 147575189153618054 236094281637234950 236126206091792842 143344338308111229) (.w4 127617611034466434 25409612786247105 40470723320029594 7813303629946787)) (.seq (.w4 156296014085036002 132193994366719730 367819975087296018 128148679510395186) (.seq (.w4 160241155082918018 131945456432261615 93946183095130242 150522971195803986) (.w4 286474217982201418 206678440277282538 15806526855518618 58054568297825466)))))) (.seq (.seq (.seq (.seq (.w4 296147215426584730 71770248024430 159386105596675346 245516550590602355) (.w4 336896755826369894 300444256251481933 317261691231610553 149121279689428266)) (.seq (.w4 226102508207280314 134482913450236190 73676777415810559 73712541610082658) (.seq (.w4 19950146745343237 156292951609248209 53557660525431251 11751947497449010) (.w4 209770616057038106 259345198668650306 235070899343265521 103375557205760278)))) (.seq (.seq (.w4 152918880064737670 150210063543897866 235953595596350034 209781241885003951) (.w4 340938328892287927 14568162084593402 214560595324899694 119982121279986731)) (.seq (.w4 226104800675861170 351076470365297178 209774661817015242 147143524494938134) (.seq (.w4 376827096900636190 80715417148658110 59463287807190779 214560595472490874) (.w4 342908743727228027 292496480342581246 18515742845143806 168684731170755282))))) (.seq (.seq (.seq (.w4 40603953105539810 60589037095944346 211125607269078 68470881945845762) (.w4 247066741916112738 169382749308000034 80996900715569726 266633470424848894)) (.seq (.w4 157425461569196998 30330876658652902 237923524301787814 147989250991923778) (.seq (.w4 81421282161003878 81559867853310214 206397821113801214 157421166575951258) (.w4 37931010348587199 208649882948802526 258182924558960531 168675067391444882)))) (.seq (.seq (.w4 208649685344262334 222898123377283802 151651904472289061 75368706883789726) (.w4 335455639714861754 70392416372862 40610644531675874 65940643840463358)) (.seq (.w4 30340725098353130 208368412223014678 152211938143311658 268744627149015306) (.seq (.w4 308428668969750038 234119283708333598 178111428521432014 169241633991104222) (.w4 157138574956369638 79876727111881218 232188227897990882 0))))))))
def a10 : List (Nat × Nat) := [(33,673468700737142753127708106764),(2824,5152160415547261645470480650723357),(725,1059748007815623096957062693009),(1648,5725409549985241975414214153918935722254463391393991614529565),(2433,699647465568791580174546394455219263234077),(36,58492887551266817362915338473429000221),(740,40213934100578069461883013259053899915),(1921,8113934449322990018030525459054732),(2783,436943829086852428128634025156980097941533),(2620,2636070444409751088871956693746704489102335486944447905838),(721,99564777788871887280144040025130684011570630923747571245808615454),(1062,5129754001116138802605533489143436910565359692),(1941,732327202913642711180652108708548038475915),(2592,39050555330984617467827931429823676555),(1730,7707939608950535906315117418520635),(2800,1271286772989444530107196610960361119270780942),(175,1863739089191905412789846276214039911844731480944350044167),(2558,1094414559713287559134254817338),(2104,703197093778715201004110077981),(1079,299482049345725237862936453086945765056540),(222,124527218453944467641696284),(1746,296752478378433107995554098862325057708039),(2027,735052120649857230411667324109165425729664),(115,3204902994909851267260653502676999),(2217,710616272382330493379115876384),(670,174245343363429125747614138636619267440657),(2584,390685365889554734267990047553005694681122),(370,1873427312119109967589734817535353464522104840),(2571,1177074816714740549358072132734641348800393378324279410699),(369,431406048877870830086396095387076937578019435395983560180617416130571),(2419,45362217813329794616469363562782146568),(2143,1427402879079615826544660314652244878253359108),(2403,9745697252654069412612654702248795896129683739493731336648135985080680459),(599,653410604294076641180587298246508460253321),(745,22107498345574043816792166472781898360218616692875),(909,162609451885648834334965899),(1006,5132046386646391744037409025826956),(1737,45759202158173180754256650165431682753273704160520400705163373914208136500000106890706949),(237,5820739520891810474043226809061247650455822341),(612,6088432871414116792557212115610914755215196299),(2848,2819537217275988353749077822013469),(1719,703179262159692805579393417241),(822,1010224361172396953448417009812),(2398,27495770848586844987227510682141059769749339389964),(279,2029601940296263194266223483192815470644666409),(19,8637990878450946698146108278976795895031733349294545295204358),(1770,18943324569748643490863135332767981574),(37,10425440810485041666326060452642827),(699,1025081454663512473875256557598),(416,4114789681140929561417258377687987375380348945),(859,8356897508659123015906426432462876),(2652,2832524072428929844388798599189191431252320402),(1665,71454077744452045857006338251684962442),(2194,6021876403910135076041390957664226043787231373),(2538,67466515421838616918402035872989069446),(1119,15496291941598654406818),(92,215079393547384270747532966875321587695623),(2499,10404368998033204142090),(264,94905178124558541550600218),(1628,1261054627055607815),(916,91389556759075190464116653998346616972),(1677,2698692376322243440315389426097379208707817610),(906,329432381471098381236030096775389629210634),(2024,1054478169158807382524692473076837168663519870277472305157),(1468,2312457161982674906908248235900933),(2683,1173638189825783629827318177949),(945,91721640634182200677852436050463662226),(596,329432381815899344498551265379857831411851),(954,584375708811380071603515924625),(2035,344181789218260287740983902225),(82,86441553765687508974428189),(2065,85837090846872994998116381),(1820,174243515390862339655274885629153625907207),(2393,1605808837344283675308183055120758000526147592),(2134,1569456541487988387930554224727608008158535675883442757710),(979,1257824460501553204928276029597),(1607,23386858736340629297913519981454473903369327100028),(1919,1188498911459547662181922480281),(523,94904624852843468236890143),(141,702370720573222911509801739656812906610704),(628,990420041143402309181942907020),(1842,14251068366853056412172941703603317834259401777164),(956,143870437670901271776952412),(730,10953026134211155356902744455938184),(1857,145080507314753109405327505),(1067,46408052099177885942279437094967528328119062904978),(2797,2312457167423911006330355615768586),(1802,702364075285184425700319237269489134575628),(805,593492993420933086136615688296628801142819),(2494,7849923941297756644607055992586317),(2334,58490575391229486358473696681992151072),(2047,23020078205815883421456161959633011881813943230476),(2436,1188498910574090440246249644189),(484,1272658580085120989870411964451),(1909,190832472878451585100991840039343356184323488328474655),(1649,1233522471283585323443280339692124714483101164508221883019875708067871)]
noncomputable def s11 := ReplayFast.carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s10,ReplayFast.get4 s10 0) p10).1 a10 = true := by
  simp only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : ReplayFast.Good4 f s10) : ReplayFast.Good4 f s11 := ReplayFast.splice4 h ok10

def p11 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 169382517385271749 79870098997418439 75753528444261066 287177145000069230) (.w4 151222996100518394 289578263812313810 162626933164022518 80996900859348386)) (.seq (.w4 81278384305540134 206397821113801214 157421166575951258 48488894580068866) (.w4 55980043400578674 51732518258807309 51585467117408710 230327136802118086))) (.seq (.seq (.w4 144895804982109822 139684437612105678 178391911244695834 178111428521432806) (.w4 50881431877785310 40607590848464370 50916951170291522 123924506026771501)) (.seq (.w4 169663403799024046 53560851427820986 208649698270970934 169243222843920782) (.w4 80996900715569726 206397821113801214 205974749635747226 287146690562431378)))) (.seq (.seq (.seq (.w4 169520067825305826 162626529684557446 30329850207736534 60025301163118998) (.w4 208368880224109266 81420981507921706 81841351427164422 63966427702827518)) (.seq (.w4 266637134023561930 206256233202389958 27626762069284586 24989483403905186) (.w4 168111803871331514 208649685343607186 169238781847736718 288444972131324623))) (.seq (.seq (.w4 168394915462973946 35262602926822070 352481706226163458 262130437777463586) (.w4 169523357874196234 157274708041994658 79873487518631186 281130247841972354)) (.seq (.w4 66788551824704258 25684593772790546 28641378131182290 208649882948407978) (.seq (.w4 103374517922109394 159390155670359202 126886345565081998 178391911243647226) (.w4 178111428521432806 169238781956527838 169632661607223746 169523259043161278)))))) (.seq (.seq (.seq (.seq (.w4 234117368425947154 266633470450799566 46377806525830086 158119330547826702) (.w4 40609132837144346 152916466303866658 282671904967427802 354736838932371706)) (.seq (.w4 165585379669905162 157274708041994962 162624794420257034 208509123990981810) (.w4 81419362245478650 206256233273821446 205974749737457386 169382448624111994))) (.seq (.seq (.w4 1337184649154962 211787008901138 63970013876519638 208363090802447050) (.w4 161497872334880807 330984063619735811 6413157172056786 169668420429619042)) (.seq (.w4 253824825768222978 211744694767265646 159244968477263018 50597242550421342) (.w4 12738196604780582 212615929069734 25543856284565526 24981679448720098)))) (.seq (.seq (.seq (.w4 214560668486801186 81419976544819142 206256233273821446 205974749737457386) (.w4 157138196935807354 169238781847736718 288445861250798018 279019124075762382)) (.seq (.w4 214560595328959838 158826527280891231 46662987909894878 80010544222765078) (.w4 168679023034435138 86072405538706130 169664005203240126 158400968737489746))) (.seq (.seq (.w4 159956958184931366 144892583756501710 178391911244171530 178111428521432806) (.w4 159390387587061470 24419918261224578 64811922165538678 205978396185395202)) (.seq (.w4 214138636410361574 40745944585015806 168118864949584139 234123368186315946) (.seq (.w4 266633470450799566 169804583813452742 374293933860233079 316874541844860482) (.w4 234119292298530382 220754896009368518 220895453121810022 206397821113799370))))))) (.seq (.seq (.seq (.seq (.seq (.w4 266631975768233694 158411448779188623 40752584856244566 140952947885806206) (.w4 80715417180900966 234119292298530398 266913510867276742 169243570941532290)) (.seq (.w4 205975612969653198 160659979919758042 80010737451992366 270541719922082318) (.w4 167691296583388778 30756271700513294 263957993424356210 80858478134111026))) (.seq (.seq (.w4 206256233273821430 205974749737457386 160656638437036410 162595241645376014) (.w4 30329875937303922 234119292298530382 169243570941531078 205975612969653198)) (.seq (.w4 24461275563889370 84691367172443713 240595828238130521 306464696465555982) (.w4 128847754168566914 234119292298530398 220895453139506118 266912733401779746)))) (.seq (.seq (.seq (.w4 206256233213401218 157423017732806378 39202933828719322 129841858703987386) (.w4 133912465632336466 234119292298530498 127303799411643334 206256233261374882)) (.seq (.w4 157423017732806378 306493507112342234 162628921764158809 31033361514566314) (.w4 19363278337934154 81420586521399934 159953591014983942 266912531669523706))) (.seq (.seq (.w4 206397821113800834 169804583869945566 211464494294209226 212560122812842) (.w4 205970716557770754 389110505922959078 374859263096591017 158405135177296578)) (.seq (.w4 40745231872237834 142648867068772902 306461058597588902 80715417180113122) (.seq (.w4 234119292298530398 261002536356352966 220754896009369734 205975612969653198) (.w4 169242011771936154 282363939526880050 168119143965463034 7530355677404102)))))) (.seq (.seq (.seq (.seq (.w4 159952448535073114 129696332424220194 313919922176462758 81278384298725782) (.w4 126877317581573662 178110436266936570 178389931394276602 169806065577563878)) (.seq (.w4 395409170000318842 167971066534461655 7534418800090766 144894078539862274) (.w4 127158783968087574 133355966509811970 81420569303257426 127302493716547846))) (.seq (.seq (.w4 261001973770296738 206256233213401222 157420062795306730 162349507171556762) (.w4 87754915909403126 129694477112122714 128853268874334166 135187744347590178)) (.seq (.w4 220895453196131746 81420586394129098 206256233273821446 205974749737457386) (.seq (.w4 148552702196945274 78752205027609534 162630515294540294 166564060868577726) (.w4 126879267552171994 81139042614970618 159960029172533502 265364603908329062))))) (.seq (.seq (.seq (.w4 81420569341530834 127302493716547846 261001973770296738 206256233213401222) (.w4 157420062795306730 211464494015815066 634772588272042 205970089473671170)) (.seq (.w4 47540621684578022 160372195770828253 64672833992198370 261002553585373910) (.w4 128853268908021894 178110436267460874 178391503395163682 157423017733199590))) (.seq (.seq (.w4 235247631828587226 53270979953105382 210333617308895034 87791294245705594) (.w4 129839534993641997 63688904298795462 265365707663804658 234119292298530382)) (.seq (.w4 220754896009368518 266633470450799566 161219957767344506 47217438136801822) (.seq (.w4 205975849197705050 368385330296162751 162622255996543690 375848780709039722) (.w4 169523194684576482 7775 0 0))))))))
def a11 : List (Nat × Nat) := [(2112,911161652015362438440394555409),(2351,14278928463462424764620),(343,1327110411319238047176608473120),(1203,42373280472426809054157632778161905695),(2013,4888573283621143996779236348420127),(601,9330490315996827371433191858741324),(2764,1445698366440276003),(2177,4198954001754120803487660489818147),(53,40047192327031715000150356855274061859),(337,1355626373892866083),(623,4198805444113334344514681704914979),(1943,558205055030820551811400991282556923790001153142601019716956398886230180114764060313329623053)]
noncomputable def s12 := ReplayFast.carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s11,ReplayFast.get4 s11 0) p11).1 a11 = true := by
  simp only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : ReplayFast.Good4 f s11) : ReplayFast.Good4 f s12 := ReplayFast.splice4 h ok11

def p12 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 128849931807694429 178110436267460874 178391503395163682 157423017733199590) (.w4 60313192955712218 210333617308894806 273564778874738554 52858590012311205)) (.seq (.w4 133916803266581006 129693948749353422 168963702098825942 353684163987902) (.w4 211465191063094590 159952577384094182 265365707787803898 81278384283783506))) (.seq (.seq (.w4 266912531629677054 206397821113800834 169804583869945566 87792187549618890) (.w4 162345784518188709 162623780910734682 301252680641085522 128850348293165014)) (.seq (.w4 81278384298724958 261002553551165950 220754896009369734 205975612969653198) (.w4 169242011771936154 273565672186384722 166856359196296237 377679179977790138)))) (.seq (.seq (.seq (.w4 162626954538324606 133778217675067066 63688904298799590 132932925235076702) (.w4 156015604208442618 234119292298530382 324615936895161286 169243566652068298)) (.seq (.w4 266633457566028750 214139267728609658 47780383774545886 47921125572019890) (.w4 214559182309759402 129841801693861606 63695849069285902 234119292298530382))) (.seq (.seq (.w4 266633470450799566 169804583813452742 264380333986519582 283380016052633682) (.w4 142646638111035102 375844640296210022 64952191319085762 212168234064085002)) (.seq (.w4 231171231010194770 156015604160596414 167970954732179942 208649882948409310) (.w4 129412052784715730 178110436267460874 220895453139502406 220754896009368010))))) (.seq (.seq (.seq (.seq (.w4 205975612969653198 169242011771936154 41874532073839134 168679070268858934) (.w4 328983450489919702 140671077556363634 234119292298530382 127303799411643334)) (.seq (.w4 206256233261374882 157423017732806378 301290957392122586 166849440096922097) (.w4 42715126982454246 223711590319067818 140676691065377506 159387694572048038))) (.seq (.seq (.w4 169527498259499250 81278384283786614 266912531629677054 220895453122336898) (.w4 205975612969653198 169244966709433050 148557822001650206 42152155883442858)) (.seq (.w4 378377700435106674 80581564595637866 140673676159292118 265365707731053362) (.w4 234119292298530382 220754896009368518 220895453013938102 205975612969653198)))) (.seq (.seq (.seq (.w4 169244966709433050 69033182583429662 231167778007886754 3596977128408394) (.w4 162345776057747018 331793819620413114 395411519254499454 372748368287827146)) (.seq (.w4 214138636410491310 152211650354809538 131943892932956034 235810543045642514) (.w4 265365707731311154 266912531583799634 220895453122336898 221316935532220870))) (.seq (.seq (.w4 378377885082522126 81420929991514710 178390201989531910 266633457566029542) (.w4 235247876684190074 210338629750659675 206257074913477974 132621274896865234)) (.seq (.w4 37648422889918970 221321247615425114 214842147779320402 81420929957173034) (.seq (.w4 160235065991694598 178391503395163682 266633457566029542 235247876642247034) (.w4 159959530737173570 779010475727447 395402839085098198 13442657340297862))))))) (.seq (.seq (.seq (.seq (.seq (.w4 37648422889259334 208795611275924154 38354914993575898 169523186301468686) (.w4 160379939473923446 168115016656951506 237216955988910646 156011438246793922)) (.seq (.w4 81278384294793142 127297825034934782 220895453196131746 206397821113799370) (.w4 266631975768233694 48209643463875102 28220278039976782 142638271597581014))) (.seq (.seq (.w4 208652897971671014 494967257765842 265365707731052898 128429785261740714) (.w4 128857044183751254 81420929965166930 25127077170579718 261004409059741218)) (.seq (.w4 206256233213401222 157420062795306730 166818680700607898 43278115708674998) (.w4 119138654233635814 81420930120356522 127302493716547846 220895453196131746)))) (.seq (.seq (.seq (.w4 205975612969653198 235250848748081882 3597230897404219 381051927456581082) (.w4 151508998253646342 168675200536488934 313638352766970370 223707321121575594)) (.seq (.w4 237216955988774622 265365707944432322 89304492829249874 81421282140688286) (.w4 160235065991694598 60453488153398818 141516426118758414 178391507684623050))) (.seq (.seq (.w4 169806065577563878 235247876732424570 19218220226485623 169664005202183642) (.w4 381621328654176774 166854838863996118 43278094234102758 89304497071391910)) (.seq (.w4 160236371686787778 493038828854690 168678739698329954 81420929991518722) (.seq (.w4 178390201989531910 266633457566029542 235247876684190074 259602020541965527) (.w4 388658636877140614 161923013900047074 331793759423111570 214842147910783674)))))) (.seq (.seq (.seq (.seq (.w4 81420929935284010 261003107654109446 266912531613030534 206397821113800834) (.w4 169804583869945566 38351367375360714 331828694747250702 168117864104923841)) (.seq (.w4 143204769037233126 169243570941535446 205975612969653198 266631975829181146) (.w4 210338629750662359 211125603730778 206257074895258402 258295406707021778))) (.seq (.seq (.w4 166846073065640454 162634303228940994 160092846642500306 162204102468508794) (.w4 81278384284309466 220895453156415998 169243566652068298 266633457566028750)) (.seq (.w4 59046555561038202 156159618551580342 353890470270862 159954608919479634) (.w4 258300612200044498 162623780910731782 166851776430019266 160515230912025298)))) (.seq (.seq (.seq (.w4 65799953509982758 71990464687078 144893193681182550 178110436267460874) (.w4 220895453196131746 206397821113799370 157422059921413854 372743252997774746)) (.seq (.w4 208508956312670698 227084767413866838 395125623897690562 156007645579778754) (.w4 223565651457938054 169663000155988518 128851538078406434 234119292298530398))) (.seq (.seq (.w4 261002553429529542 220754896009369734 205975612969653198 169242011771936154) (.w4 36912326698015262 168675028734910522 166847155333173886 162626215805522282)) (.seq (.w4 148559824365623442 128424966389698326 210333617308895034 27100545851010086) (.seq (.w4 214842147758608786 132932920945088298 234119292298530398 160236371686790086) (.w4 178391503395163682 266633457566029542 235247876642247034 397688972821726274))))))))
def a12 : List (Nat × Nat) := [(178,62568257187331574002483235),(2648,2368936290051227683),(1885,62564715394448425383911437),(2357,512559465110075159535709085708),(1613,1364633573147607075),(2825,10689577639472874077555765394399267)]
noncomputable def s13 := ReplayFast.carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s12,ReplayFast.get4 s12 0) p12).1 a12 = true := by
  simp only [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : ReplayFast.Good4 f s12) : ReplayFast.Good4 f s13 := ReplayFast.splice4 h ok12

def p13 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 159955085815916897 210338629750664231 211125603730778 206257074931697530) (.w4 36910449851307986 76774067294775054 390055776742478522 221457191921062414)) (.seq (.w4 160092846742376042 220895453184857902 220754896009368010 205975612969653198) (.w4 169242011771936154 60447921639463454 212166645273133070 352059952211269514))) (.seq (.seq (.w4 166572135478924002 132931344503344826 234119292298530382 160236371686790086) (.w4 178391503395163682 266633457566029542 235247876642247034 159959530737174646)) (.seq (.w4 374012218450811031 158969751504094234 17107741845034798 159959530737173570) (.w4 221492801492423150 166567737356255937 260582798004785830 208649685392102074)))) (.seq (.seq (.seq (.w4 212166653560164034 86487952156594702 220754896009372038 66359755193650786) (.w4 159950197972604890 169243570941530090 81278384284308186 206397821113801214)) (.seq (.w4 157421166575951258 317897981230781098 133916893820031613 86488278574108366) (.w4 81278384284311942 266912531629677054 372743252997773442 66643154451109774))) (.seq (.seq (.w4 214560857327077218 261002046728111982 206256233213401222 157420062795306730) (.w4 235254847372598682 18377858120846947 59607482581848438 169523396636125986)) (.seq (.w4 129553756567179034 81419362367903626 266914082165033222 372743252997773442) (.seq (.w4 214837805408257894 143346013182564306 220895453360886442 206397821113799370) (.w4 157422059921413854 39767902252015002 305719292998394354 168929734255117418)))))) (.seq (.seq (.seq (.seq (.w4 168683210907649154 234119292298530106 266633470450799566 166567621581280198) (.w4 305793934240850634 162626877507578245 318850450330948230 38919106155581358)) (.seq (.w4 166566904414668826 167970959073419978 324619140973011510 162201989146938978) (.w4 214842336598755170 140671717573072850 81278384255733326 127301948203538942))) (.seq (.seq (.w4 60448497358413218 372743253014284354 168115304413595502 169243570941537318) (.w4 205975612969653198 266631975829181146 52707957008664419 169664005190789510)) (.seq (.w4 394848694042825350 305334063484838758 39763531085714046 128849768388953170) (.w4 234119292298529526 127303799411643334 206256233261374882 157423017732806378)))) (.seq (.seq (.seq (.w4 60453930444067546 394879089530437646 64389168452020613 77195708548588858) (.w4 224692590661666914 141520948653789690 208788915508417190 81420930027689946)) (.seq (.w4 261003107654109446 38351367274829958 324617491752487030 169243566652068298) (.w4 266633457566028750 214139267728609658 47780383799580638 78184624960248234))) (.seq (.seq (.w4 214559182575173646 75510851957397222 167975112368660978 168681832064556546) (.w4 81278384294790966 220895453156415998 212304826978078242 162207461087188878)) (.seq (.w4 160241005713885358 178389931394145698 266633457566029542 214139267728609658) (.seq (.w4 74421494794491870 302379435340534497 47078959768478262 324612475230552070) (.w4 214560861789297066 81278384294795206 220895453156415998 220754896009368010))))))) (.seq (.seq (.seq (.seq (.seq (.w4 205975612969653198 169242011771936154 372743253014284406 235254847372595650) (.w4 37473386871457634 378382141431288314 208649882948797130 234119292298530718)) (.seq (.w4 220754896009368518 159959530737173570 261009807741620202 206256233213401222) (.w4 235247893855803114 264914685798453626 78463548655345242 144893563133039330))) (.seq (.seq (.w4 178110436267460874 206256233261505786 235247893855803114 78501288623280506) (.w4 40605164475323089 133775292821053019 167978535484465638 150661510807619766)) (.seq (.w4 178110436267460874 220895453196131746 206397821113799370 266631975768233694) (.w4 159110909993882282 38919062036785666 78500094489465538 166567965111556785)))) (.seq (.seq (.seq (.w4 81420693647852626 206256233273821446 205974749737457386 240423158679933306) (.w4 39904161199623902 168964900493788302 308149856870538842 66510530085064830)) (.seq (.w4 397658903819921922 81421282151698114 81841351427164422 234119300888727206) (.w4 261004872887243718 266912531613030534 206397821113800834 169804583869945566))) (.seq (.seq (.w4 166539769819370186 312800593572856974 132931507827970022 139684437612105958) (.w4 81702138598328602 235811097238505742 127303799411644978 206256233261374882)) (.seq (.w4 157423017732806378 168085292325999322 269031612648457438 41030168448143278) (.seq (.w4 81420693961904766 261003107654109446 220754896009369734 205975612969653198) (.w4 235247893810584986 166845630484090587 133777826838813330 168678426308062182)))))) (.seq (.seq (.seq (.seq (.w4 234119292298530106 261004409059742662 206397821113800838 157422059921413854) (.w4 312829107850648986 43281869649941161 166572513725449426 312790285529977570)) (.seq (.w4 234119292298529526 261004409059742662 206397821113800838 157422059921413854) (.w4 283380023704788378 223565651469868574 168396551733975266 40188895941038818))) (.seq (.seq (.w4 159113276307866754 155589891295740618 178110436267460874 266912531669523706) (.w4 206397821113800834 169804583869945566 25168961692701386 43844875383673513)) (.seq (.w4 178392903452525778 169806065577563878 94649557171673630 119139431549832094) (.seq (.w4 178391911244171530 178111428521432806 168076972901865182 37789336483211942) (.w4 109432942916469878 178110436267460874 220895453196131746 205975612969653198))))) (.seq (.seq (.seq (.w4 266631975829181146 166528860531528110 383871629327926386 43137193535017666) (.w4 308154113266619066 395406120463568870 140671176407843958 234119292298531046)) (.seq (.w4 127303799411643334 206256233261374882 157423017732806378 331757502315041498) (.w4 397654540123446646 169635994563187402 381056888143807310 308149861117924034))) (.seq (.seq (.w4 144893537164791934 80857559048849674 80996900715563254 220895453156415998) (.w4 178391503395163682 266633457566029542 235247876642247034 384148103756098598)) (.seq (.w4 109424683579282114 178391911244171530 178111428521432806 332253204819285726) (.seq (.w4 169664172578378433 260580006010233782 395412111961696678 81420929944322826) (.w4 266914082165033222 27415367051450498 0 0))))))))
def a13 : List (Nat × Nat) := [(475,1652863949299318819),(531,62813081383944635405935520401037172781),(2226,114248028330055632177963037),(557,631409873373969077335639826467),(2222,512569140095548129796268777503),(2825,932286909139779619),(194,1483610598075431331630127524882383829200600691479828258820)]
noncomputable def s14 := ReplayFast.carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s13,ReplayFast.get4 s13 0) p13).1 a13 = true := by
  simp only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : ReplayFast.Good4 f s13) : ReplayFast.Good4 f s14 := ReplayFast.splice4 h ok13

def p14 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 206256233081279177 235247893855803114 27420761535615354 307446173690827449) (.w4 395406507005649462 214836611500942010 234119292298530718 127303799411643334)) (.seq (.w4 206256233261374882 157423017732806378 27415805052654298 162626933181720957) (.w4 208644166180602618 81278384284309286 220754896056687102 178389931394276602))) (.seq (.seq (.w4 169806065577563878 159955085693882746 373770763894074406 256503459324035833) (.w4 308149861440492246 214840726050771070 140673482805024554 234119292298530398)) (.seq (.w4 127303799411643334 206256233261374882 157423017732806378 227087116656775898) (.w4 66956695605151598 307586743843494593 129412052730708130 178110436267460874)))) (.seq (.seq (.seq (.w4 397660510252764706 178391507684626358 169806065577563878 235247876732424570) (.w4 166563167784049347 169526398668706318 81420569182017746 261003107654109446)) (.seq (.w4 220754896009369734 205975612969653198 169242011771936154 372743252957403678) (.w4 66932742449074626 11481805991547250 363323496466027134 241017074411054914))) (.seq (.seq (.w4 129693948775174842 81420586355986334 127302493716547846 493103253364130) (.w4 261001990893545826 206397821113800838 266631975768233694 157135448373924554)) (.seq (.w4 168648736200659626 77204667971471386 57915888161074174 29771135243719182) (.seq (.w4 328979056641245966 81420569156063914 80996900715563270 220754896056687102) (.w4 159959530737174702 141516370307387798 206256233261505786 157420062795306730)))))) (.seq (.seq (.seq (.seq (.w4 27380620680568218 166531952822135782 39195740704155882 168679070296245290) (.w4 308152683167551994 107318702354403254 234119292298530718 127303799411643334)) (.seq (.w4 206256233261374882 157423017732806378 38358144772281050 27378323062587406) (.w4 168956550953865143 302386216995459810 109429764679737910 234119292298530718))) (.seq (.seq (.w4 127303799411643334 206256233261374882 157423017732806378 493751745450714) (.w4 166845127965354338 308184766510731190 29489694647456269 128851538072771794)) (.seq (.w4 81139042615494922 206256233273821438 205974749737457386 37483449986388346) (.w4 308994346220061810 29771156491014102 381058374202495614 308149861461463746)))) (.seq (.seq (.seq (.w4 89304303844921766 81278384298724034 220754896056687102 178389931394276602) (.w4 169806065577563878 493751836152186 397658607482644834 166846335070438154)) (.seq (.w4 168922213948264374 321660707375743818 375143727481818014 141516636287341242) (.w4 81278384294792506 220754896056687102 178389931394276602 169806065577563878))) (.seq (.seq (.w4 397661910310132254 388512307275403191 170081798043541242 169523387973184486) (.w4 384997937386033670 142647024633848622 169664005167845286 28640961522897602)) (.seq (.w4 128851705581869022 81278384255733782 127158783968087574 178110436267198722) (.seq (.w4 160236371686791726 178391503395163682 266633457566029542 60451916104929658) (.w4 158404924721397774 235247030531992614 162624794463608611 169659967806182082))))))) (.seq (.seq (.seq (.seq (.seq (.w4 280424576019930334 81278384265697242 220895453156415998 206397821113799370) (.w4 266631975768233694 141516670955098518 11471253392169502 166567909192696938)) (.seq (.w4 374441483256540134 208789026930755982 81420586319157034 127302493716547846) (.w4 493751793425826 397658607482644834 280424593198092966 169243570941530090))) (.seq (.seq (.w4 205975612969653198 266631975829181146 72973712744549995 153338684399354990) (.w4 374863880446743174 129831263026220646 144893193678559022 80857559048849674)) (.seq (.w4 80996900715563254 266915843049462270 372743252977195138 167982327929704898) (.w4 143349689769332662 178389931394276602 169806065577563878 143384453224143390)))) (.seq (.seq (.seq (.w4 166564099526951981 140960034528367238 30329850169070094 208788438556673106) (.w4 81420586355988266 261003107654109446 220754896009369734 205975612969653198)) (.seq (.w4 169242011771936154 159959530737173570 168678198539922470 395230427390877474) (.w4 166849375689835630 264385042125099746 129693897062034346 28785972634915342))) (.seq (.seq (.w4 168114144650134326 167978750231515114 493751958179766 266916611801295202) (.w4 208789228878895238 128849463603435482 81278384262155870 206397821113801214)) (.seq (.w4 157421166575951258 235247893883589058 395411708236041807 345163369701905106) (.seq (.w4 80857559192117250 206256233273821430 205974749737457386 128850047673635194) (.w4 345201053759377014 48312437117096657 24559243645486386 31322283954475618)))))) (.seq (.seq (.seq (.seq (.w4 208649685340982046 81278384254028266 206397821113801214 157421166575951258) (.w4 130256838450024898 24598701704942094 3174335238971185 43136789669282118)) (.seq (.w4 356842326383467106 226662911467393670 153343116715567770 63966908888984550) (.w4 214560861711172718 81278384298723982 234119275118137430 235953595594380230))) (.seq (.seq (.w4 140672275867438670 142644228496232974 206256233261636858 235247893855803114) (.w4 393257680221573498 142639396669165474 167699250988522746 206256233273819946)) (.seq (.w4 205974749737457386 168960536868229498 235247674778653078 377394440828519211) (.w4 329400908458298730 71333034787702 43279004662308698 154183105034523362)))) (.seq (.seq (.seq (.w4 264802538729312518 162626142813360806 81419860461684986 206256233273821446) (.w4 205974749737457386 128850352616313210 140672275875959206 28541704959889814)) (.seq (.w4 120826241269828749 159818917908386482 80857559192243790 206256233273821430) (.w4 205974749737457386 77759769895473530 43279004916588378 231136193847169538))) (.seq (.seq (.w4 634772600463754 206253097800761346 144294562165888978 161923160017803858) (.w4 161787795500379110 234119292298530838 266633470450799566 159952959628579782)) (.seq (.w4 169664224310139438 306571204137785886 113092340008456490 115906678405138642) (.seq (.w4 142641750371801294 81278384298727674 234119275118136854 266633470450799566) (.w4 159952959628579782 56370541826740670 306638981923016270 144372987124320621))))))))
def a14 : List (Nat × Nat) := [(915,113804554338339),(999,900772706864594979),(202,4198889624942146658711792011993104),(823,512565513318278478875140194339),(2340,174245675893554388586867879465661302693894),(803,943348999140770161957879963665),(2274,19083848387945490019916078676514066089519421167989961771048995),(2178,21468113665013218826398038890862109751111976247313),(1025,745937001275887677707229631299617681391693)]
noncomputable def s15 := ReplayFast.carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s14,ReplayFast.get4 s14 0) p14).1 a14 = true := by
  simp only [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : ReplayFast.Good4 f s14) : ReplayFast.Good4 f s15 := ReplayFast.splice4 h ok14

def p15 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 105631450161949157 178391911244171530 178111428521432806 324861713205499614) (.w4 235107164973371678 167693122073862666 156289859166605990 81421234934055722)) (.seq (.w4 159818917960550662 80715417148657230 206397821113801214 157421166575951258) (.w4 235247868050739622 48068905709965718 60025709436141582 282390975123358762))) (.seq (.seq (.w4 287316903334973946 121257413079935662 170085569319871506 107318882742900526) (.w4 81278384304097986 168960206287081922 235108784099234262 126878777943726330)) (.seq (.w4 178391911243647226 178111428521432806 384466812999112414 47641489065712041) (.w4 75648730010812434 39516952760751846 309526558191592205 69453965593610150)))) (.seq (.seq (.seq (.w4 39484731786210210 56367797244462182 223424300027679230 214560861769767450) (.w4 52288905594081730 126884481666584478 128850047599839482 81419594198487746)) (.seq (.w4 206256233273821446 205974749737457386 15246566110466426 8516093379411990) (.w4 168397457920426522 120827894800913122 377116783927430518 384426174115031526))) (.seq (.seq (.w4 162627285542179454 27515087386383014 107317168883172150 81278384262154946) (.w4 80715417148656506 234119309478923110 266633470450799566 159952959628579782)) (.seq (.w4 158966925288739546 235247004763099818 115899441463853867 254424729566908806) (.seq (.w4 384851508810158773 256358521354791562 223427568376681118 160938079256779290) (.w4 355153124218570122 50456285867606018 294211734495102342 354457769347193326)))))) (.seq (.seq (.seq (.seq (.w4 322648558357130214 79729726368318562 214842147758608894 159952646098327506) (.w4 160656973646993218 166564542001644330 80715417148662542 96901035802563006)) (.seq (.w4 178391911244171530 178111428521432806 52288905545586398 322683055595523662) (.w4 75486261485797 161923666788821678 162345389404915534 310690072473968614))) (.seq (.seq (.w4 377399315527438258 150669327655308662 126877326171769786 178391911243647226) (.w4 178111428521432806 235810543116293854 128850047682812466 168958754393756070)) (.seq (.w4 266212012934666782 492604876327090 40040960081593418 395407164042577946) (.w4 264802538728132894 315749638519460566 107318882742900526 126877326171769538)))) (.seq (.seq (.seq (.w4 178391911243647226 178111428521432806 169804661077645022 168115781126001086) (.w4 248446698824602306 57494805499679094 302093046989525602 282389772588359570)) (.seq (.w4 320108738034602674 154604810483477478 214138636404332510 80715417116940070) (.w4 206397821113801214 157421166575951258 167693895007277526 128846890829027870))) (.seq (.seq (.w4 57501667621704130 54396871334243250 43279004872802306 214560595472486914) (.w4 52429617312633282 27058443334911554 214836628587879546 67102960767276842)) (.seq (.w4 92256453852209613 158827308869423182 208362510807793690 91132014184830758) (.seq (.w4 376831821364529410 169806340626653814 223423251773722278 128850047734192666) (.w4 234119275118136854 266633470450799566 167693521488122822 231138049272781342))))))) (.seq (.seq (.seq (.seq (.seq (.w4 353297623490954 390195362943401986 369933425257556966 214559019153822174) (.w4 140106650077171734 142642347373040066 159814283751658198 234119275118136854)) (.seq (.w4 266633470450799566 235247515898680262 168502677148730946 67066272996860330) (.w4 160945225752051722 79450721328763614 237077017307318458 144898601096782742))) (.seq (.seq (.w4 82545017339842790 178391911243647226 178111428521432806 168115811217381086) (.w4 224973837997248414 111538864141963222 128850022055350978 142679808016061146)) (.seq (.w4 142642635059700753 144333160032573638 81421234934058082 159818917960550662) (.w4 80715417148657230 206397821113801214 157421166575951258 322647871249781158)))) (.seq (.seq (.seq (.w4 211741022472146951 27092827969224722 214977834238805838 208509136870381286) (.w4 168114862078104002 142673498770182046 49897948650742905 170086127377001066)) (.seq (.w4 166848452478574982 143201225623142530 328412455973487386 55661678792212490) (.w4 282250491082641866 214983568264077686 129414483736598314 158968175124353254))) (.seq (.seq (.w4 130957102802866858 81420646515151342 206256233273821446 205974749737457386) (.w4 140672082494689658 322647871212425662 130995821908536294 234122002459994805)) (.seq (.w4 266633470450799566 235810465852101574 128850047744416286 4578755424849503) (.seq (.w4 355151883296647234 12737586692556178 60165278419584382 130962694974277290) (.w4 208508956487522026 168115781154836930 322645654915846614 129410059851466306)))))) (.seq (.seq (.seq (.seq (.w4 235247868027022310 105170085848747598 298018806605224186 362614899873877362) (.w4 49470758643500426 60026374882131974 208649882951557514 81278384262154946)) (.seq (.w4 234119275118136854 266633470450799566 159952959628579782 52429617274884542) (.w4 382074275681472078 115906072915415709 39619739782289614 211117218531426))) (.seq (.seq (.w4 47926004673617054 382038966941844814 113086568400753286 214138636356884446) (.w4 206397821113802138 209492933443917534 162623767826469286 140668839896490962)) (.seq (.w4 142649511279265550 144330226570040002 142649511279266010 235247004763099142) (.w4 166848452403433479 159245780226740918 256499258833568514 214838209147376342)))) (.seq (.seq (.seq (.w4 81421282214877138 206396970762176774 157421166575951258 140672250246671334) (.w4 66780782377767362 39906957089898498 167976559667646030 43034891747662366)) (.seq (.w4 383721588822184581 52289154745962758 43004521895629326 60594543438010850) (.w4 634162703042410 395402748799942658 39900798380219562 208649882948407806))) (.seq (.seq (.w4 81278384357971922 206397821113801214 157421166575951258 168115781126001090) (.w4 28503634361389762 319023880901694118 43136815494924177 315467935764389034)) (.seq (.w4 208649685554113206 139684437612105958 81702138598328602 206256233273821454) (.seq (.w4 205974749737457386 169806980432990586 167975043637645758 166537261558469346) (.w4 161918830691290490 43031644821324846 0 0))))))))
def a15 : List (Nat × Nat) := [(280,943348999140716118762351517725),(2243,9168708942051069909854389680709777),(202,62568330956289072217595939),(1807,490041006055475753926412632084548130766883),(476,10628413473532442354332213528879139),(1013,512559769223282611244170174499),(919,77076658821768969802285091),(1025,62568331411157032964153379),(2266,62568331194984250850369571),(2241,328066599401106556440929504891005064044579),(305,7801746812863558407931708021329260505460669347837497877434815395557712188121437954054)]
noncomputable def s16 := ReplayFast.carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s15,ReplayFast.get4 s15 0) p15).1 a15 = true := by
  simp only [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : ReplayFast.Good4 f s15) : ReplayFast.Good4 f s16 := ReplayFast.splice4 h ok15

def p16 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 258183697629512901 234123179362555682 266633470450799566 159952959628579782) (.w4 167975043637645758 43035437233541858 310685970771814213 80857559192250838)) (.seq (.w4 206256233273821430 205974749737457386 156148412197081466 5841449745711878) (.w4 56506103722870110 43000385810006754 310682861117971626 206255494615205070))) (.seq (.seq (.w4 208508956479657762 128850047682810306 28503634369122986 318986707959747238) (.w4 60596466435987998 166563605877030930 384710779992874154 169660637925551078)) (.seq (.w4 234123179362160926 266633470450799566 235810465852101574 168114862031837746) (.w4 28503634361389762 318986707959747238 63825972604934686 37475710446536142)))) (.seq (.seq (.seq (.w4 315464400876144770 211750389713408726 37930207005317546 70388117603090) (.w4 25403904827261018 159107435235447422 170085959965287038 28503746037359466)) (.seq (.w4 208368145941991326 208649882946574126 169804661125224402 168115781126001086) (.w4 286893538747193886 76639836678333754 211744316735689066 27233530813023274))) (.seq (.seq (.w4 37930791336609062 492759462249234 258183697653366786 206255915254875218) (.w4 214842074738399010 159954518709704490 41874266984222286 76673925975970498)) (.seq (.w4 233277289706751645 135610642857957858 59607499750051438 19071349159429818) (.seq (.w4 170086346366328122 259595062687891782 37929584213165102 208649698076197650) (.w4 206256233273825062 205974749737457386 128850047673635194 235247842163364262)))))) (.seq (.seq (.seq (.seq (.w4 167657672435369046 130255167800410726 162627221059342982 157274716631670630) (.w4 61855511301659962 70400977077530 208509136870117134 234119292298529258)) (.seq (.w4 266633470450799566 159390009675158470 161503447082140838 33112633567675478) (.w4 212122057508798 168393489339057438 19078259874534046 162626134328943230))) (.seq (.seq (.w4 264802770671440610 162343100220901566 208790422874427150 81278384298727366) (.w4 159818917997515482 80715417148657230 206397821113801214 157421166575951258)) (.seq (.w4 235247842163364274 168956546774403202 170085955676966671 37930602336945822) (.w4 45952209434771474 128852349821458222 82272655388414470 169941623297346350)))) (.seq (.seq (.seq (.w4 126878000492253478 178391911243647226 178111428521432806 128850047671277278) (.w4 379960881276981918 169942705508255673 259598928166588686 38634577357637634)) (.seq (.w4 774062628864010 48345163404871346 379926023155943070 208649698324972814) (.w4 159818917997516742 159387668801457686 233142466372109478 264802538612396438))) (.seq (.seq (.w4 340940703769235982 159954716198377426 235247893821330090 178391911318882434) (.w4 178111428521432806 268429905975121630 17667607973005706 130260875708400150)) (.seq (.w4 29485390872646302 81278384246951694 266633470424848894 168115733953188806) (.seq (.w4 206261193900366366 159954716198377426 90708337406021391 158827398986535558) (.w4 45537088230719814 222999729310991406 169947691932653774 162345355241391454))))))) (.seq (.seq (.seq (.seq (.seq (.w4 208792145077406822 81278384298727210 80715417148656206 159390056886112706) (.w4 161498606653998246 168955945461548118 234126911652562502 266633470450799566)) (.seq (.w4 159812222140224454 27061140574378526 71212767452282 29486103741400746) (.w4 19353129211204110 135612637049197266 214986918238296546 208509136870381530))) (.seq (.seq (.w4 206397821113801214 157421166575951258 41873334977106370 161503447082144450) (.w4 47782694466916111 211739918665581614 208790358286077710 158967874527500074)) (.seq (.w4 235247842281718950 37653800077790991 213749911799535406 288585142676296205) (.w4 36945289666433386 162345393810379474 301821025185901542 213714731564602082)))) (.seq (.seq (.seq (.w4 353005559547570 141096150544613382 328419074527135058 214982975390292394) (.w4 96904308604606254 234119292298531002 266633470450799566 159952959628579782)) (.seq (.w4 128851563796959962 168116085987676582 135605653274560642 246229132134554142) (.w4 69878355614042102 214138636410488542 266875651870496578 161923052613078754))) (.seq (.seq (.w4 395404161820204890 153619922926506718 38778368641933950 81421234924225626) (.w4 159818917960550662 234119275118136854 178111428521432014 168956632669951710)) (.seq (.w4 166567746014876330 340947382635007758 128851718459040886 266874646779992030) (.seq (.w4 150664053544652514 178391911244171530 178111428521432806 78293997293737694) (.w4 37514664613315890 152360398122848762 208789254575164810 159818917960554282)))))) (.seq (.seq (.seq (.seq (.w4 80857559192243790 206256233273821430 205974749737457386 266174425375904122) (.w4 18515493665608194 29489269129150622 330945030673732306 78328536568634490)) (.seq (.w4 60024725640775542 38632442701479958 208785208946000962 234123175067457498) (.w4 178111428521432014 158967870179317470 235247842281718950 328421333761724910))) (.seq (.seq (.w4 214980445705148134 251122729555005890 160093984766364774 302094846280536590) (.w4 81419362226996574 206256233273821446 205974749737457386 233138768517861754)) (.seq (.w4 293474676394365650 162627285369424218 5700540588298850 15693619642572850) (.seq (.w4 37658013552149006 13300223114020142 169942237379231766 395412073292174034) (.w4 208788713639315482 81278384246953770 266633470424848894 159812222140224454))))) (.seq (.seq (.seq (.w4 168956632671785382 166567746014876330 233279514666274574 214560595578136026) (.w4 38778059472440910 46515593236222187 19775217219470998 19812733747663570)) (.seq (.w4 27665651736838917 288865097156198762 208649625250765910 41874266984224550) (.w4 224979630856700742 129972670517946154 162623067608650198 178391911310368102))) (.seq (.seq (.w4 205974749737457386 41874279879217530 161498606654001858 233279566113084030) (.w4 206260811808446946 159954716198377426 121958513762600014 395412073307743351)) (.seq (.w4 328416119618472162 135605653160268294 178391911318882434 178111428521432806) (.seq (.w4 235247893810583262 76671903009804734 141371582534980261 235104055497654274) (.w4 309737461603176874 0 0 0))))))))
def a16 : List (Nat × Nat) := [(2207,77380587597822487183196195),(1013,822026341818979339608739127308),(1200,7637735712437630885923),(423,106390194929467234797748253),(1518,11584965139944576606243),(2041,42041906573286765289336695588433920035),(1891,14093889002893577216062),(140,2497965237304795025860355321528311453954891793),(372,236857796850483543894296846985026097872913),(2333,633901773601361815003737595939),(544,8892262984313213509667),(2200,284480531609247482145897018353362619059831012412853749024399667770720506867067566628697638405082852917283)]
noncomputable def s17 := ReplayFast.carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s16,ReplayFast.get4 s16 0) p16).1 a16 = true := by
  simp only [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : ReplayFast.Good4 f s16) : ReplayFast.Good4 f s17 := ReplayFast.splice4 h ok16

def p17 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 169529134772462205 79870983878677218 208649685337049290 126877326171771066) (.w4 81983849797191930 81559867853310230 206397821113801214 157421166575951258)) (.seq (.w4 159812600125266478 29626519199616590 168116086020051670 286904104539888158) (.w4 255091462924599454 37930168547214382 211739729483596562 25693832247050254))) (.seq (.seq (.w4 38915863321182930 208790422866301606 159954518704199402 41874266984222286) (.w4 168957693538272074 168016206703301290 15410924643886861 38953865360774886)) (.seq (.w4 11471838657970333 156153120457823974 224979630867318542 160093027003604250) (.w4 80862201879270098 206256233273821430 205974749737457386 159814597223453050)))) (.seq (.seq (.seq (.w4 100283196786314830 160372088273178226 52429677507314374 50174763641541246) (.w4 46513746344476782 63544163819914526 65805614426434534 27098488451302442)) (.seq (.w4 37931010379940614 49469405409903378 208649882948802526 206256233273825062) (.w4 205974749737457386 128850352616313210 169659946341962150 235247842281719938))) (.seq (.seq (.w4 37546851209520998 351773534750966125 206397820962013342 133640764656423254) (.w4 395406107561499686 27092531357881042 492768066470046 156148713664218178)) (.seq (.w4 234123175067457326 266633470450799566 159952959628579782 45952175221445030) (.seq (.w4 168112207620805042 63548132327499622 75648738758693602 166572839809646594) (.w4 169803711892099750 352442326805582350 169525479588043002 351778138902430586)))))) (.seq (.seq (.seq (.seq (.w4 212268033180718 84231857341399830 96904128216109582 80857559048849674) (.w4 206256233273821430 205974749737457386 45392639768596858 41870307024766234)) (.seq (.w4 168962787541979818 76636740150953742 328412073686009958 128850047681106558) (.w4 303887893322994394 246086407001017726 19781161500354346 233279501576635862))) (.seq (.seq (.w4 170083194081977818 214560861715375222 159818917960552898 80715417148657230) (.w4 206397821113801214 157421166575951258 68470675879432614 10489996057970790)) (.seq (.w4 71771093271826 169659946451403818 354874707265390722 321480079367410370) (.w4 269727367378837814 166849255437830538 15418810417087014 45674114607026786)))) (.seq (.seq (.seq (.w4 37506542836974858 81419650062289386 206256233273821446 205974749737457386) (.w4 41874266994315642 168957693538272074 167981022331212458 39204871805633579)) (.seq (.w4 235247893698908586 37546881247023550 235110819992243117 81278384262158122) (.w4 234119275118136854 266633470450799566 225008863620830150 222303674260203421))) (.seq (.seq (.w4 81419538354215162 206256233273821446 205974749737457386 48209643440673146) (.w4 28228348283524994 206257349808554754 159954518709704490 235247842244368194)) (.seq (.w4 226099089580524291 166568008224415718 139686812689564762 81702138598328602) (.seq (.w4 169806980432988430 126878777943730646 178391911243647226 178111428521432806) (.w4 395407099724371678 169659946633462530 168116085987674242 75929035902392862))))))) (.seq (.seq (.seq (.seq (.seq (.w4 277787079618666198 168533148780266437 300686792859386938 208793661412413802) (.w4 80715417224681258 81419538343332546 206396970762176774 157421166575951258)) (.seq (.w4 206261193960531802 165582454876215250 156015982008664618 41871741553410890) (.w4 168118130683613634 288725528050340546 128850047672717678 33258666812445350))) (.seq (.seq (.w4 33999590360156270 96058479182680414 226380328382702014 166851467436690026) (.w4 19778670269112914 233136449104708102 340938165633620454 84236349874055002)) (.seq (.w4 214981304767680850 208509136870512418 81278384255732418 159818917960552898) (.w4 80715417148657230 206397821113801214 157421166575951258 27104033375457702)))) (.seq (.seq (.seq (.w4 76636740020152166 235247842281718950 63825281165662770 27656997420214126) (.w4 70375232700582 277753222235227422 208784646174212182 208508956487522026)) (.seq (.w4 29626519200010662 167691228145294219 169949040643353414 169522971450608402) (.w4 81419650082211278 80996900682008838 206397821113801214 157421166575951258))) (.seq (.seq (.w4 128850047744283074 166848452201091506 775530560461342 288871926197588690) (.w4 49896200605735162 63544709167124258 355155838616410594 213711025283734426)) (.seq (.w4 38071021805963322 214842147758605698 81278384292960042 206397821113801214) (.seq (.w4 157421166575951258 167975043712750014 248054786429223978 27099167215129214) (.w4 169669872011379530 128850301085091970 5524357880156610 46092358758371670)))))) (.seq (.seq (.seq (.seq (.w4 13440436585956118 206257148038945674 159954518704199402 354870403817606734) (.w4 41871741553410890 235953578422112962 27795823626721059 208649625248399530)) (.seq (.w4 266773025751537446 155030866907171602 158686279358943734 136307983426192778) (.w4 233136595174622798 335455390885417322 70019161956090926 38071803486733814))) (.seq (.seq (.w4 85926599635174786 214842147758609030 155588018732996394 234119292298530194) (.w4 266633470450799566 159812222140224454 37511404845209410 248054786255039462)) (.seq (.w4 29626068299747966 76636740323050662 159952087714960066 11477893299280414) (.seq (.w4 208789147217756662 41874266984224554 168957693538272074 235957229206835882) (.w4 152919143193940607 18506982024086810 208785213116580918 159847466598078250))))) (.seq (.seq (.seq (.w4 377955711411360413 169523357874196730 18226069546930702 234119292298529258) (.w4 266633470450799566 159952959628579782 167654099013671454 152919422366850818)) (.seq (.w4 81419362291485474 206256233273821446 205974749737457386 162627031994012026) (.w4 52293177969187358 635167832478418 52435273632780630 233279501579526162))) (.seq (.seq (.w4 159807798449609198 159954703385565150 27104033253953102 76636740020152166) (.w4 235951529723495590 121954224206844270 208366934717043378 351744716742529702)) (.seq (.w4 70757474047930 208791853167346970 159390056922289898 282251405936467031) (.seq (.w4 29626519248771850 90708817209296654 168538195470519762 322223326469886686) (.w4 239967386 0 0 0))))))))
def a17 : List (Nat × Nat) := [(2521,7637735743774249148451),(1193,7637735767413749145635),(266,9445665306524500058147),(1598,4300375975963410359297349455544355),(2051,33899370839957761335293079813617901596),(192,4198889629779879299701946200752163),(1676,7637735712437429559331),(1973,1427401515457358815907780913373544192365699084),(1762,15895257725187365051158189862143281149240475361297),(1480,7637798818908043960355),(1481,86403349216889114627544172843174707216),(1183,7637735758617656123427),(1524,7637735712437295144991),(1813,21268966442705592260651835784373190684),(1504,343025397335877724358279028760141709565994),(1830,99065348941252428617689304262032481728297203699815230220352733370885368733729)]
noncomputable def s18 := ReplayFast.carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s17,ReplayFast.get4 s17 0) p17).1 a17 = true := by
  simp only [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : ReplayFast.Good4 f s17) : ReplayFast.Good4 f s18 := ReplayFast.splice4 h ok17

def p18 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 81983102637638929 206256233273821462 205974749737457386 37619956922782074) (.w4 70757474051854 255233897150612762 168395821663457926 156996389962715874)) (.seq (.w4 395409174241022590 354874702966358786 41871741553410890 208649698227327682) (.w4 234119309478923390 266633470450799566 159952959628579782 158966925358994138))) (.seq (.seq (.w4 39065388323738331 208790624601186362 158969360586446570 208680767899500906) (.w4 287325046569508089 81278384304098698 206397821113801214 157421166575951258)) (.seq (.w4 39197827943141755 276063001355719090 162070211010561926 60025971229397462) (.w4 309554277032435099 494456162818054 243125817366096802 323065204544575850)))) (.seq (.seq (.seq (.w4 209494148829873614 68471096877325722 162059662426179294 56649272311615982) (.w4 344034274411054815 8239544953153602 2614141555410330 162066255361549890)) (.seq (.w4 34274866807805770 126597217215517090 229052992003442962 119700302933594450) (.w4 174871640163423970 230603359195045398 228911850535191962 335454355669981226))) (.seq (.seq (.w4 209489480215501342 161507630272415502 26108703741679734 215118593278411498) (.w4 213148680806663782 159249302262192006 209635212826978646 2613497465767694)) (.seq (.w4 231027126523864626 214450687254534094 43981266146756329 213153426600825314) (.seq (.w4 159254705442199522 62418938003784938 161357881955751851 68898897135608050) (.w4 230600700395456230 54260806688905578 279019490275563554 44262994554982870)))))) (.seq (.seq (.seq (.seq (.w4 62418938003785034 63549373541320554 372323458591692750 49857607296029166) (.w4 337987695002845258 50175214766856162 44263776186468458 209630428131694542)) (.seq (.w4 79732733003503426 220329466841990730 265790685127739078 213118136025547170) (.w4 60173791271001766 56651741963288582 161362632189581227 60595947951430398))) (.seq (.seq (.w4 338121830806652838 215260279875504250 162065722769872834 66781667023196630) (.w4 68576380294463490 213860472848451694 66816851395282794 210342675592453497)) (.seq (.w4 213886246795943298 132232798244769093 324198625025003650 176982281480772326) (.seq (.w4 243132436025779518 164599018834560686 230744440224289610 62845853622802854) (.w4 235672103351031786 56649272311619354 76770449753586 220329466841990878))))) (.seq (.seq (.seq (.w4 15137391298250603 76350102465742146 217234951472875638 257063699300784159) (.w4 107315060138642386 104640876072995082 235672318339130298 164597794927484698)) (.seq (.w4 335420465159543326 60871255338588050 75054943416813694 162061530923341806) (.w4 247494976014687459 60173791356983190 15278128774578182 160236307019923570))) (.seq (.seq (.w4 173745405205748874 51863372987306850 53557016170268522 235247545829228546) (.w4 372322754242613678 210308355589870062 47084646352099218 13548297318762602)) (.seq (.w4 14574441337791002 13553940901068906 211224357839386 230890086914916658) (.seq (.w4 72003125454386 122380086251461874 222583134729473298 388513465650221478) (.w4 195556352904207798 197671813384705474 199923686215063050 201753333695059518))))))) (.seq (.seq (.seq (.seq (.seq (.w4 203723718663542394 233700842337277610 231167369977338498 212027432341673450) (.w4 160236418886080378 236798046350809666 235248100012790198 56651784925157494)) (.seq (.w4 265649639512512379 194575537115305818 224553085974943114 192464401758620946) (.w4 191197725707540814 188664377900733734 186553246853698786 184723603668669610))) (.seq (.seq (.w4 183456923322356858 182049509783049302 181767978970059814 370922380249339414) (.w4 145455628209039678 60872599529261570 179371374215104638 776540899838234)) (.seq (.w4 80715447261921294 161077248886638854 234122264354030002 265512222110196826) (.w4 178525832688899810 160236423190354250 235671656819664170 194856440845373878)))) (.seq (.seq (.seq (.w4 158968192314053750 190915348755059046 47641149638905162 18937148610775094) (.w4 172755526839764554 227823634876144158 14856044916572469 206538674647672126)) (.seq (.w4 260716199375608138 176560068979656266 8519409227469198 220331717218993290) (.w4 220335861865677339 398192863832906270 353183448008952066 327428371796003738))) (.seq (.seq (.w4 236516141879331458 111397375122414118 255934990275742339 222723966906077062) (.w4 257380869663037622 81138583089122577 148973524322945510 370643902247181458)) (.seq (.w4 81137913049844254 234119275118266618 94653814364120886 18932591805008682) (.seq (.w4 222301659850150426 170510689349474894 159396529448884766 290377201742187850) (.w4 358257711285476290 16679649692156022 176698341388517378 122374851856638442)))))) (.seq (.seq (.seq (.seq (.w4 92678451578872270 286052538180243818 147144477986728230 119137034905784358) (.w4 81419104548620546 81278362765166846 222445592805053074 160236423190354106)) (.seq (.w4 236657278797683278 170368117839174218 156996321278104302 235247983896367614) (.w4 18929778499590262 161078838017206578 176382864077557898 320255784926522078))) (.seq (.seq (.w4 132656423787109322 145456259747749826 119418226404560634 222583121941957938) (.w4 236798046350807498 235247984007910298 56651784864077942 136872123164076338)) (.seq (.w4 350897920908529682 372888835317761646 371061567291860762 150522919924109746) (.seq (.w4 92680740996713782 94791244778244870 74239542721449534 230886900157841418) (.w4 70813520827338 160235018679035306 18929778499588462 172756514792614194))))) (.seq (.seq (.seq (.w4 220331717216767262 112101040979480371 325326045350235251 266038966473398390) (.w4 97747586661290322 371480648878460702 83391027382266186 81700613892673274)) (.seq (.w4 118856449012074746 81137943114753054 352361391918194 178251075111036518) (.w4 339247717841575298 118153878238858814 222440516074408862 236936451673495738))) (.seq (.seq (.w4 176560047707593258 119702136710173418 172756514795098478 19212396090038814) (.w4 156716057679692314 321382895959706911 222583134733929222 212031262302376358)) (.seq (.w4 635167940881186 305476111108343930 304489290640985270 92675638315386354) (.seq (.w4 122657826028202242 161923022445545658 91279572261211410 92820812556078210) (.w4 80857554789140994 139825883782514954 225823416991420274 110071070))))))))
def a18 : List (Nat × Nat) := [(1206,932340785209630755),(1482,10425470534646879628492998474752030),(1118,42041906573286764699040876983391060003),(1463,792319408243763261820107096096),(1894,702363576804403601287277513931692972441604),(1523,4137928509578099114868180758315037),(1488,5776105363886573560443337629310597252570677277),(1519,705090986234571066460276537260845750788102),(1554,729621557157771927096711296152581007966240),(1848,10506605125124539111005085306945540),(2645,1232255883076237778547799634305327305475674364880343007261),(538,10506605125125055691905539573874692),(1852,10465951159423294828870140304719888),(836,601691340406135212077083554469275290058906),(2636,905276306894716992),(672,36391693626843784836023822312402984976),(1828,70730241026680384501579921),(2509,2442205218333546622883350500517914217781797003),(134,298120754191104287492733007407906109497360),(796,90060267859105038121449925222876856474),(839,192083219017514605192371196516631807935302758072455575660321622312123725400022870036894308410939761358701930756880363930805593304358153808486424)]
noncomputable def s19 := ReplayFast.carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s18,ReplayFast.get4 s18 0) p18).1 a18 = true := by
  simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : ReplayFast.Good4 f s18) : ReplayFast.Good4 f s19 := ReplayFast.splice4 h ok18

def p19 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 222723863664069917 236936451673757870 236657278811576446 170508855327529546) (.w4 162064008988660134 220331717218993290 371054965739816522 148980133075587506)) (.seq (.w4 286090922074770546 266075506768545433 159246866867226282 352200965691080706) (.w4 148982011237574058 176560047636419042 160658566948000490 56651630210519462))) (.seq (.seq (.w4 94791562803348002 16688102134032743 185849512164894455 185988437178387630) (.w4 172333782765472814 43700328126812982 187256930152681902 189649536022942942)) (.seq (.w4 191901408853169438 193168084937938266 195419944849446270 197812559463126470) (.w4 199360293880010246 200491279029310590 201471287487829070 270996169377125438)))) (.seq (.seq (.seq (.w4 388371629794727522 47641274360077162 71878444647082 78603654969497126) (.w4 224412765087404966 198937986891321478 112671696340061458 80857554803952130)) (.seq (.w4 139404727921346826 250867663569623314 160236414600549010 159533135192856702) (.w4 170368354095273362 204005197935351422 176561417803994798 158967895949777078))) (.seq (.seq (.w4 190912131829272942 18929778592384138 166000127509080370 181345010583014686) (.w4 179656899464336406 236941652838650854 101685616535479594 94795428003909126)) (.seq (.w4 235247915250289562 352175601850486 367403483324949842 53560980584471262) (.seq (.w4 176560047499052362 56648086901952878 235249435711832610 265791410826219854) (.w4 70813317007462 161923881347384650 101687630967285322 156997519574503882)))))) (.seq (.seq (.seq (.seq (.w4 235247983896367614 18929778499590262 104501190877325618 250020158869769035) (.w4 231028694118508134 270012982621448014 10626124943657062 311386608892182530)) (.seq (.w4 101686475397599102 159530833078330550 158968196608889754 56648086901952878) (.w4 159396529261314594 172758872735809778 176382361674127902 250029921525762266))) (.seq (.seq (.w4 1478467688666022 76497248048578622 73967929232393538 49469736112030378) (.w4 15270019634495510 224554047880757674 144892678197809514 81841334193556794)) (.seq (.w4 161077248886638854 358820343662320126 18932797963438922 222722021015225930) (.w4 159533135122733238 158123771678757786 235247984006736178 56685676452845686)))) (.seq (.seq (.seq (.w4 223565136084019565 81285565424933082 222727192335814578 235671656819529902) (.w4 304039548537343306 125753921711572442 310541737117027422 79416416862430)) (.seq (.w4 339252296427444434 161078370017159542 145456783517754002 144753147585301338) (.w4 81137629571649030 352204294240931134 152641194324462214 160236423190351266))) (.seq (.seq (.w4 170508666364827774 119702098242245006 220331717222797434 64256522774023587) (.w4 52717156846215546 85502785298956834 64811703022986178 161357942030796458)) (.seq (.w4 339259658001383426 161078369836803006 81701378442863250 222579965044918522) (.seq (.w4 159533130883994058 158123771678757786 176982788381681970 143589835411495030) (.w4 128292045738021354 81702370740342706 79035062725184634 81137883032522770))))))) (.seq (.seq (.seq (.seq (.seq (.w4 222579526935453634 158968196669577342 235248108550557002 122830371800815734) (.w4 223846611023760657 81848515378350362 234121126271191302 176841183275853006)) (.seq (.w4 222583121942218314 235247915358296190 316696263081138294 222727192335814578) (.w4 235671656819529902 29766539563541291 319272731332907666 371059363817523830))) (.seq (.seq (.w4 339247717835280818 235248099981070818 374964383616669814 223705164850203418) (.w4 119137034924264722 81419104590301890 222721329616981894 3417139419224238)) (.seq (.w4 176416050125414042 157277160532419122 159396529390950954 235249435709084290) (.w4 122520634843304278 30892787239424802 371059213493675850 220329513895137714)))) (.seq (.seq (.seq (.w4 141092580409317918 375003690098691170 82828777255406258 107033610910763330) (.w4 118856448976161042 155871593956317370 144752361587942582 286051421213891594)) (.seq (.w4 7811044539828854 311386608892182530 166706744048160634 170510259744736842) (.w4 220331717222535914 107322489365041610 112241550856358154 126316424951567254))) (.seq (.seq (.w4 252557677308743818 83817903912192486 158123771727383450 56651926539537738) (.w4 117698518406863390 81419138942962814 234120005262969110 94230541278848206)) (.seq (.w4 222720728244753026 220331717216901674 111538765325441211 110981286118920590) (.seq (.w4 81419912271833146 80715417125718278 360226820819421447 176841556988072374) (.w4 360254617826302494 7820132905854577 150522013674604202 111401429451213286)))))) (.seq (.seq (.seq (.seq (.w4 82796256857493902 80856219024558498 4579352244456418 121111800804348026) (.w4 319268251640992078 94087557485630098 319164163208186786 96760285377006257)) (.seq (.w4 252556143790984166 370501177037490974 104782756046115214 149010362226510450) (.w4 158400986223153933 163049145574958922 141097039472169878 107033576557316418))) (.seq (.seq (.w4 118856448976161042 371059213652005002 155870464319099314 94086925925819574) (.w4 161078945558888450 220331717222535914 359381588211961995 3734742663762358)) (.seq (.w4 220329513788965086 81700655795378718 95917702973168454 160373995227251210) (.seq (.w4 101828844934342654 30892787239424802 155871559536813898 176839087518327990) (.w4 170373082672859034 220329513788969882 96619212037921310 301532536409362806))))) (.seq (.seq (.seq (.w4 82834579741417866 323073897633880438 106895042455603418 158123436611803802) (.w4 128286977458377174 72458301672050 170367645393429930 52710735773766554)) (.seq (.w4 104782756031304598 371061567291855386 34974310663033266 172760547648143942) (.w4 220549017437146 342206039979399658 210200262944564234 166004972314892114))) (.seq (.seq (.w4 19633440264234054 353889652342591862 158403429827813826 141094715866810026) (.w4 170508490255309354 156997532656406926 104789151251369330 22166392874274366)) (.seq (.w4 161078945558888450 148975933725676266 60066902398669338 18367451520376217) (.seq (.w4 167271777132024738 358531768889058114 144751468230548294 81700643954690942) (.w4 107174876665415938 99716066 0 0))))))))
def a19 : List (Nat × Nat) := [(2032,90059639059841483505393092961718517914),(2493,699662751974778554872761027061356624601117),(2651,347130055537069344130201917626119028293756),(2250,344407298161530394941997058670266665746556),(1582,542278492850717680071707574348),(1002,1059749520079756309458702385292),(577,64306191509320762667658044070929121420),(2553,3163166587732958024088349132176937379027140176258411929612),(1729,584368454186357553524863279244),(1058,319901816599308999440408132279179925897292),(426,4772679374302152661283852287756020186232766540),(760,48011116530228474880459627320585000386603886882949152655107679596370140536321528882172903262901604268337241983348842859589354932117686009864)]
noncomputable def s20 := ReplayFast.carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s19,ReplayFast.get4 s19 0) p19).1 a19 = true := by
  simp only [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : ReplayFast.Good4 f s19) : ReplayFast.Good4 f s20 := ReplayFast.splice4 h ok19

def p20 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 148972463327351625 172338382743604594 30892787108483854 158123436842226070) (.w4 104789151251370350 7811044507979326 161078945558888450 220329513904313066)) (.seq (.w4 3448293206366750 3739634612248598 367502388941226206 172341724147025742) (.w4 161923335975146402 95923290969676614 81138114904270474 135321511101402978))) (.seq (.seq (.w4 18236111319536550 373028791006728566 353886022941873042 159533165257759298) (.w4 156997493814923846 75647832450207294 161078945558888450 220329513904313066)) (.seq (.w4 98277131506096670 157136427384642346 128285091898624767 100285271319875918) (.w4 320361175963474510 226801707678108498 158121508149463546 107317126004543822)))) (.seq (.seq (.seq (.w4 131803142560877250 83285422456507226 95217365765656405 236938208195193514) (.w4 156718415491439138 371198237539342383 81419912073382862 131521650421993122)) (.seq (.w4 228639961967266643 294751398191632818 81702130061484514 220467996453701890) (.w4 138560650876979687 133494028430544570 236519169908085194 305439609173776506))) (.seq (.seq (.w4 35263715331739682 236798046298640802 295486803055518187 212160703824598) (.w4 34587640113070082 300268733909373897 171638208258575654 149678873814045474)) (.seq (.w4 147004603996642766 79169035694969750 34552447259314370 176982672504594922) (.seq (.w4 135746085760993810 112524086833129802 144891995274809430 80856188989542246) (.w4 131804671614716170 156014178277068498 321517500448183066 166004972163238374)))))) (.seq (.seq (.seq (.seq (.w4 17662995186913818 157274733812843030 170368117843894042 236516532734595822) (.w4 175155030761085478 176841518318950754 142504035265778306 79310958594559906)) (.seq (.w4 94509297371252978 234126632605388350 93382109156418194 139262216603897878) (.w4 81137646793460230 383162306867957862 173037805098176546 235388652780461850))) (.seq (.seq (.w4 162347919320750634 156712307992236450 176276163198095463 144893477228847702) (.w4 139269247480039690 81139180278452974 139299952324841562 176979812043527057)) (.seq (.w4 131664153346379638 147286280617658634 236657304515321626 138704088839590406) (.seq (.w4 90426321230341774 91974759780788518 220472493420386894 321763890733193798) (.w4 81420655084640906 91974785552812290 145879807675536274 236514372406284390))))) (.seq (.seq (.seq (.w4 147286254907625546 236655041062181450 165969161754186654 145316728935875574) (.w4 158823370317566022 147286736029162054 212168758249033819 32868519481251674)) (.seq (.w4 634334501208382 8516024690606086 331652047027994867 116601943417595091) (.w4 93387134195667482 327148159384357366 387662809850909078 40326154623062598))) (.seq (.seq (.w4 339644728653976366 90850844225504138 371910124049214122 126736859276970530) (.w4 225817545771518202 212168328566215138 178250448045807486 32863210893547506)) (.seq (.w4 170368117843894042 220472459062088430 236657278811576446 156716280817586614) (.seq (.w4 245099572755665710 90145194096397554 160239451057752314 178250448045679934) (.w4 164601041956575126 72003127808922 46091533922665754 22624966445302402))))))) (.seq (.seq (.seq (.seq (.seq (.w4 212309079076964285 47078826622128486 12738604595478946 45952196549869574) (.w4 40326227643147346 383123017598833454 236650475499359470 324576222438693450)) (.seq (.w4 388371629891591694 634953248604478 330664131240984578 150100858670720183) (.w4 46553870076544126 40466608616444697 147850115619819946 162063652761313878))) (.seq (.seq (.w4 235531370243890970 383585369819781702 236830945753633350 387666245953983381) (.w4 236796220822193430 81419138972323862 242289406769172138 164601042121200498)) (.seq (.w4 132122254406914798 85502046550165993 172340246715769786 31033520436089370) (.seq (.w4 153620348150688462 40748753641083154 162342073692259022 170508490367635114) (.w4 30615378486202802 263815671224666442 141374829365627882 242289479960562594))))) (.seq (.seq (.seq (.w4 170508490367638058 102921481516552598 225820578115553722 104083698532423962) (.w4 171634342929435470 30752088273525406 176417596437368706 107315674283313434)) (.seq (.w4 81419100253524250 357553551561397138 209353991461999558 173745826220544882) (.w4 25263571051156250 45248492075684266 170508490367635974 106858970057347506))) (.seq (.seq (.w4 102952649211054522 29630479171914574 239753091241280362 141800194471170966) (.w4 107322297308485914 103382596637232166 80715417160977942 234119309478924162)) (.seq (.w4 209352449362958690 158405293900239730 327567408401910639 310966389231260450) (.seq (.w4 176283666644146374 144893842124253902 126745019704217594 80857559324100894) (.w4 164599470023969014 170508812424254406 31037590909850006 87613413776626582)))))) (.seq (.seq (.seq (.seq (.w4 172056980509230342 39055887983520534 159390409068581290 106930652015694750) (.w4 241439153590966797 348824674848940034 376828338202682382 130825031459507734)) (.seq (.w4 30193450591522782 176981718946612014 158405427242666178 45529975855845894) (.w4 176283666490138394 85221147061594830 80864598500380694 81841351427164406))) (.seq (.seq (.w4 178108314690853374 45850440347752254 141833132508516285 100278602554084005) (.w4 348829472163039578 95071130770543234 121672384197110230 31037592259203574)) (.seq (.w4 80858521177887638 85221572381444342 357546073905238202 176278907712902086) (.seq (.w4 348858394560506574 383584961676903701 106930652023558726 70019118872201193) (.w4 46092951218225174 308717869486543350 312518251060205766 176419417494855682))))) (.seq (.seq (.seq (.w4 28641004473881378 176283666602594702 144893842325842638 357546073944166350) (.w4 81983849797191930 164599470023969046 170508812424254406 102957827664351638)) (.seq (.w4 172334001683238274 30756379013088074 80858521177887638 85221572381444342) (.w4 357546073905238202 176278907712902086 172056924814125774 102390046895147887))) (.seq (.seq (.w4 101835661106420626 30752045456102178 348823248853471598 158123818878046142) (.w4 385555728943750938 81419237756570602 80857962796361650 81841351401867510)) (.seq (.w4 209352449422596606 164604198715593110 263359301961716462 365710102627683110) (.seq (.w4 158725251722061702 100424236315649937 385699588840296794 158267786216284670) (.w4 4843749318426 0 0 0))))))))
def a20 : List (Nat × Nat) := [(377,386130195645703258737801563738384317798459174893527054),(1671,2620635681581133600938582689713724053057536014),(703,68792721378218156183897918138993582222),(668,975567783429221618627153854603),(1738,120900883901614730163396750),(591,42660199687525315272344008070707630677092042113163),(1547,2942749157800039533408297790235342955300008248515058819168),(724,9472469661519581292021748579188876),(2773,1550076036641241720130412789727656876150358045),(633,992904384994203157867636449426),(948,634328373684921017771909965715701150990482),(245,240217343597752468879784716768263189454600093447667724),(137,2620617987396169365022675637124076797340024865),(989,83912689874831672738300376253062545473),(2467,745941488738851406854743172638177374748768),(1046,344399987082990446012184614851902712586297),(60,29323383878374579858790059031455441918923871854617),(2356,42540468478789973655990587660786876554),(2324,131653221616570280134107084110185629936671048200531613708634751008),(90,207346431277897863329858549768083959994562765234948232656254861344),(2349,3579476519140901789112782025733682112179208217),(330,46405531825048878221091806313793701349595239915549),(938,29232898689136525263156902733933380917166170439709),(622,191585146768094263778876053457856601639676509203996721),(1007,49331345231827614354136700794034567245444913930378),(759,239475815107817122749020485241677624755165528320114717),(327,3579601741224443101122277540264616986669416500),(1123,42540427824839990586965055970455461933),(995,42540427824839990587428927832324579377),(1127,37460690781349676031452378375747358174036104796184797828375624995602301470334075163592735357749764160)]
noncomputable def s21 := ReplayFast.carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s20,ReplayFast.get4 s20 0) p20).1 a20 = true := by
  simp only [s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : ReplayFast.Good4 f s20) : ReplayFast.Good4 f s21 := ReplayFast.splice4 h ok20

def p21 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 85219888653996445 228638961273473462 81983849916994502 121255132451899670) (.w4 29771361602736638 255373122797513454 326445992537563646 81419860526828522)) (.seq (.w4 80715417148663730 320675308737991062 228635194671566198 170509856072208966) (.w4 385555728939684350 77757699851129714 156289515897562522 344033136175814454))) (.seq (.seq (.w4 106721638550018446 310964039737874722 163047462027202034 43849247572957966) (.w4 255372688943687374 172343600929646346 172055279776506778 326445550053692314)) (.seq (.w4 137012177721953258 80857559306144010 81702138811189494 164601041981999374) (.w4 228634438762963954 174589563883950830 121285876036080530 77759550771135286)))) (.seq (.seq (.seq (.w4 230186661490666234 58203959293089598 28926950803711418 176557187342343262) (.w4 230042440740706102 170369118571276042 385555553024148702 172017278992323442)) (.seq (.w4 158403447148445762 166706619652711518 311808632214592270 349522890239710102) (.w4 344042752625677222 137012177768356238 357546073939316758 80857559049637394))) (.seq (.seq (.w4 81702138811189494 323775141311875342 157138733868585926 164604259016320778) (.w4 170368074935898914 12322206487909102 7810932801086814 209213253921079362)) (.seq (.w4 209354038667975050 216665739134018699 257208572862994442 7810932752713202) (.seq (.w4 209213348316784866 230186661468117386 328665069953816382 377111187655822118) (.w4 230181361408353250 81419594457617298 80715417148663730 178108314690853374)))))) (.seq (.seq (.seq (.seq (.w4 354347014822631230 329828068662383233 7812247011267402 231735087500172430) (.w4 126459658026686894 178110269021030666 156300747045671178 162211756058678042)) (.seq (.w4 170509856059631370 176560378362794786 62840793994666887 215122647638672026) (.w4 62422017583293790 151649945889867462 7815790399389698 231729662869576846))) (.seq (.seq (.w4 326447663233177402 81421282235065906 81139042827052978 178110268906080510) (.w4 209352273269303050 162205158841062258 328700592719306375 156017369389533990)) (.seq (.w4 176425129801621126 230184711635536994 96907641608935854 81421028739977062) (.w4 153479666545534898 172056349434647442 351637564965725322 172338258038952518)))) (.seq (.seq (.seq (.w4 320007252343067506 40884775382624865 137440188435993218 144471432089504590) (.w4 235108865794452130 326449153639917246 323771791233721906 152212144309078722)) (.seq (.w4 80857559306144010 81841351427164406 80996900715569726 178108314690853374) (.w4 385555728938899262 170508417452413274 171634763838854042 100423560914244502))) (.seq (.seq (.w4 396535035378084190 225960946277230302 171640016642709778 158400934377367382) (.w4 329119867414449526 82125274765267290 280143230080591626 176283666500359066)) (.seq (.w4 85220408327219918 82553448360643514 139684420431711098 234119309478923110) (.seq (.w4 209352449362958690 345621415094326130 268319721753618305 176418442443825582) (.w4 153483068172871574 176280763158171054 138700134412790478 357546073931058838))))))) (.seq (.seq (.seq (.seq (.seq (.w4 228635194586761474 175154193187934790 345585732509831918 334994168122904922) (.w4 253257593822576894 16961248915035038 137711643093700910 294496258899773142)) (.seq (.w4 58202388445729410 343902423006119122 121256219092521802 30477949195457306) (.w4 209070927138726954 231309082450138938 109435163423351870 310400922294095718))) (.seq (.seq (.w4 234119300888727206 345586230716735258 170369754393542774 368102661362750374) (.w4 323771387373883738 228638961273474870 170508812424254406 361346810723992419)) (.seq (.w4 126455908360064370 344465419455664994 161366557749216366 43424415233417182) (.w4 176843828929298778 355723521849758538 230041809350101798 170369754393551934)))) (.seq (.seq (.seq (.w4 81421058811563530 80715417148663730 81559867853316726 323771615186590206) (.w4 170510444511826886 174590238190544478 355754531636056978 225823777884279577)) (.seq (.w4 7818341731598338 17533467547337938 355719089452161806 176988058186486678) (.w4 176563728421686702 109426672410371134 81983849849620854 158264328837859606))) (.seq (.seq (.w4 230186661256570462 87473118916842218 178110269021030666 157138609264727870) (.w4 372469801330970031 157983132918156698 251568305792684826 336580268270749050)) (.seq (.w4 70418186176198 176563728617111774 231309082430871994 85219888636175422) (.seq (.w4 234119309478924162 4162302361276998 368104100065650226 357546073886757210) (.w4 175154193187936610 123254615817392878 100419893863064045 323203713030230810)))))) (.seq (.seq (.seq (.seq (.w4 230186661367451986 107324101098017514 126885757192571586 228635194586499322) (.w4 175154193187934790 123261401881973486 22880353851091397 159107387912160466)) (.seq (.w4 343899077535671358 230041805104813882 138706314733888954 81559867853316726) (.w4 349526575555615230 137017825632522754 178110269021030666 176566945368839998))) (.seq (.seq (.w4 170368074899727402 43709777105816911 352065992048186186 67908146676695894) (.w4 215127427876193998 212731055214238650 110553156346911150 343896843926316638)) (.seq (.w4 230041805104813882 230186661264164626 311950039882466934 81559867853316726) (.w4 137012740395968206 172055236837712938 80715417148662542 176417398838335998)))) (.seq (.seq (.seq (.w4 81420869855684250 178113172239230898 176282253510383422 170507227746609870) (.w4 352095339562996634 76922497199572973 353467503139459502 282114632793664230)) (.seq (.w4 154746260849764510 171631040088449138 38211913935816698 67905848868930390) (.w4 333479349173035830 231590600377833442 100989694290103818 229901072017592686))) (.seq (.seq (.w4 12316473918035766 339812441817294386 131950868174017442 162210621956753682) (.w4 170372670483534194 126884481671695694 107319479624206586 163054991140653762)) (.seq (.w4 164603404071800678 228634438762963954 386828752971702042 175153192453475758) (.seq (.w4 381859648846369634 343902796768544578 315754075080430498 230042440740706102) (.w4 170369754393551934 9520958999530 0 0))))))))
def a21 : List (Nat × Nat) := [(1127,2372494682315608322617508456253270699838062470585502998592),(1731,26919443062936604329270008502720536590),(1815,21270224080862801533579454546509578254),(2338,282272393587471293265146421262),(1827,236855470356682525761984916583266201485324),(2455,62267206882551064215257152),(875,510092958781425971386841817105),(546,2746513388490306337422820570216240483186907220245893283903),(2216,4572836193603459395097910315995754998129974104270954741610291873275572616195622016064385364254724)]
noncomputable def s22 := ReplayFast.carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s21,ReplayFast.get4 s21 0) p21).1 a21 = true := by
  simp only [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : ReplayFast.Good4 f s21) : ReplayFast.Good4 f s22 := ReplayFast.splice4 h ok21

def p22 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 80715417148662433 81559867853316726 157138356024056318 347697349026713398) (.w4 357546073934467610 209352449511199302 385555729056864610 174590242456021746)) (.seq (.w4 381865511307645810 336580268452808746 72003036063262 230041809481041818) (.w4 317193503359051314 160375764751032433 385555729043627850 81702138811191142))) (.seq (.seq (.w4 164601041981999374 323771387443488462 228638961273474870 170508812424254406) (.w4 365711759291680374 170373014273594186 230042440740706102 81420496400749458)) (.seq (.w4 209352449422600114 170515272011949662 365746893112808346 384570489216247957) (.w4 326446001010321286 345584276471093758 265929838687097346 61291186967619738)))) (.seq (.seq (.seq (.w4 65382895079727282 81420870027645846 178113172239230898 311949730589251938) (.w4 385555728947809078 176560382609402610 170369754393547618 75336096283170622)) (.seq (.w4 208226059735860366 76070298478385054 65374434114600970 209211475793486002) (.w4 176424382449263678 81420869855684250 178113172239230898 176282253510383422))) (.seq (.seq (.w4 174590242701519566 311949730487145330 294881909439670426 293377179694339846) (.w4 75647725025694622 75671025420186 58202573152133234 339812381764822914)) (.seq (.w4 326447624559071742 310401081211292986 234119300888727206 162210621974849118) (.seq (.w4 347697349026713398 176282253426627098 174590242701519566 357546073893838230) (.w4 228633485415879026 166703900855046894 170369754393551522 123226831690733374)))))) (.seq (.seq (.seq (.seq (.w4 158657495346254618 172062740151603490 123220646877660706 164599470023975998) (.w4 176278907712902086 345586230726568654 333058970938281391 99857004238544542)) (.seq (.w4 81420496300478754 271703034091644850 277889548871470922 81420646494703906) (.w4 81702138811197362 323775141311875342 271703033976556310 105915612838858570))) (.seq (.seq (.w4 238205472814075914 355826825390657938 237926647858793114 110697707772385854) (.w4 280147443380457102 321201511957466538 237926647930227354 11894033840511979)) (.seq (.w4 362896679793394194 262126555007230306 264241452853565638 344039862096436202) (.w4 310398993806727566 163047427653574426 153479632289336974 162345419593683866)))) (.seq (.seq (.seq (.w4 81559867853311050 234119283708333598 144893253739548622 126455972753508790) (.w4 176841853480412146 81419650287735074 345584663056164786 209352449373836130)) (.seq (.w4 175154781648005838 252452635156878062 7255602142183645 18647783790151230) (.w4 300696718598935170 262128470563031758 231731093043484870 80715417244870194))) (.seq (.seq (.w4 343896053710129942 230041805104813882 176559862968427962 110694988980491158) (.w4 127158809738677926 142363114224945410 87472770804027134 323770451091459942)) (.seq (.w4 154324052766696510 357546073897249350 174595400711738002 385556738279150482) (.seq (.w4 170508812442212782 383266349237604934 173745679993471042 321236227321438702) (.w4 333205317620672758 344042125631097562 96901035803875726 310398993806724630))))))) (.seq (.seq (.seq (.seq (.seq (.w4 163047427653574426 131102354295690146 131946104867852594 81139042615757074) (.w4 135041964654397694 109427629968003094 176283666643226122 380769284312738510)) (.seq (.w4 345586230678196882 357546073897243206 175154193187936610 111825294540903150) (.w4 173041507392496230 381478666672345902 251714248680865858 110130905128181370))) (.seq (.seq (.w4 176703619801484334 154886328416408470 176840032261443850 99864868173975842) (.w4 345584663056158122 209213348268282722 326447671824292234 176278903437338162)) (.seq (.w4 109427256525925070 98731769831559014 142360090614893498 81139042872789258) (.w4 81559867853310206 80715417148664278 178108314690853374 126493021175355198)))) (.seq (.seq (.seq (.w4 166704137216924513 172051650419172310 236376065947667382 231729662874427830) (.w4 230186661556722094 109426354582786794 105626498018773366 81139042872789258)) (.seq (.w4 81559867853310206 178108314690853374 126457836803266366 322821383623741842) (.w4 40603471971557693 109991585022550158 215125022858742850 20196609180107390))) (.seq (.seq (.w4 774066942838470 8374127517827078 176563732576403682 230186661466937146) (.w4 126457978569036522 254704439259763090 262097234473590829 264241379662432974)) (.seq (.w4 109990348181674986 323203713030230810 156151539954815314 344039849208914902) (.seq (.w4 385555728954628494 131381458428431042 80715417363482890 81559867853316726) (.w4 323771615186590206 175154781627552710 96168740646359790 156007581159066214)))))) (.seq (.seq (.seq (.seq (.w4 68614346674219206 223427572775590686 264241847822524554 303646381888443150) (.w4 86908751384611902 176563728574779930 230186661556722058 109426354582786794)) (.seq (.w4 127167232169282294 228635194586761474 175154193187934790 322821443723530990) (.w4 120264755901566097 211787335144238 386540749763455174 176558561531204502))) (.seq (.seq (.w4 150669443675263722 102256696730390478 80857559324101794 164599470023969014) (.w4 170508812424254406 157983227452788234 333867628216652570 161220176796002170)) (.seq (.w4 61010481083391670 7811173269438470 2466026491812706 316312755831374974) (.w4 244261024415681462 264241847992785094 231729662874427830 344042752676665738)))) (.seq (.seq (.seq (.w4 385555728954628494 150662820711703538 81421187629779702 81139042827052978) (.w4 164599470023969022 175154193187934958 176841488251555338 364585764930692054)) (.seq (.w4 251573347835645678 209211527333357086 170369754393549194 85219506643211154) (.w4 178110269021030666 53560885892290366 163052933694291970 317473977557126666))) (.seq (.seq (.w4 274798426787877797 317436761666686606 775918118836194 280278946438119426) (.w4 230041809344336794 138708561001257390 310407442007920278 234119300888727206)) (.seq (.w4 178113172239228698 170508812442212158 176841488251555338 121957878135886362) (.seq (.w4 323203713030230810 108020998096884050 176845920655837606 344037813466899414) (.w4 81419594257209742 322822049409083314 0 0))))))))
def a22 : List (Nat × Nat) := [(2253,38882515339609285230055825269785378845),(1974,653419577211852410723164929213231499722848),(1692,204067274416450203836516634014245834954766209172784880518129860742),(898,7600977402648716738624),(2059,68463091580579769907171002727816994956),(2293,18819108528903091487503369214662022120213578326020)]
noncomputable def s23 := ReplayFast.carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s22,ReplayFast.get4 s22 0) p22).1 a22 = true := by
  simp only [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : ReplayFast.Good4 f s22) : ReplayFast.Good4 f s23 := ReplayFast.splice4 h ok22

def p23 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 170508812424258517 176981534243595223 81421282379764626 81139042827052978) (.w4 164599470023969022 175154193187934958 173041588910592203 81983102697800978)) (.seq (.w4 81139042827045142 164599470023969022 175154193187934958 173011392079925682) (.w4 45533424385985734 71771351089338 151224834311267698 176846195549216802))) (.seq (.seq (.w4 173745284948757886 104084699261373442 207381776640584650 156017369427279938) (.w4 344042752625680154 96901035946742506 80857559112027174 115197068175280374)) (.seq (.w4 127165733226088730 159392350315940098 305895548874722826 357546073897247702) (.w4 209352217447307618 108619179765602702 325179054513659221 164601041910038866)))) (.seq (.seq (.seq (.w4 323771791233721906 81419650012482242 209352449422600114 11932297627898738) (.w4 300829639171185165 225818121377487138 251579270585193242 336580268305219922)) (.seq (.w4 70418186176198 163047694087946462 322790764799789446 230041809350106906) (.w4 170369754393551934 87470949717445610 139692868632906486 228635194587547930))) (.seq (.seq (.w4 175154193187934790 163019047586566894 305931974503636766 84238836681611537) (.w4 352090966395954 22876406875489998 280142791865467550 326447624559072154)) (.seq (.w4 107317534143227442 139692868632906790 228635194587547930 175154193187934790) (.seq (.w4 305576992219665134 172056435077220698 230186661606392866 98730687508581354) (.w4 126885757192571834 81139042614970618 164599470023969022 126457836835115974)))))) (.seq (.seq (.seq (.seq (.w4 176987675987087790 209071923634965974 176565029764535114 379820641999852266) (.w4 336575209032187945 6123955547084770 38491718098157626 176559949056640066)) (.seq (.w4 344039810603489634 175154193180727694 173741148929069426 156334015779245502) (.w4 164597885106858645 154506344069141230 154469056146121509 72697477848961942))) (.seq (.seq (.w4 492604888778662 170368117726315594 126457978588305210 300547880920056907) (.w4 310119756651630222 39200787258614682 163045559262843306 385555729011380570)) (.seq (.w4 138699395517188802 80715417148657302 81559867853316726 317297527370357246) (.w4 280148882011525262 178110268992070642 173041765055928126 124628447173873098)))) (.seq (.seq (.seq (.w4 176561559510522250 156998013561279210 87049914133316254 154464776433279958) (.w4 71851738653860646 314477919955915178 264236268902089594 12604889662956894)) (.seq (.w4 156993387962896746 344038178474368794 96907641463576974 357546073897240950) (.w4 175154193187936610 87050931996529390 123783923261707174 87091171543028534))) (.seq (.seq (.w4 340656806705698785 154464085886047138 71856149498899094 259037735009845250) (.w4 87051223947478102 230186661411492422 126464399514343230 336999706336629166)) (.seq (.w4 209213296680309670 322785207128495926 175154820245951386 340659782980503979) (.seq (.w4 316595545077394070 70383843477202 39063528885519426 230186661411492422) (.w4 126464399514343230 209071923634972010 175154820245951386 38632554373227987))))))) (.seq (.seq (.seq (.seq (.seq (.w4 337006303279906818 176561559510522250 207383013576219014 209352213200840242) (.w4 107884129271780210 166704734073594350 79176448804201938 357546073895537642)) (.seq (.w4 234119275118136854 170508902576888162 230045709164285450 176560481473599290) (.w4 207383013576219014 209352213200840242 109995672914727794 290838875307053698))) (.seq (.seq (.w4 71526551987670 176419155674859514 156013830374368722 173745710350797226) (.w4 124626823478055846 209070927288930734 344039810622756666 96901035803875726)) (.seq (.w4 80857559306144010 164599470023969014 170508812424254406 154464776438386186) (.w4 68470980921467686 77444607352574834 70338509828851662 176419838307411325)))) (.seq (.seq (.seq (.w4 176707622707335442 247346850965030862 61012070189963234 176558982335366642) (.w4 228638012224116538 344037813407650758 176280093087570318 126453936972966606)) (.seq (.w4 71284536695360983 161778844566094430 20620406570551254 295058388813025666) (.w4 327004170542327134 78179853041992466 353258962880478 207805238780952582))) (.seq (.seq (.w4 68611623665214534 378521852503328666 29627249451796682 230042440740706746) (.w4 230186661468379570 42718777814095678 93668639125053055 130824422814978978)) (.seq (.w4 207522325141981934 348679483335320646 215124799377967146 53552476259820894) (.seq (.w4 209206914268595254 176280728904472970 81419650062297806 81702138811197362) (.w4 162209836162681102 154461800960296126 172336857940431766 127165733296219094)))))) (.seq (.seq (.seq (.seq (.w4 326447748993714434 164598881561287010 175153192453346030 84242894091292170) (.w4 176845439634312294 130824422814981402 81420870062904210 310398993806731186)) (.seq (.w4 234119300888727206 178113172239228698 78888565788972862 377145143611429158) (.w4 215961728517153 93661647109952330 329260115133797146 280288571454196462))) (.seq (.seq (.w4 163053745463305286 160517593216002526 357546073897241014 274654592428082366) (.w4 308430064905162198 234119283708333598 164597928125604926 75646638526108398)) (.seq (.w4 23434808317771778 230186661553312546 212624505814586090 289296058573591321) (.w4 368948026785338274 261986826894909146 161224763870876186 21181848901461686)))) (.seq (.seq (.seq (.w4 78179681224296178 49334977288538278 138708561001257354 310407442007920662) (.w4 280140459580919462 78884665896805362 124631427731624230 81139042827047282)) (.seq (.w4 228638012227913982 176560382647931846 172333769664695818 170369754393551830) (.w4 58447730824517438 58901020507967954 212594247625146378 162211721606530902))) (.seq (.seq (.w4 176419155453478078 322786688846470782 81139042827047282 228638012227913982) (.w4 170508490301707206 126457978538496746 93664567637083327 221039764202001226)) (.seq (.w4 292532673053528994 385555728954626970 357546073897242470 131950867958663418) (.seq (.w4 280145115325335826 209352449511199302 126457836803266914 292567904586633586) (.w4 156012756528343585 2325173155208426 254110454029426462 2715))))))))
def a23 : List (Nat × Nat) := [(2173,5517325505152036078523714914861068),(1097,72845381609140076027674697),(2249,13872523567107611828279),(2293,510092958781862866736560848972),(499,945824577910353844516772364343),(885,510092958781646648868900102191),(1951,184100430626933205158505129957272909268982612535558174),(148,10425668629235740393221077408006220),(303,34231758998245107281612851837823205452),(2078,302205305932365281709487902594065167401036),(678,665519596475293991801839753096337956325153737520953516404209632989473342903521880965003487026576846548133745036196372761885515276292)]
noncomputable def s24 := ReplayFast.carry4 6 s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s23,ReplayFast.get4 s23 0) p23).1 a23 = true := by
  simp only [s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : ReplayFast.Good4 f s23) : ReplayFast.Good4 f s24 := ReplayFast.splice4 h ok23

def p24 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 131242683896760985 230186661525130886 95072406433371026 357546073897241014) (.w4 81559867853316726 176419722617233178 322786688846470782 127165733267640690)) (.seq (.w4 326447748993714434 164598881561287010 176560378358469490 292558691721347294) (.w4 19497208135623009 80715417182349802 178108314690853374 126457836803266366))) (.seq (.seq (.w4 322786688846467894 377564134687965406 158827527746029545 231446298147490922) (.w4 81841351404362166 80996900715569726 170508490319665662 173042087214650310)) (.seq (.w4 111821205604241910 97184301926785178 173744198315739666 154042577922763258) (.w4 238491195389714138 292530130472999486 138700430823068562 357546073944165306)))) (.seq (.seq (.seq (.w4 81559867853316726 173041692184223514 176419155453481462 322786688846470782) (.w4 81139042827047282 228638012227913982 170508490301707206 126457978538496746)) (.seq (.w4 105659307185473530 130820583060214297 306042148989767014 72836952525705498) (.w4 105624788684055914 78884000025871642 124631427731624230 209212656772780954))) (.seq (.seq (.w4 176283666555935110 357546073934473934 80715417148664278 80996900715569726) (.w4 81559867853316726 323771615186590206 175154781627552710 172337849939858158)) (.seq (.w4 375281749454463958 23296686805422078 173749970805663002 124489204231114478) (.seq (.w4 235109922402275758 292242294669780138 163053745694645302 344042752770904322) (.w4 95072406232963470 152212144266086838 103374204528298250 102670460994260502)))))) (.seq (.seq (.seq (.seq (.w4 127165733226088730 131950867958925570 280145115325335826 209352449511199302) (.w4 157137264935639394 176981534403400482 175159570485284310 344035228030765355)) (.seq (.w4 374117867083209102 378518562320876610 151787831595307514 176841308072779890) (.w4 230186661417126110 308430850867008234 310399002396921374 234119300888727206))) (.seq (.seq (.w4 176981534404321050 350237005999312342 326451515680428026 175154193187936610) (.w4 176415345897313006 126462483955255594 331368334310147139 40745219019966558)) (.seq (.w4 323948902800107058 166715140916978481 76219621586707446 494228380780174) (.w4 176848205597584130 308571884730126586 173744215687106766 176425129707111490)))) (.seq (.seq (.seq (.w4 124628446986438954 176559974773363490 230186661556722054 323778358188511978) (.w4 152211985352296886 127165733482858762 228635194586761474 209352449368461894)) (.seq (.w4 296712823936193394 71284931632629842 15563306086891522 229895986783519562) (.w4 159392273146649006 72410852966465802 344034437718016350 172019065733192078))) (.seq (.seq (.w4 234122200276871026 209352449362958690 330807325555757806 176279105213631222) (.w4 251819347607628494 251744738522766322 22177615791852745 77633841210274)) (.seq (.w4 305623269581458518 42583821230873298 157138665048312154 96901035946745626) (.seq (.w4 80857559306144010 81841351392692470 176701352124160510 163056219497238778) (.w4 209354038667975666 209213296779663798 98737443560561082 170507326319039046))))))) (.seq (.seq (.seq (.seq (.seq (.w4 176279105213633434 394384761159232206 366554140740358482 42573547691774754) (.w4 280149522147115022 109426672412858758 81983850055010570 164599470023969046)) (.seq (.w4 163049244468908998 209354038667975666 209213296779663798 176560378362796474) (.w4 126457720713970166 104078055213145895 158400947395045226 312651463859183398))) (.seq (.seq (.w4 107322297188290754 357546073944165414 310399028167511938 234119300888727206) (.w4 228633485415882522 251713974004421402 209354038667973538 209213296779663798)) (.seq (.w4 98737443560561082 170507326319039046 176279105213633434 289677547291617998) (.w4 394420472657288818 123922534734695702 75655081341718950 73396316046295042)))) (.seq (.seq (.seq (.w4 173741711740315082 321233662953853350 326445992431918486 176278903437338162) (.w4 119137623329811150 139692868632906382 310399028167511166 234119300888727206)) (.seq (.w4 178113172239228698 126457836853073726 176841999297225914 119174706137732006) (.w4 71847580939257833 340377324291691310 173749755935261786 172336690327259482))) (.seq (.seq (.w4 231447633614668618 357546073895537642 234119275118136854 152916673595382114) (.w4 251713974004421402 209354038667973538 209213296779663798 98737443560561082)) (.seq (.w4 170507326319039046 176279105213633434 119174079075396302 344034072368850377) (.seq (.w4 280527175333910926 71288840104513906 172344610164375554 163056219497239022) (.w4 209354038667975666 209213296779663798 98737443560561082 170507326319039046)))))) (.seq (.seq (.seq (.seq (.w4 176279105213633434 45645970913438414 296746070445328466 74141936718646) (.w4 350237053241598878 158260605210667518 274508486112652050 176700527388469766)) (.seq (.w4 231307450290868010 230186661556722102 143915848070402794 308437117170946278) (.w4 234119283708333598 178108495019841890 330807325555758910 161501664677268214))) (.seq (.seq (.w4 118716689725363110 87473273342333146 378525030604537870 161782671555107246) (.w4 236375872607127439 172343897487386498 293091070160864074 138700134470325138)) (.seq (.w4 357546073947049726 80996900715569726 81559867853316726 178113172346837502) (.w4 176844335819331938 344036649404671162 231309129675643278 170369801512622474)))) (.seq (.seq (.seq (.w4 143915787941516186 68087105237488198 355861952925606001 172056839032744418) (.w4 385555728824206154 81420758163852326 80996900715571122 81559867853316726)) (.seq (.w4 323771615186590206 175154781627552710 96029665281774318 166708182893530358) (.w4 223427572656711782 160520337721597770 385555729056864874 152210933083612146))) (.seq (.seq (.w4 81702138855098634 81139042827045134 164599470023969022 330809855308927726) (.w4 176981173488650998 355303443906996327 292246014138585578 176283666457110630)) (.seq (.w4 152211714806590158 127165733482858762 131950867958925570 280145115325335826) (.seq (.w4 228633485415879238 330811148080059118 231309129598438134 54962380971645370) (.w4 209354038667969914 68126750 0 0))))))))
def a24 : List (Nat × Nat) := [(818,281375422314375685680918079694579590065954270988566582),(567,309519468376497044825504604194),(701,62267206882543373069697100),(1788,95792390556956002554571937333338896631729001920028680),(506,1272640143523420327074672689183),(1022,349852148055273483630812624212624071573580),(483,4103680155387249962267010811564834270682398796),(2680,23386869885346116961013727566189765070385006084145),(519,952331138994336433408439204839693253007648500217532417482021692586519082134216738)]
noncomputable def s25 := ReplayFast.carry4 6 s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s24,ReplayFast.get4 s24 0) p24).1 a24 = true := by
  simp only [s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : ReplayFast.Good4 f s24) : ReplayFast.Good4 f s25 := ReplayFast.splice4 h ok24

def p25 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 170364591590545377 336579100242417466 68048665121457650 387065509822927730) (.w4 73118384427706122 68048665121466850 251713973801914950 126455646514910114)) (.seq (.w4 231589926066923058 231730659260176814 176982779801965426 109005815843098618) (.w4 121530275764218050 17667827016207182 248343055935670198 238343564472816438))) (.seq (.seq (.w4 237925956317026510 378655151030216898 172052981884979194 71295149456556034) (.w4 79869721107957798 173749970683625818 143915787927357326 326445992537559974)) (.seq (.w4 176278903437338162 152212144475679438 112523094754134282 81702138598328602) (.w4 80857559324100878 81139042827045110 164599470023969022 126459022216991470)))) (.seq (.seq (.seq (.w4 176841999297225914 33716851707449838 207658638676918526 229895883727248602) (.w4 42860954182428210 366557108738632135 355296876758238342 172053939949343562)) (.seq (.w4 14850186589701634 642262982788158 61577910653485066 294495202341619406) (.w4 339811041497784518 161501217877468718 231729662847947290 230042440740706102))) (.seq (.seq (.w4 228635194727012782 344037993803354694 126459022209784206 176841999297225914) (.w4 160375292404863471 110838771585063986 4157015245786758 385555729123448594)) (.seq (.w4 80715417165434726 81559867853316726 42859588429355518 323771542236761610) (.seq (.w4 228638961273474870 344033166253036486 58201340357450126 144929773812655290) (.w4 262270896144981705 215119611107542394 55100592920529074 69876169411593486)))))) (.seq (.seq (.seq (.seq (.w4 70882008958234 159396971940741570 209216771232698882 12321550549850502) (.w4 58201340413158962 115619259272823263 348400933150593838 72561395442470)) (.seq (.w4 138140753425013690 163049446295411994 17663111003574914 385555728960389598) (.w4 126886345633238886 131950867958663418 280145115325335826 349526266174837318))) (.seq (.seq (.w4 81420818465755650 170508902636529586 209354038667968862 144892257489454710) (.w4 209072554975766062 58235335028054410 311561607308844313 305897765071299053)) (.seq (.w4 338684767881855170 172061086576345606 159104974016549506 176555555086337654) (.w4 230186661468117434 96901036004283282 234119275118136854 126462728647807558)))) (.seq (.seq (.seq (.w4 209072554975766062 162210622039464330 81420818465753846 209352449422600114) (.w4 305586767576634226 6834321760129362 311527406197998086 388936834585791838)) (.seq (.w4 344039849279165058 107324101098019214 80715417148656322 330807325560609278) (.w4 323769605032060622 228638961273474870 338549231786595270 53972841824326378))) (.seq (.seq (.w4 53832100086483058 161501651949528414 343932625367929762 355864542691532913) (.w4 162210622201074030 137012177963258770 310407442007920382 234119300888727206)) (.seq (.w4 178113172239228698 170508812442212158 343932165807606518 163056030360478413) (.seq (.w4 40754362831801990 344038178467283446 385555728954628494 357546073931059046) (.w4 81559867853316726 323771615186590206 170510444511826886 175150817485852170))))))) (.seq (.seq (.seq (.seq (.seq (.w4 156573970278093730 15833459362038966 70392382031890 156016059276525806) (.w4 393861139218501994 160520337721596110 385555729068137066 81419538393139906)) (.seq (.w4 127158783968094130 131950867958925570 280145115325335826 228633485415879238) (.w4 344032917141394158 18231893664536974 175150817485853210 109991605412924938))) (.seq (.seq (.w4 120405742410599386 251569765981421610 61019972816666974 7810932752713202) (.w4 230041809350106910 228638961273474026 4155615093396422 170369754393547290)) (.seq (.w4 151329619825989438 106331568492842238 2327419267521794 226101683547607378) (.w4 160517915267635738 230186661374530074 81421282120635114 80715417148663730)))) (.seq (.seq (.seq (.w4 80996900715569726 170508490319665662 98737443596866502 176279105229099302) (.w4 152247865580268238 152211796534829461 343897453860294398 81420870062904210)) (.seq (.w4 81702138811197362 164601041981999374 228634438762963954 176419838438609778) (.w4 271702952548733422 382845828986900298 166005139671157974 160370915855507350))) (.seq (.seq (.w4 138134358230505718 349525974294142234 385555728938636198 357546073932894054) (.w4 127158783968086606 131950867958925570 280145115325335826 228633485415879238)) (.seq (.w4 161501651773100782 42011336740374566 209354038667968858 71283540069910522) (.seq (.w4 330808863325885258 170368074858695414 121534188207969178 172056413645378350) (.w4 6834321831567146 393853987880905150 166705863623643674 230186661468117434)))))) (.seq (.seq (.seq (.seq (.w4 126878121023968146 159392350315677946 356844830364209446 357546073893839858) (.w4 170509856072210786 45951028357829190 343897354999758850 126455646514910114)) (.seq (.w4 75686972558218098 280709770617356685 75651191043458622 70632898233626) (.w4 12174989209044970 154469888384369834 209070927138722710 209352213200840242))) (.seq (.seq (.w4 98737443519664562 383549769853768562 176841582744635606 126457978532860486) (.w4 279585872014513059 341928292977280378 70418193130654 11341017913426142)) (.seq (.w4 230041809380381594 81139042827052094 344032917150828798 163044936616581518) (.w4 78888763287211654 81702138823647862 81420869921868046 209352449422600114)))) (.seq (.seq (.seq (.w4 383582474955595546 176278907671220742 175150817485859534 94938281778843146) (.w4 292250626968856478 130816051779800814 78888746129494274 176278658767063274)) (.seq (.w4 81419538393148110 310398993806731186 234119300888727206 178113172239228698) (.w4 170508812442212158 80331318197161482 18264793067759477 30336588848104721))) (.seq (.seq (.w4 121813680073282350 314481909980533162 173751319597089962 223428431573484038) (.w4 292245593121955158 170368117845855982 85219506643211154 357546073893834598)) (.seq (.w4 81559867853316726 178113172346837502 126457497550657342 80296133825078458) (.seq (.w4 175153007764384406 35821966587234959 71771093402890 176556461225878986) (.w4 209352213200840242 42047775089693106 0 0))))))))
def a25 : List (Nat × Nat) := [(2608,1262776220732508729417831669886),(2673,15769832942228823451676986476587596914573586162925437028917274),(119,1336454352964937971338406458458892870831400207779990069262),(1088,653419577191570005955548614696313084330080),(1256,76169927613124292226170956),(570,62267206882543371056431180),(675,633887567320997244115985465372),(298,191580761716765005400539842445401556399139585293279261)]
noncomputable def s26 := ReplayFast.carry4 6 s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s25,ReplayFast.get4 s25 0) p25).1 a25 = true := by
  simp only [s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : ReplayFast.Good4 f s25) : ReplayFast.Good4 f s26 := ReplayFast.splice4 h ok25

def p26 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.w4 170508490145868437 330807325495853558 311207054410320630 158827506312219910) (.w4 81418022182651006 126886345633245106 228635194586499322 175154193187934790)) (.seq (.w4 156996527436927726 111821214233105198 46096374339800218 149394151917556078) (.seq (.w4 388094471244554886 172758937136210842 231449184263934874 113798025562364342) (.w4 80715417148664278 81559867853316726 178113172346837502 176841599986243390)))) (.seq (.seq (.w4 170508490463971562 330807325495853558 42015442574314230 153200944753314979) (.seq (.w4 251855119305215622 231309133940075014 176278903437338162 357546073934473934) (.w4 81559867853316726 323771615186590206 170510444511826886 126455534554122474))) (.seq (.w4 8238488247542970 355437086030731707 172055258452536086 310408296794755470) (.seq (.w4 234119300888727206 178113172239228698 170508812442212158 176841599865261578) (.w4 46339101201601354 42011517026895786 17666027307205626 170508490463971982))))) (.seq (.seq (.seq (.w4 98737443519664562 15941422955172722 45287150970938798 120693239269626017) (.w4 246362646417576442 15562223632585506 17949117207094578 337840716648743414)) (.seq (.w4 53974516907189598 316589265686562086 176566730711957518 344042752675354422) (.seq (.w4 142360567392573838 80715417148664278 153761098434417150 330808867340489622) (.w4 349525767962955274 138700976016789742 81702138811191030 164601041981999374)))) (.seq (.seq (.w4 81420646580954098 209352449422600114 176839555512341230 142396499289379730) (.seq (.w4 121987939699597805 207669659909165897 336584013743591766 209070927004239358) (.w4 172338455452388390 121954121059205962 176418300709770010 138137845715374486))) (.seq (.w4 138700976066864846 81702138811191030 231311942945147150 176276605558918806) (.seq (.w4 80857559137856206 96902783914936566 228638961273474026 230186661411492806) (.w4 98737443596866282 104084715276964722 242565981204982070 68897565681723930)))))) (.seq (.seq (.seq (.seq (.w4 222154471114213074 176563728499022362 231309082430870250 81421234875996598) (.w4 80857559324108722 164599470023969014 162064421389013958 152494469679876330)) (.seq (.w4 172333980216791446 154042564878992202 385555728960653966 225785484901946226) (.seq (.w4 104083737314924834 242565981204980222 68897565681723930 230041809446569682) (.w4 109426672324516270 228638961273475258 81983849916994502 80857559324100886)))) (.seq (.seq (.w4 349772789814593782 236233155077016414 494790980477734 241437843562762750) (.seq (.w4 103381647532299162 81983849797191930 153761098434414870 349525767962956710) (.w4 138700976016789742 81702138811191030 164601041981999374 81420646580954098))) (.seq (.w4 209352449422600114 30334179485618926 30756378945852194 154042564864184270) (.seq (.w4 385555728960653966 45962619390366578 172765654367928322 159107409338504010) (.w4 121954121065104234 142360803485356826 176415749599596174 134761537596499662))))) (.seq (.seq (.seq (.w4 95072865777815834 176558192369406882 170369754393549230 96901036004283282) (.seq (.w4 81420646493130598 80715417148663730 81559867853316726 323771615186590206) (.w4 175154781627552710 280177014119928558 153757095483478941 175159570485285382))) (.seq (.w4 280142770315006386 78884455334711815 71771202202262 173745701486273994) (.seq (.w4 176560202218278274 170369754393547502 126457497500849982 120581698869858678) (.w4 130826162209497089 8244617225767698 46380662487716758 170369754393547674)))) (.seq (.seq (.w4 138706675705516946 80864598500380470 164599470023969014 170508812424254406) (.seq (.w4 209390747579518474 173741522555835181 158124957144122626 162208504608395698) (.w4 78887041022890410 120265454949338634 387246180712387402 154042564774665182))) (.seq (.w4 170368117764067842 159390551008285586 159112279864577546 383548519965856538) (.seq (.w4 170508490271297810 165969887928718226 42855671314057994 385555728838231298) (.w4 280142770345677682 289956818904746178 100707768393467074 31068747746577170)))))))
def a26 : List (Nat × Nat) := [(321,1961808328311448259214603063463213579147832559406732754950),(866,615301641447810450967944551703953053819025),(1151,7983872021057379988738463009580330399462907525383013298290454560869899798294640836642),(1990,7600977402654219681868),(1487,436965099574592236681212072803659747524653),(856,42041014048216306017768078256445702220),(1211,76472159067983963551793225),(560,53173298512914974165693472325748883504),(220,16070759842742818689217339194249772793881861489447000732999712)]
noncomputable def s27 := ReplayFast.carry4 6 s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s26,ReplayFast.get4 s26 0) p26).1 a26 = true := by
  simp only [s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : ReplayFast.Good4 f s26) : ReplayFast.Good4 f s27 := ReplayFast.splice4 h ok26

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem allReplay {f : Nat → Bool} (h : Good4 f s0) : Good4 f s27 := by
  have h1 := step0 h
  have h2 := step1 h1
  have h3 := step2 h2
  have h4 := step3 h3
  have h5 := step4 h4
  have h6 := step5 h5
  have h7 := step6 h6
  have h8 := step7 h7
  have h9 := step8 h8
  have h10 := step9 h9
  have h11 := step10 h10
  have h12 := step11 h11
  have h13 := step12 h12
  have h14 := step13 h13
  have h15 := step14 h14
  have h16 := step15 h15
  have h17 := step16 h16
  have h18 := step17 h17
  have h19 := step18 h18
  have h20 := step19 h19
  have h21 := step20 h20
  have h22 := step21 h21
  have h23 := step22 h22
  have h24 := step23 h23
  have h25 := step24 h24
  have h26 := step25 h25
  have h27 := step26 h26
  exact h27

def outDec (w : Nat) : Nat := (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
def outRef (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 36 then (if page < 18 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x27f04fdc9fb13f527e84fcc9f913f127e04fbc9f713ed27d84fac9f513e927d04f9c9f313e527c84f8c850105b20b4416481b0fa51ee23cd874f0e9d1b9c359867b8b2314e8299052d88e10cd01994331865f0cba145823d830306000be817782e605ca0b3415702700406035006880c50162016800c8014 else 0x287050dca1b1435286850cca191431286050bca17142d285850aca1514292850509ca1314252848508ca1114212840507ca0f141d2838506ca0d14192830505ca0b14152828504ca0914112820503ca07140d2818502ca0514092810501ca0314052808500ca01140128004ffc9ff13fd27f84fec9fd13f9) else (if page < 3 then 0x28f051dca3b147528e851cca39147128e051bca37146d28d851aca35146928d0519ca33146528c8518ca31146128c0517ca2f145d28b8516ca2d145928b0515ca2b145528a8514ca29145128a0513ca27144d2898512ca2514492890511ca2314452888510ca211441288050fca1f143d287850eca1d1439 else 0x297052dca5b14b5296852cca5914b1296052bca5714ad295852aca5514a92950529ca5314a52948528ca5114a12940527ca4f149d2938526ca4d14992930525ca4b14952928524ca4914912920523ca47148d2918522ca4514892910521ca4314852908520ca411481290051fca3f147d28f851eca3d1479)) else (if page < 6 then (if page < 5 then 0x29f053dca7b14f529e853cca7914f129e053bca7714ed29d853aca7514e929d0539ca7314e529c8538ca7114e129c0537ca6f14dd29b8536ca6d14d929b0535ca6b14d529a8534ca6914d129a0533ca6714cd2998532ca6514c92990531ca6314c52988530ca6114c1298052fca5f14bd297852eca5d14b9 else 0x2a7054dca9b15352a6854cca9915312a6054bca97152d2a5854aca9515292a50549ca9315252a48548ca9115212a40547ca8f151d2a38546ca8d15192a30545ca8b15152a28544ca8915112a20543ca87150d2a18542ca8515092a10541ca8315052a08540ca8115012a0053fca7f14fd29f853eca7d14f9) else (if page < 7 then 0x2af055dcabb15752ae855ccab915712ae055bcab7156d2ad855acab515692ad0559cab315652ac8558cab115612ac0557caaf155d2ab8556caad15592ab0555caab15552aa8554caa915512aa0553caa7154d2a98552caa515492a90551caa315452a88550caa115412a8054fca9f153d2a7854eca9d1539 else (if page < 8 then 0x2b7056dcadb15b52b6856ccad915b12b6056bcad715ad2b5856acad515a92b50569cad315a52b48568cad115a12b40567cacf159d2b38566cacd15992b30565cacb15952b28564cac915912b20563cac7158d2b18562cac515892b10561cac315852b08560cac115812b0055fcabf157d2af855ecabd1579 else 0x2bf057dcafb15f52be857ccaf915f12be057bcaf715ed2bd857acaf515e92bd0579caf315e52bc8578caf115e12bc0577caef15dd2bb8576caed15d92bb0575caeb15d52ba8574cae915d12ba0573cae715cd2b98572cae515c92b90571cae315c52b88570cae115c12b8056fcadf15bd2b7856ecadd15b9)))) else (if page < 13 then (if page < 11 then (if page < 10 then 0x2c7058dcb1b16352c6858ccb1916312c6058bcb17162d2c5858acb1516292c50589cb1316252c48588cb1116212c40587cb0f161d2c38586cb0d16192c30585cb0b16152c28584cb0916112c20583cb07160d2c18582cb0516092c10581cb0316052c08580cb0116012c0057fcaff15fd2bf857ecafd15f9 else 0x2cf059dcb3b16752ce859ccb3916712ce059bcb37166d2cd859acb3516692cd0599cb3316652cc8598cb3116612cc0597cb2f165d2cb8596cb2d16592cb0595cb2b16552ca8594cb2916512ca0593cb27164d2c98592cb2516492c90591cb2316452c88590cb2116412c8058fcb1f163d2c7858ecb1d1639) else (if page < 12 then 0x2d725ae0b5b96b62d6a5ad0b5996b22d625ac0b5796ae2d5a5ab0b5596aa2d525aa0b5396a62d4a5a90b5196a22d425a80b4f969e2d3a5a70b4d969a2d325a60b4b96962d2a5a50b4996922d225a40b47968e2d1a5a30b45968a2d125a20b4396862d0a5a10b4196822d025a00b3f967e2cf859ecb3d1679 else 0x2df25be0b7b96f62dea5bd0b7996f22de25bc0b7796ee2dda5bb0b7596ea2dd25ba0b7396e62dca5b90b7196e22dc25b80b6f96de2dba5b70b6d96da2db25b60b6b96d62daa5b50b6996d22da25b40b6796ce2d9a5b30b6596ca2d925b20b6396c62d8a5b10b6196c22d825b00b5f96be2d7a5af0b5d96ba)) else (if page < 15 then (if page < 14 then 0x2e725ce0b9b97362e6a5cd0b9997322e625cc0b97972e2e5a5cb0b95972a2e525ca0b9397262e4a5c90b9197222e425c80b8f971e2e3a5c70b8d971a2e325c60b8b97162e2a5c50b8997122e225c40b87970e2e1a5c30b85970a2e125c20b8397062e0a5c10b8197022e025c00b7f96fe2dfa5bf0b7d96fa else 0x2ef25de0bbb97762eea5dd0bb997722ee25dc0bb7976e2eda5db0bb5976a2ed25da0bb397662eca5d90bb197622ec25d80baf975e2eba5d70bad975a2eb25d60bab97562eaa5d50ba997522ea25d40ba7974e2e9a5d30ba5974a2e925d20ba397462e8a5d10ba197422e825d00b9f973e2e7a5cf0b9d973a) else (if page < 16 then 0x2f725ee0bdb97b62f6a5ed0bd997b22f625ec0bd797ae2f5a5eb0bd597aa2f525ea0bd397a62f4a5e90bd197a22f425e80bcf979e2f3a5e70bcd979a2f325e60bcb97962f2a5e50bc997922f225e40bc7978e2f1a5e30bc5978a2f125e20bc397862f0a5e10bc197822f025e00bbf977e2efa5df0bbd977a else (if page < 17 then 0x2ff25fe0bfb97f62fea5fd0bf997f22fe25fc0bf797ee2fda5fb0bf597ea2fd25fa0bf397e62fca5f90bf197e22fc25f80bef97de2fba5f70bed97da2fb25f60beb97d62faa5f50be997d22fa25f40be797ce2f9a5f30be597ca2f925f20be397c62f8a5f10be197c22f825f00bdf97be2f7a5ef0bdd97ba else 0x307260e0c1b9836306a60d0c199832306260c0c17982e305a60b0c15982a305260a0c139826304a6090c11982230426080c0f981e303a6070c0d981a30326060c0b9816302a6050c09981230226040c07980e301a6030c05980a30126020c039806300a6010c01980230026000bff97fe2ffa5ff0bfd97fa))))) else (if page < 27 then (if page < 22 then (if page < 20 then (if page < 19 then 0x30f461e4c3c187730ec61d4c3a187330e461c4c38186f30dc61b4c36186b30d461a4c34186730cc6194c32186330c46184c30185f30bc6174c2e185b30b46164c2c185730ac6154c2a185230a26140c27984e309a6130c25984a30926120c239846308a6110c21984230826100c1f983e307a60f0c1d983a else 0x317462e4c5c18b7316c62d4c5a18b3316462c4c5818af315c62b4c5618ab315462a4c5418a7314c6294c5218a331446284c50189f313c6274c4e189b31346264c4c1897312c6254c4a189331246244c48188f311c6234c46188b31146224c441887310c6214c42188331046204c40187f30fc61f4c3e187b) else (if page < 21 then 0x31f463e4c7c18f731ec63d4c7a18f331e463c4c7818ef31dc63b4c7618eb31d463a4c7418e731cc6394c7218e331c46384c7018df31bc6374c6e18db31b46364c6c18d731ac6354c6a18d331a46344c6818cf319c6334c6618cb31946324c6418c7318c6314c6218c331846304c6018bf317c62f4c5e18bb else 0x327464e4c9c1937326c64d4c9a1933326464c4c98192f325c64b4c96192b325464a4c941927324c6494c92192332446484c90191f323c6474c8e191b32346464c8c1917322c6454c8a191332246444c88190f321c6434c86190b32146424c841907320c6414c82190332046404c8018ff31fc63f4c7e18fb)) else (if page < 24 then (if page < 23 then 0x32f665e8cbc997832ee65d8cba997432e665c8cb8997032de65b8cb6996c32d665a8cb4996832ce6594cb2196332c46584cb0195f32bc6574cae195b32b46564cac195732ac6554caa195332a46544ca8194f329c6534ca6194b32946524ca41947328c6514ca2194332846504ca0193f327c64f4c9e193b else 0x337666e8cdc99b8336e66d8cda99b4336666c8cd899b0335e66b8cd699ac335666a8cd499a8334e6698cd299a433466688cd099a0333e6678cce999c33366668ccc9998332e6658cca999433266648cc89990331e6638cc6998c33166628cc49988330e6618cc2998433066608cc0998032fe65f8cbe997c) else (if page < 25 then 0x33f667e8cfc99f833ee67d8cfa99f433e667c8cf899f033de67b8cf699ec33d667a8cf499e833ce6798cf299e433c66788cf099e033be6778cee99dc33b66768cec99d833ae6758cea99d433a66748ce899d0339e6738ce699cc33966728ce499c8338e6718ce299c433866708ce099c0337e66f8cde99bc else (if page < 26 then 0x347668e8d1c9a38346e68d8d1a9a34346668c8d189a30345e68b8d169a2c345668a8d149a28344e6898d129a2434466888d109a20343e6878d0e9a1c34366868d0c9a18342e6858d0a9a1434266848d089a10341e6838d069a0c34166828d049a08340e6818d029a0434066808d009a0033fe67f8cfe99fc else 0x34f669e8d3c9a7834ee69d8d3a9a7434e669c8d389a7034de69b8d369a6c34d669a8d349a6834ce6998d329a6434c66988d309a6034be6978d2e9a5c34b66968d2c9a5834ae6958d2a9a5434a66948d289a50349e6938d269a4c34966928d249a48348e6918d229a4434866908d209a40347e68f8d1e9a3c)))) else (if page < 31 then (if page < 29 then (if page < 28 then 0x35766ae8d5c9ab8356e6ad8d5a9ab435666ac8d589ab0355e6ab8d569aac35566aa8d549aa8354e6a98d529aa435466a88d509aa0353e6a78d4e9a9c35366a68d4c9a98352e6a58d4a9a9435266a48d489a90351e6a38d469a8c35166a28d449a88350e6a18d429a8435066a08d409a8034fe69f8d3e9a7c else 0x35f66be8d7c9af835ee6bd8d7a9af435e66bc8d789af035de6bb8d769aec35d66ba8d749ae835ce6b98d729ae435c66b88d709ae035be6b78d6e9adc35b66b68d6c9ad835ae6b58d6a9ad435a66b48d689ad0359e6b38d669acc35966b28d649ac8358e6b18d629ac435866b08d609ac0357e6af8d5e9abc) else (if page < 30 then 0x36786cecd9d1b3936706cdcd9b1b3536686cccd991b3136606cbcd971b2d36586cacd951b2936506c9cd931b2436466c88d909b20363e6c78d8e9b1c36366c68d8c9b18362e6c58d8a9b1436266c48d889b10361e6c38d869b0c36166c28d849b08360e6c18d829b0436066c08d809b0035fe6bf8d7e9afc else 0x36f86decdbd1b7936f06ddcdbb1b7536e86dccdb91b7136e06dbcdb71b6d36d86dacdb51b6936d06d9cdb31b6536c86d8cdb11b6136c06d7cdaf1b5d36b86d6cdad1b5936b06d5cdab1b5536a86d4cda91b5136a06d3cda71b4d36986d2cda51b4936906d1cda31b4536886d0cda11b4136806cfcd9f1b3d)) else (if page < 33 then (if page < 32 then 0x37786eecddd1bb937706edcddb1bb537686eccdd91bb137606ebcdd71bad37586eacdd51ba937506e9cdd31ba537486e8cdd11ba137406e7cdcf1b9d37386e6cdcd1b9937306e5cdcb1b9537286e4cdc91b9137206e3cdc71b8d37186e2cdc51b8937106e1cdc31b8537086e0cdc11b8137006dfcdbf1b7d else 0x37fe6ff8dfe9bfc37f66fe8dfc9bf837ee6fd8dfa9bf437e66fc8df89bf037de6fb8df69bec37d66fa8df49be837ce6f98df29be437c66f88df09be037be6f78dee9bdc37b66f68dec9bd837ae6f58dea9bd437a66f48de81bcf379c6f34de61bcb37946f24de41bc7378c6f14de21bc337826f00ddf9bbe) else (if page < 34 then 0x387e70f8e1e9c3c387670e8e1c9c38386e70d8e1a9c34386670c8e189c30385e70b8e169c2c385670a8e149c28384e7098e129c2438467088e109c20383e7078e0e9c1c38367068e0c9c18382e7058e0a9c1438267048e089c10381e7038e069c0c38167028e049c08380e7018e029c0438067008e009c00 else (if page < 35 then 0x39027200e3f9c7e38fa71f0e3d9c7a38f271e0e3b9c7638ea71d0e399c7238e271c0e379c6e38da71b0e359c6a38d271a0e331c6538c8718ce311c6138c0717ce2f1c5d38b8716ce2d1c5938b0715ce2b1c5538a8714ce291c5138a0713ce271c4d38967128e249c48388e7118e229c4438867108e209c40 else 0x39847304e601cbf397c72f4e5e1cbb397472e4e5c1cb7396c72d4e5a1cb3396472c4e581caf395c72b4e561cab395472a4e541ca7394c7294e521ca339447284e501c9f393c7274e4e1c9b39347264e4c1c96392a7250e499c9239227240e479c8e391a7230e459c8a39127220e439c86390a7210e419c82)))))) else (if page < 54 then (if page < 45 then (if page < 40 then (if page < 38 then (if page < 37 then 0x3a047404e801cff39fc73f4e7e1cfb39f473e4e7c1cf739ec73d4e7a1cf339e473c4e781cef39dc73b4e761ceb39d473a4e741ce739cc7394e721ce339c47384e701cdf39bc7374e6e1cdb39b47364e6c1cd739ac7354e6a1cd339a47344e681ccf399c7334e661ccb39947324e641cc7398c7314e621cc3 else 0x3a8a7510ea19d423a827500e9f9d3e3a7a74f0e9d9d3a3a7274e0e9b9d363a6a74d0e999d323a6274c0e979d2e3a5a74b0e959d2a3a5274a0e939d263a4a7490e919d223a427480e8f9d1e3a3a7470e8d9d1a3a32745ce8b1d153a28744ce891d113a20743ce871d0c3a167428e849d083a0e7418e829d03) else (if page < 39 then 0x3b0a7610ec19d823b027600ebf9d7e3afa75f0ebd9d7a3af275e0ebb9d763aea75d0eb99d723ae275c0eb79d6e3ada75b0eb59d6a3ad275a0eb39d663aca7590eb19d623ac27580eaf9d5e3aba7570ead9d5a3ab27560eab9d563aaa7550ea99d523aa27540ea79d4e3a9a7530ea59d4a3a927520ea39d46 else 0x3b8a7710ee19dc23b827700edf9dbe3b7a76f0edd9dba3b7276e0edb9db63b6a76d0ed99db23b6276c0ed79dae3b5a76b0ed59daa3b5276a0ed39da63b4a7690ed19da23b427680ecf9d9e3b3a7670ecd9d9a3b327660ecb9d963b2a7650ec99d923b227640ec79d8e3b1a7630ec59d8a3b127620ec39d86)) else (if page < 42 then (if page < 41 then 0x3c0a7810f019e023c027800eff9dfe3bfa77f0efd9dfa3bf277e0efb9df63bea77d0ef99df23be277c0ef79dee3bda77b0ef59dea3bd277a0ef39de63bca7790ef19de23bc27780eef9dde3bba7770eed9dda3bb27760eeb9dd63baa7750ee99dd23ba27740ee79dce3b9a7730ee59dca3b927720ee39dc6 else 0x3c8a7910f219e423c827900f1f9e3e3c7a78f0f1d9e3a3c7278e0f1b9e363c6a78d0f199e323c6278c0f179e2e3c5a78b0f159e2a3c5278a0f139e263c4a7890f119e223c427880f0f9e1e3c3a7870f0d9e1a3c327860f0b9e163c2a7850f099e123c227840f079e0e3c1a7830f059e0a3c127820f039e06) else (if page < 43 then 0x3d0c7a14f421e833d047a04f401e7f3cfc79f4f3e1e7b3cf479e4f3c1e773cec79d4f3a1e733ce479c4f381e6f3cdc79b4f361e6a3cd279a0f339e663cca7990f319e623cc27980f2f9e5e3cba7970f2d9e5a3cb27960f2b9e563caa7950f299e523ca27940f279e4e3c9a7930f259e4a3c927920f239e46 else (if page < 44 then 0x3d907b1cf631ec53d887b0cf611ec13d807afcf5f1ebd3d787aecf5d1eb93d707adcf5b1eb53d687accf591eb13d607abcf571ead3d587aacf551ea93d507a9cf531ea53d487a8cf511ea13d407a7cf4f1e9d3d387a6cf4d1e993d307a5cf4b1e953d287a4cf491e913d1e7a38f469e8c3d147a24f441e87 else 0x3e107c1cf831f053e087c0cf811f013e007bfcf7f1efd3df87becf7d1ef93df07bdcf7b1ef53de87bccf791ef13de07bbcf771eed3dd87bacf751ee93dd07b9cf731ee53dc87b8cf711ee13dc07b7cf6f1edd3db87b6cf6d1ed93db07b5cf6b1ed53da87b4cf691ed13da07b3cf671ecd3d987b2cf651ec9)))) else (if page < 49 then (if page < 47 then (if page < 46 then 0x3e947d24fa41f473e8c7d14fa21f423e827d00f9f9f3e3e7a7cf0f9d9f3a3e727ce0f9b9f363e6a7cd0f999f323e627cc0f979f2e3e5a7cb0f959f2a3e527ca0f939f263e4a7c90f919f223e427c80f8f9f1e3e3a7c70f8d9f1a3e327c60f8b9f163e2a7c50f899f123e227c40f879f0d3e187c2cf851f09 else 0x3f147e24fc41f873f0c7e14fc21f833f047e04fc01f7f3efc7df4fbe1f7b3ef47de4fbc1f773eec7dd4fba1f733ee47dc4fb81f6f3edc7db4fb61f6b3ed47da4fb41f673ecc7d94fb21f633ec47d84fb01f5f3ebc7d74fae1f5b3eb47d64fac1f573eac7d54faa1f533ea47d44fa81f4f3e9c7d34fa61f4b) else (if page < 48 then 0x3f967f28fe49fc83f8e7f18fe29fc43f867f08fe09fc03f7e7ef4fde1fbb3f747ee4fdc1fb73f6c7ed4fda1fb33f647ec4fd81faf3f5c7eb4fd61fab3f547ea4fd41fa73f4c7e94fd21fa33f447e84fd01f9f3f3c7e74fce1f9b3f347e64fcc1f973f2c7e54fca1f933f247e44fc81f8f3f1c7e34fc61f8b else 0x401c8035006200b401480250042007400c80150022003400480050001fff3ffc7ff0ffd9ff93ff07fdcffb1ff53fe87fccff91ff13fe07fbcff71fed3fd87facff51fe93fd07f9cff29fe43fc67f88ff09fe03fbe7f78fee9fdc3fb67f68fec9fd83fae7f58fea9fd43fa67f48fe89fd03f9e7f38fe69fcc)) else (if page < 51 then (if page < 50 then 0x40a0813d027204d4098812d02520494090811d023204540868109020a040407e80f901ea03c407680e501c2037406c80d501a2033406480c5018202f405c80b5016202b405480a50142027404c8095012202340448085010201f403c807500e201b4034806500c2017402c805500a201340248045008200f else 0x41248245048208f411c8235046208b411482250442087410c8215042208341048205040207f40fc81f503e207b40f481e503c207740ec81d503a207340e481c5038206f40dc81b5036206b40d481a5034206740cc8195032206340c48185030205f40bc817502e205b40b4816502c205740ac8155029a052) else (if page < 52 then 0x41aa835106920d141a0833d06720cd4198832d06520c94190831d06320c54188830d06120c1418082fd05f20bc417682e905ca0b8416c82d505a20b3416482c505820af415c82b505620ab415482a505420a7414c829505220a341448285050209f413c827504e209b4134826504c2097412c825504a2093 else (if page < 53 then 0x4230845d08b21154228844d08921114220843d087210d4218842d08521094210841d08321054208840d081210141fe83f907ea0fc41f683e907ca0f841ee83d907aa0f441e683c9078a0f041de83b9076a0ec41d683a9074a0e841ce8399072a0e241c2838106fa0de41ba837106da0da41b2836106ba0d6 else 0x42b485650ac215742ac85550aa215342a485450a8214f429c85350a6214b429485250a42147428c85150a22143428485050a0213f427c84f109da13a427284dd09b2135426884cd0992131426084bd097212d425884ad09521294250849d09321254248848d09121214240847d08f211d4238846d08d2119))))) else (if page < 63 then (if page < 58 then (if page < 56 then (if page < 55 then 0x433686690cca198432e86590caa194432686490c8a190431e86390c6a18c431686290c4a188430e86190c2a184430686090c0a18042fe85f90be217b42f485e50bc217742ec85d50ba217342e485c50b8216f42dc85b50b6216b42d485a50b4216742cc85950b2216342c485850b0215f42bc85750ae215b else 0x43b887690eca1d843ae87590eaa1d443a687490e8a1d0439e87390e6a1cc439687290e4a1c8438e87190e2a1c4438687090e0a1c0437e86f90dea1bc437686e90dca1b8436e86d90daa1b4436686c90d8a1b0435e86b90d6a1ac435686a90d4a1a8434e86990d2a1a4434686890d0a1a0433e86790cea19c) else (if page < 57 then 0x443a887110da21a4432886110ba216442a8851109a2124422883d107220d4418882d10522094410881d10322054408880d1012201440087fd0ff21fd43f887ed0fd21f943f087dd0fb21f543e887cd0f921f143e087bd0f721ed43d887ad0f521e943d0879d0f321e543c8878d0f121e143c0877d0ef21dd else 0x44ba897112da25a44b2896112ba25644aa8951129a25244a28941127a24e449a8931125a24a44928921123a246448a8911121a2424482890111fa23e447a88f111da23a447288e111ba236446a88d1119a232446288c1117a22e445a88b1115a22a445288a1113a226444a8891111a2224442888110fa21e)) else (if page < 60 then (if page < 59 then 0x453e8a7914ea29c45368a6914ca298452e8a5914aa29345248a45148228f451c8a35146228b45148a251442287450c8a15142228345048a0113fa27e44fa89f113da27a44f289e113ba27644ea89d1139a27244e289c1137a26e44da89b1135a26a44d289a1133a26644ca8991131a26244c2898112fa25e else 0x45c68b89170a2e045be8b7916ea2dc45b68b6916ca2d845ae8b5516922d145a08b3d16722cd45988b2d16522c945908b1d16322c545888b0d16122c145808afd15f22bd45788aed15d22b945708add15b22b545688acd15922b145608abd15722ad45588aad15522a945508a99152a2a445468a89150a2a0) else (if page < 61 then 0x46468c89190a320463e8c7918ea31c46368c6918ca318462e8c5918aa31446268c49188a310461e8c39186a30c46168c29184a308460e8c19182a30446068c09180a30045fe8bf917ea2fc45f68be917ca2f845ee8bd917aa2f445e68bc9178a2f045de8bb9176a2ec45d68ba9174a2e845ce8b99172a2e4 else (if page < 62 then 0x46c68d891b0a36046be8d791aea35c46b68d691aca35846ae8d591aaa35446a68d491a8a350469e8d391a6a34c46968d291a4a348468e8d191a2a34446868d091a0a340467e8cf919ea33c46768ce919ca338466e8cd919aa33446668cc9198a330465e8cb9196a32c46568ca9194a328464e8c99192a324 else 0x474a8e911d1a3a247428e811cfa39e473a8e711cda39a47328e611cba396472a8e511c9a39247228e411c7a38e471a8e311c5a38a47128e1d1c3238547088e0d1c1238147008df91bea37c46f68de91bca37846ee8dd91baa37446e68dc91b8a37046de8db91b6a36c46d68da91b4a36846ce8d991b2a364)))) else (if page < 67 then (if page < 65 then (if page < 64 then 0x47ca8f911f1a3e247c28f811efa3de47ba8f711eda3da47b28f611eba3d647aa8f511e9a3d247a28f411e7a3ce479a8f311e5a3ca47928f211e3a3c6478a8f111e1a3c247828f011dfa3be477a8ef11dda3ba47728ee11dba3b6476a8ed11d9a3b247628ec11d7a3ae475a8eb11d5a3aa47528ea11d3a3a6 else 0x484e9099212a42448469089210a420483e907920ea41c4836906920ca418482e905920aa41448269049208a410481e9039206a40c48129021203a406480a9011201a402480290011ffa3fe47fa8ff11fda3fa47f28fe11fba3f647ea8fd11f9a3f247e28fc11f7a3ee47da8fb11f5a3ea47d28fa11f3a3e6) else (if page < 66 then 0x48da91b1235a46a48d291a1233a46648ca9191231a46248c2918122fa45e48ba917122d245948ae915922aa45148a0913d227244d4898912d22524494890911d223244548869109220a440487e90f921ea43c487690e921ca438486e90d921aa434486690c9218a430485e90b9216a42c485690a9214a428 else 0x608cae9d824a90d497c92ed25ca4b6496a92c9258a4ae495a92ad25524a94950929d25324a549489289250a4a0493c927524da49a4932926124ba49449269249248a490491e9231245a4894910921d24324854908920d2412481490091fd23f247d48f691e923ca47848ee91d923aa47448e691c9238a470)) else (if page < 69 then (if page < 68 then 0x5838bac1754af2751709e1d3b9254a5b02ae9565aa9fa566a98816bba5495caeaf312a32ec55510bb114972c2a57ce9561769a9c05cf0b86575aac5a526a98ad3c32b3655d89ce15f7b03c6034b8c178e2b765a6e9e093cd2b1359d6b559727adda601cbc4130426b15f5cad7971fa8f65c9abf11485a804 else 0x5162aed145dab834c5ebba92c1a9865e22b6e55d42f8351049b1d3f1254c582294e931f2e8550baaf79823a78b4c28afc148aa8b450209df97452d865d349a6179926995e7e9f156e8259a5a24afe5302a95e5abebc952eb301757d2bd1d65e294d4ff0bd8d8032ca85016952d7542b974ff8c0bd2a42c9d) else (if page < 70 then 0x5878abc1604acdc4bceb4a95b2a9d05c8896cd6452d20562a9b3948e2dc6517c9c0d61b2dea4c7ea129725a85e521ca2e93aa2dd94e749e014ed267e5cacb59d385aeab5a4cb9154262c316028a549634280151c6b1653cda5b44e64b2995b728fa5afaba01621ad384af2b469470a77b51b0be89571ad0f else (if page < 71 then 0x5152af0d66eadf44e92b129724ac3e57d4a4294c5281e522c9e55468a6715ca8960571dae5b4ac6a4f576529044b60987146da7a05ff89fed599277657e29f0d3f32bae4d40afa179027685222ad556f8af825dc8b45d421aef458969f1d7b9a86b58c69d057be2c5f5672ac5957bab1a55bca615578a9dd else 0x26034eaea78943faaf659daa699444a66852ce96797cc2f574e42b08d3af2cc64e34b7c14b82d32)))))))
  (v >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := outDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet) i)
noncomputable def outRhs (i : Nat) : Nat :=
  let r := outRef i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r)
  else if r<9511 then prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet) (r-5054)) else get4 s27 (r-9511)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg1 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg2 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg3 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg4 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg5 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg6 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg7 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg8 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg9 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg10 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg11 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg12 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg13 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg14 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg15 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg16 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg17 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg18 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg19 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg20 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg21 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg22 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg23 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg24 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg25 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg26 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg27 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg28 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg29 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg30 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg31 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg32 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg33 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg34 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg35 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg36 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg37 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg38 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg39 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg40 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg41 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg42 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg43 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg44 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg45 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg46 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg47 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg48 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg49 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg50 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg51 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg52 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg53 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg54 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg55 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg56 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg57 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg58 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg59 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg60 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg61 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg62 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg63 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg65 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg66 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg67 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg68 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg69 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg70 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg71 : ∀ i : Fin 21, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outEq (i : Nat) (hi : i<4565) : wantedMask i=outRhs i := by
  by_cases he0_36 : i<2304
  · by_cases he0_18 : i<1152
    · by_cases he0_9 : i<576
      · by_cases he0_4 : i<256
        · by_cases he0_2 : i<128
          · by_cases he0_1 : i<64
            · have h := outPg0 ⟨i-0,by omega⟩
              rw [show 0+(i-0)=i by omega] at h
              exact h
            · have h := outPg1 ⟨i-64,by omega⟩
              rw [show 64+(i-64)=i by omega] at h
              exact h
          · by_cases he2_3 : i<192
            · have h := outPg2 ⟨i-128,by omega⟩
              rw [show 128+(i-128)=i by omega] at h
              exact h
            · have h := outPg3 ⟨i-192,by omega⟩
              rw [show 192+(i-192)=i by omega] at h
              exact h
        · by_cases he4_6 : i<384
          · by_cases he4_5 : i<320
            · have h := outPg4 ⟨i-256,by omega⟩
              rw [show 256+(i-256)=i by omega] at h
              exact h
            · have h := outPg5 ⟨i-320,by omega⟩
              rw [show 320+(i-320)=i by omega] at h
              exact h
          · by_cases he6_7 : i<448
            · have h := outPg6 ⟨i-384,by omega⟩
              rw [show 384+(i-384)=i by omega] at h
              exact h
            · by_cases he7_8 : i<512
              · have h := outPg7 ⟨i-448,by omega⟩
                rw [show 448+(i-448)=i by omega] at h
                exact h
              · have h := outPg8 ⟨i-512,by omega⟩
                rw [show 512+(i-512)=i by omega] at h
                exact h
      · by_cases he9_13 : i<832
        · by_cases he9_11 : i<704
          · by_cases he9_10 : i<640
            · have h := outPg9 ⟨i-576,by omega⟩
              rw [show 576+(i-576)=i by omega] at h
              exact h
            · have h := outPg10 ⟨i-640,by omega⟩
              rw [show 640+(i-640)=i by omega] at h
              exact h
          · by_cases he11_12 : i<768
            · have h := outPg11 ⟨i-704,by omega⟩
              rw [show 704+(i-704)=i by omega] at h
              exact h
            · have h := outPg12 ⟨i-768,by omega⟩
              rw [show 768+(i-768)=i by omega] at h
              exact h
        · by_cases he13_15 : i<960
          · by_cases he13_14 : i<896
            · have h := outPg13 ⟨i-832,by omega⟩
              rw [show 832+(i-832)=i by omega] at h
              exact h
            · have h := outPg14 ⟨i-896,by omega⟩
              rw [show 896+(i-896)=i by omega] at h
              exact h
          · by_cases he15_16 : i<1024
            · have h := outPg15 ⟨i-960,by omega⟩
              rw [show 960+(i-960)=i by omega] at h
              exact h
            · by_cases he16_17 : i<1088
              · have h := outPg16 ⟨i-1024,by omega⟩
                rw [show 1024+(i-1024)=i by omega] at h
                exact h
              · have h := outPg17 ⟨i-1088,by omega⟩
                rw [show 1088+(i-1088)=i by omega] at h
                exact h
    · by_cases he18_27 : i<1728
      · by_cases he18_22 : i<1408
        · by_cases he18_20 : i<1280
          · by_cases he18_19 : i<1216
            · have h := outPg18 ⟨i-1152,by omega⟩
              rw [show 1152+(i-1152)=i by omega] at h
              exact h
            · have h := outPg19 ⟨i-1216,by omega⟩
              rw [show 1216+(i-1216)=i by omega] at h
              exact h
          · by_cases he20_21 : i<1344
            · have h := outPg20 ⟨i-1280,by omega⟩
              rw [show 1280+(i-1280)=i by omega] at h
              exact h
            · have h := outPg21 ⟨i-1344,by omega⟩
              rw [show 1344+(i-1344)=i by omega] at h
              exact h
        · by_cases he22_24 : i<1536
          · by_cases he22_23 : i<1472
            · have h := outPg22 ⟨i-1408,by omega⟩
              rw [show 1408+(i-1408)=i by omega] at h
              exact h
            · have h := outPg23 ⟨i-1472,by omega⟩
              rw [show 1472+(i-1472)=i by omega] at h
              exact h
          · by_cases he24_25 : i<1600
            · have h := outPg24 ⟨i-1536,by omega⟩
              rw [show 1536+(i-1536)=i by omega] at h
              exact h
            · by_cases he25_26 : i<1664
              · have h := outPg25 ⟨i-1600,by omega⟩
                rw [show 1600+(i-1600)=i by omega] at h
                exact h
              · have h := outPg26 ⟨i-1664,by omega⟩
                rw [show 1664+(i-1664)=i by omega] at h
                exact h
      · by_cases he27_31 : i<1984
        · by_cases he27_29 : i<1856
          · by_cases he27_28 : i<1792
            · have h := outPg27 ⟨i-1728,by omega⟩
              rw [show 1728+(i-1728)=i by omega] at h
              exact h
            · have h := outPg28 ⟨i-1792,by omega⟩
              rw [show 1792+(i-1792)=i by omega] at h
              exact h
          · by_cases he29_30 : i<1920
            · have h := outPg29 ⟨i-1856,by omega⟩
              rw [show 1856+(i-1856)=i by omega] at h
              exact h
            · have h := outPg30 ⟨i-1920,by omega⟩
              rw [show 1920+(i-1920)=i by omega] at h
              exact h
        · by_cases he31_33 : i<2112
          · by_cases he31_32 : i<2048
            · have h := outPg31 ⟨i-1984,by omega⟩
              rw [show 1984+(i-1984)=i by omega] at h
              exact h
            · have h := outPg32 ⟨i-2048,by omega⟩
              rw [show 2048+(i-2048)=i by omega] at h
              exact h
          · by_cases he33_34 : i<2176
            · have h := outPg33 ⟨i-2112,by omega⟩
              rw [show 2112+(i-2112)=i by omega] at h
              exact h
            · by_cases he34_35 : i<2240
              · have h := outPg34 ⟨i-2176,by omega⟩
                rw [show 2176+(i-2176)=i by omega] at h
                exact h
              · have h := outPg35 ⟨i-2240,by omega⟩
                rw [show 2240+(i-2240)=i by omega] at h
                exact h
  · by_cases he36_54 : i<3456
    · by_cases he36_45 : i<2880
      · by_cases he36_40 : i<2560
        · by_cases he36_38 : i<2432
          · by_cases he36_37 : i<2368
            · have h := outPg36 ⟨i-2304,by omega⟩
              rw [show 2304+(i-2304)=i by omega] at h
              exact h
            · have h := outPg37 ⟨i-2368,by omega⟩
              rw [show 2368+(i-2368)=i by omega] at h
              exact h
          · by_cases he38_39 : i<2496
            · have h := outPg38 ⟨i-2432,by omega⟩
              rw [show 2432+(i-2432)=i by omega] at h
              exact h
            · have h := outPg39 ⟨i-2496,by omega⟩
              rw [show 2496+(i-2496)=i by omega] at h
              exact h
        · by_cases he40_42 : i<2688
          · by_cases he40_41 : i<2624
            · have h := outPg40 ⟨i-2560,by omega⟩
              rw [show 2560+(i-2560)=i by omega] at h
              exact h
            · have h := outPg41 ⟨i-2624,by omega⟩
              rw [show 2624+(i-2624)=i by omega] at h
              exact h
          · by_cases he42_43 : i<2752
            · have h := outPg42 ⟨i-2688,by omega⟩
              rw [show 2688+(i-2688)=i by omega] at h
              exact h
            · by_cases he43_44 : i<2816
              · have h := outPg43 ⟨i-2752,by omega⟩
                rw [show 2752+(i-2752)=i by omega] at h
                exact h
              · have h := outPg44 ⟨i-2816,by omega⟩
                rw [show 2816+(i-2816)=i by omega] at h
                exact h
      · by_cases he45_49 : i<3136
        · by_cases he45_47 : i<3008
          · by_cases he45_46 : i<2944
            · have h := outPg45 ⟨i-2880,by omega⟩
              rw [show 2880+(i-2880)=i by omega] at h
              exact h
            · have h := outPg46 ⟨i-2944,by omega⟩
              rw [show 2944+(i-2944)=i by omega] at h
              exact h
          · by_cases he47_48 : i<3072
            · have h := outPg47 ⟨i-3008,by omega⟩
              rw [show 3008+(i-3008)=i by omega] at h
              exact h
            · have h := outPg48 ⟨i-3072,by omega⟩
              rw [show 3072+(i-3072)=i by omega] at h
              exact h
        · by_cases he49_51 : i<3264
          · by_cases he49_50 : i<3200
            · have h := outPg49 ⟨i-3136,by omega⟩
              rw [show 3136+(i-3136)=i by omega] at h
              exact h
            · have h := outPg50 ⟨i-3200,by omega⟩
              rw [show 3200+(i-3200)=i by omega] at h
              exact h
          · by_cases he51_52 : i<3328
            · have h := outPg51 ⟨i-3264,by omega⟩
              rw [show 3264+(i-3264)=i by omega] at h
              exact h
            · by_cases he52_53 : i<3392
              · have h := outPg52 ⟨i-3328,by omega⟩
                rw [show 3328+(i-3328)=i by omega] at h
                exact h
              · have h := outPg53 ⟨i-3392,by omega⟩
                rw [show 3392+(i-3392)=i by omega] at h
                exact h
    · by_cases he54_63 : i<4032
      · by_cases he54_58 : i<3712
        · by_cases he54_56 : i<3584
          · by_cases he54_55 : i<3520
            · have h := outPg54 ⟨i-3456,by omega⟩
              rw [show 3456+(i-3456)=i by omega] at h
              exact h
            · have h := outPg55 ⟨i-3520,by omega⟩
              rw [show 3520+(i-3520)=i by omega] at h
              exact h
          · by_cases he56_57 : i<3648
            · have h := outPg56 ⟨i-3584,by omega⟩
              rw [show 3584+(i-3584)=i by omega] at h
              exact h
            · have h := outPg57 ⟨i-3648,by omega⟩
              rw [show 3648+(i-3648)=i by omega] at h
              exact h
        · by_cases he58_60 : i<3840
          · by_cases he58_59 : i<3776
            · have h := outPg58 ⟨i-3712,by omega⟩
              rw [show 3712+(i-3712)=i by omega] at h
              exact h
            · have h := outPg59 ⟨i-3776,by omega⟩
              rw [show 3776+(i-3776)=i by omega] at h
              exact h
          · by_cases he60_61 : i<3904
            · have h := outPg60 ⟨i-3840,by omega⟩
              rw [show 3840+(i-3840)=i by omega] at h
              exact h
            · by_cases he61_62 : i<3968
              · have h := outPg61 ⟨i-3904,by omega⟩
                rw [show 3904+(i-3904)=i by omega] at h
                exact h
              · have h := outPg62 ⟨i-3968,by omega⟩
                rw [show 3968+(i-3968)=i by omega] at h
                exact h
      · by_cases he63_67 : i<4288
        · by_cases he63_65 : i<4160
          · by_cases he63_64 : i<4096
            · have h := outPg63 ⟨i-4032,by omega⟩
              rw [show 4032+(i-4032)=i by omega] at h
              exact h
            · have h := outPg64 ⟨i-4096,by omega⟩
              rw [show 4096+(i-4096)=i by omega] at h
              exact h
          · by_cases he65_66 : i<4224
            · have h := outPg65 ⟨i-4160,by omega⟩
              rw [show 4160+(i-4160)=i by omega] at h
              exact h
            · have h := outPg66 ⟨i-4224,by omega⟩
              rw [show 4224+(i-4224)=i by omega] at h
              exact h
        · by_cases he67_69 : i<4416
          · by_cases he67_68 : i<4352
            · have h := outPg67 ⟨i-4288,by omega⟩
              rw [show 4288+(i-4288)=i by omega] at h
              exact h
            · have h := outPg68 ⟨i-4352,by omega⟩
              rw [show 4352+(i-4352)=i by omega] at h
              exact h
          · by_cases he69_70 : i<4480
            · have h := outPg69 ⟨i-4416,by omega⟩
              rw [show 4416+(i-4416)=i by omega] at h
              exact h
            · by_cases he70_71 : i<4544
              · have h := outPg70 ⟨i-4480,by omega⟩
                rw [show 4480+(i-4480)=i by omega] at h
                exact h
              · have h := outPg71 ⟨i-4544,by omega⟩
                rw [show 4544+(i-4544)=i by omega] at h
                exact h

end CollectiveLeaf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  unfold OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2
  intro f
  dsimp only
  intro hr hi
  have h := CollectiveLeaf.allReplay (CollectiveLeaf.seedInit f hr hi)
  intro i hiOut
  change ReplayFast.Sat f (CollectiveLeaf.wantedMask i)
  rw [CollectiveLeaf.outEq i hiOut]
  unfold CollectiveLeaf.outRhs
  split
  · exact hr _ (by assumption)
  split
  · exact hi _ (by omega)
  exact h _
