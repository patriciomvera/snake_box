import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
def prevDec (w : Nat) : Nat := (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
def refAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 29 then (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then 0x2880a1026809502500930248091024008d022c08a0224087021808101ec07a01c407001b806d01b006a019c064018c0620184060017c05e017405a01640560154054013004a012004701180450110043010804000fc03e00f403c00ec03000b802b0094024006c01a00640180058014 else (if page < 2 then 0x4e413804dc13604d413404cc13204c413004bc12e04b412c04a41270494124048811f0468115044010d042c10a04241080414104040c10104000f103bc0eb03a00e703980dc036c0da03640d8035c0d603540d403480d103400cf03380cc032c0c802d80b202c40af02b80a702940a4 else 0x7341cc072c1ca07241c707181c507101c307081c107001bf06f81b706d81b406ac1aa06981a506901a306681990660197065819506501930648191063818d063018b0620184060c18105b816c05ac164058c161057c15e055c14d052c14a05141430508141050013f04f413c04ec13a)) else (if page < 5 then (if page < 4 then 0x9682590960253094824e08f423b08e823908e023708d423308c822f087c21c086c2190860211084020e083420c082c20a0820206080c202080420007fc1fe07f41fc07ec1fa07e41f807dc1f607d41f407cc1f207c41f007bc1ed07b01eb07a81e4078c1e207801dc076c1d9075c1ce else 0xb342cc0b2c2ca0b242c80b1c2c60b142c40b002bf0af02b90ae02b60ad42b40acc2b20ac42b00abc2ae0ab42ac0aac2aa0aa42a80a9c2a60a942a40a8c2a20a8029f0a7829d0a602970a1c2860a0c27909dc27009bc26e09b426c09ac26a09a42680994264098c262098025f097825b) else (if page < 6 then 0xddc3760dd43730dc836e0db036b0da83620d783500d3c34e0d343400cf833d0cd43330cc83310ca03270c983250c903160c503130c183050c103030c083010c002fe0bf42fc0bec2fa0be42f80bdc2f50bb82ed0bb02ea0ba42e70b8c2df0b782d80b5c2d60b542d30b482d10b402ce else 0x108041e107441c106c416103040b102840910203fc0fec3fa0fe43f80fdc3f60fd43f40fcc3f00fa83e90f803d70f403cf0f383cd0f303cb0f203c70f043c00ef83bd0ee43b80edc3b60ed43b30ec83b10ec03ac0eac3aa0e7839d0e6c39a0e643980e5038a0e243880e1c3860de4378))) else (if page < 10 then (if page < 8 then 0x128c4a1128049b12684961250493123848d122c48a1224488120c47e11f447c11ec47a11e447811d847411cc47211c046b119c464118c4611178458114444f113844d113044b112844911204461114443110844010f843c10ec43a10e443810dc43610d443410cc43210bc42d10b042b else (if page < 9 then 0x14a8528148c5221484520147c51e147451c146c5191460517145851514505131448511144050f143850d143050b142850914205071418505141050013e84ee13b44ec13ac4ea13a44e8139c4e613904e213344cb13044c012fc4be12f44bc12ec4ba12e44b812d44b412c84ac12a84a7 else 0x16b45ac16a85a916a05a0167c59e16585951650590163c58516105831608581160057f15f857d15f057915e057715d857515cc56d15b056b15a856915a0567159856515905631588561158055f157855d1548551154054e153454a151854014fc53e14f453c14ec53a14e453814dc52f)) else (if page < 12 then (if page < 11 then 0x1924648191463e18cc63218c463018bc62e18b462a18a4628189c6251888621188061a1854614183460c180460017fc5fe17f45fc17ec5fa17e45f817dc5f517d05f317c85ee17b45ea17a45e4178c5de17745d5174c5d217445c817145c317085c116fc5bb16d85b516d05b316c85b1 else 0x1aec6ba1ae46b81adc6b61ad46b41acc6b21ac46ab1aa86a81a9c6a41a686991a586951a506921a4468e1a246841a0c6811a0067c19d867519d067319c866e19b066b19a06671994664198c662198465f197865d197065b19686591960657195865519506531948651193464c192c64a) else (if page < 13 then 0x1d0c7421d0073f1cf47381ccc7311ca47281c9c7261c947241c8c7221c847201c7c71e1c7471c1c6c71a1c647181c5c7161c547141c4c7121c447101c3070b1c287091c207071c046ff1bd86f41bc86f11bc06ef1bb86ed1b9c6e61b946e41b846d41b306c81b1c6c01afc6be1af46bc else 0x1f607d71f587d41f4c7d21f447d01f3c7ce1f347cc1f2c7ca1f247c81f1c7c61f147c41f0c7c11ef47bc1eec7ba1ee47b61ecc7ae1eb47a61e787971e587951e507931e487911e4078f1e3878c1e2c7891e207851e107831e087811dfc7791ddc7761d9475f1d787541d4474c1d28747)))) else (if page < 21 then (if page < 17 then (if page < 15 then 0x2158854214c852214485021288492120847211884520e483720d883520d082b20a882920a0827209882520908232088821207c81e2028809201c806201480220047fd1fec7fa1fe47f81fdc7f61fd47f41fc87f11fc07ef1fb87ed1fb07eb1fa87e61f947e31f887dd1f707db1f687d9 else (if page < 16 then 0x23b48ec23ac8ea23a08e723948e4238c8e223808db23688d923608d723588d523508d323488d0233c8ce23348cc232c8c022ec8b622b48ac22ac8aa22a48a8226889922608952248891223c88d223088b222888922208872218885220c882220487521d087321c887121c086f217c857 else 0x25ec97925cc97225c497025bc96e25b496c25ac96a2598964257895d257095b256895925609572558955254c952254094f253894d250894024f893d24e092f24b892d24b092b24a891c246c91a2464918245c914244c90d242c90324008fb23e88f923e08f623d08f323c48f023bc8ee)) else (if page < 19 then (if page < 18 then 0x2858a122844a10283ca0e2834a0c2828a09281ca0628009f927cc9f027b89ed27b09eb278c9e227809df27789dd27709db27689d927609d627549d427409cd27249c8271c9ba26e09b626d49b026b49ab26a89a5268099f267899d267099b2668998265c99626549932618983260497c else 0x29cca7229c4a7029bca6e29b4a6c29aca6a29a4a68299ca662990a632988a612980a5f2978a5c296ca5a2964a582950a532948a512940a4f2938a4d2930a4a2924a462914a432908a412900a3f28f4a3c28eca3a28e4a3828dca3628d4a3328c8a3128c0a2f28b8a2928a0a272884a1b) else (if page < 20 then 0x33a4ce63390ce13378cdb3364cd63350ccf32acca5328cb302cacb222c84b1c2c6cb1a2c54b132c40b0e2c2cb092c14b032bfcafd2be0af62bccaf12b30ac52b0cabd2aeca8f2a38a8d2a30a8b2a28a892a1ca862a14a842a0ca822a04a8029fca7e29f4a7b29e8a7929e0a7729d8a74 else 0x3cbcf2e3cb4f2a3ca0f253c8cf203c78f193c58f143be0ef33bc8ef13bb8eec3b9cedf3b70eda3b5ced53738dcd3730dcb3720dc63714dc036ecdb63698da135ccd7235b8d653590d63357cd5e3574d59355cd543548d4f3534d473510d4234fcd3d34e8d38344ccf533c0cef33b8ceb))) else (if page < 25 then (if page < 23 then (if page < 22 then 0x417d04e412904941210454111043410903f40f903d40f103b40e103740d9027406101440490114010ff73fd8ff53fd0ff03fbcfee3facfe93f3cfca3f24fc83f0cfbe3e8cf9e3e74f9c3e60f963e40f8c3df8f6f3db8f6a3da4f683d8cf613d74f5b3d58f533d44f433d08f3e3cd0f33 else 0x4a4528f4a0d28149fd27249c126e498525f4975251493d24d4919241490123f48e123748d921f487521c483d20d482d1ff47f11fa47d91ec47ad1dd476d1cf47391c347091b546cd1a6468d1a0465918845e917945d516b45a915c456914e452d14944bd12344590ab429d0a542850a0) else (if page < 24 then 0x500940150013fd4fe93f84fd53f44fc93f14fc13ef4fb93ed4fb13a84e9139d4e5d3914e2137b4dbd3634d713534d393434d0933f4cd53334cc13254c8d31d4c713124c413054c0d2ff4bd52f44bcd2ef4b8d2e14b7d2d24b412ce4b092c04af92b94ac12ae4ab12a74a852a04a7d293 else 0x513944b5129447511944551114435109441510143f50f943d50f143b50e943950e143750d543450c943150b942d50b142b50a942950a1427509942550914235089421507d41e507141b50694195061417505941550514135049411503d40e503540c502d409502140750194055011403)) else (if page < 27 then (if page < 26 then 0x52994a552914a3528149d526d49952514935249491524148f5239489522148752194835209481520147a51e547851dd47651d547451cd47251c547051bd46e51b546c51ad46a51a5468519d46651914635189461518145f517945d517145b5165458515d45651554535149451514144f else 0x5461513544150f543550c542550154014fc53ed4f953d54f453cd4ed53b14e953994e0536d4d753594d553514d353494d153414ce53354cc532d4ca53254c8531d4c653154c4530d4c253054c052fd4be52f54bc52ed4ba52e54b852dd4b652cd4b152b94ad52b14ab52a94a952a14a7) else (if page < 28 then 0x57b95e857955e457795d5574d5ce57295c857155c456fd5b856dd5b156c15af56b55ac56a55a2568159b5661591563d58e55fd57b55e557655cd57255ad56a55a5568559d565558555d556554c552d5495519542550554054fd53e54f153954dd53354c152b548d521548151d546d519 else 0x5a116825a0568059fd67e59f567c59ed67959d167359c567059b966d59b1669599d664598d661597d65d596d65a595d65359396465915644590d642590563d58f163958e163758cd62d58a962758996255891622588161e58656185859611584160f583960c5825608580d60257e15ef))))) else (if page < 44 then (if page < 36 then (if page < 32 then (if page < 30 then 0x5c857205c7d71d5c6d71a5c657185c5d7165c557125c3170b5c257075c197025c056ff5bf56fa5be56f75bd96f55bd16f15bc16ee5bb56e85b9d6e55b856de5b716ca5b216c55af96bd5ae96b95ae16b15abd6a95a996a25a8169f5a7969d5a7169b5a656945a4d6915a3d68d5a25688 else (if page < 31 then 0x5f5d7cb5f297c85f0d7c15ef57bc5ed57b35ec97b15ec17af5ea97a15e717915e3978c5e297895e217865e117815e0177c5ded7775dd97715dc176f5db976d5dad76a5da57675d957645d8d7615d8175f5d7575a5d657565d4174d5d257465d0573d5ce57365cd572b5ca97295ca1724 else 0x625189262298876219883620187d61e587861bd86e61b186a619d860617d85d61718576155852614584f6131847610983e60f183860dd83060b582c60a9828609d820607981c60618176055812604180b60258076019805600d8005ff57fc5fdd7f55fb97ec5f957e05f797dd5f717d9)) else (if page < 34 then (if page < 33 then 0x6599965658d962658595f657195a6565952653d94d6525946650193f64e993664cd93164959236485920647d91c646991764559136449911644190963e98f463cd8ee63a18e163818df63798dc635d8d563518d1632d8c763198c563118c263058b062bd8aa629d8a662918a2627d89b else 0x68dda3468c1a2f68b1a2b689da23687da1e686da196861a176851a126839a0d6831a0a6821a0667e99f867c99f167b99ec67959e467859d867559cd67319cb67219c667099bf66f99bb66e59b866c99a0667999b66659966639985661198165fd97c65e997765d997365c596f65b596a) else (if page < 35 then 0x6bc1aef6bb1aeb6b95ae16b59ad36b41ace6b31ac86b1dac66b0dac06af9abd6af1ab86addab56ac1aaf6ab9aad6a99aa26a71a9b6a65a976a55a946a4da926a45a906a39a896a1da846a0da7d69d5a7369c9a6d6995a5d6965a576951a516941a4f6935a48690da416901a3e68eda39 else 0x6f8dbdd6f65bd46f41bc86f15bc36ef5bbc6ee5bb56ed1bb16ebdbae6ea1ba66e8db9e6e5db966e39b846de1b766dc1b696d9db5c6d6db536d41b4c6d2db456d05b3f6cbdb2e6c9db256c91b236c7db1c6c4db116c39b0c6c21b066c15b036c09b016c01aff6bf9afa6bd9af56bd1af2))) else (if page < 40 then (if page < 38 then (if page < 37 then 0x7211c817201c7f71e1c7071b1c6b71a9c687195c61717dc5e716dc59715dc537149c517125c487119c457111c417101c3d70edc3a70e1c3770d9c3570c5c2b70a9c257089c207079c1c7059c147045c107035c0a7015c04700dc016ff9bfb6fe9bf66fc5bf06fb9bed6fb1beb6f99be5 else 0x75d5d7075bdd667595d5f7575d5c7565d557549d4d752dd497521d477515d427505d4074f1d3b74e5d3874ddd3574d1d3274a5d257485d167455d127445d05740dd0073f1cfb73e9cf273b5ceb7359cd5733dccd7329cc472edcb172c1ca67291ca07275c977259c927245c887219c85) else (if page < 39 then 0x7929e487919e45790de3878c1e2c7899e25788de177855e107829e077811e0077f1dfa77addea77a1de77799de4776ddd6774ddce7721dc67711dc076f9dbd76dddb576cddae76b1dab76a9da87691da37689d9e7669d947645d907631d8b7629d877605d8075fdd7d75f1d7875ddd76 else 0x7b49ecf7b39ecc7b21ec77b05ebc7ae9eb67acdeb27ac5eb07abdea97aa1ea67a95ea47a8dea27a7de9d7a71e9b7a69e987a5de967a55e937a3de8b7a0de7c79e5e7879dde7679cde7179bde6e79b5e6b79a9e69799de637989e607971e5b7969e597961e57794de50793de4e7935e4b)) else (if page < 42 then (if page < 41 then 0x7de5f767dd1f737dc9f717dbdf667d7df5d7d71f597d5df567d55f527d41f4d7d25f467d0df417cfdf3e7cf5f357cc9f2e7c89f207c7df1c7c6df197c5df167c51f107c39f0d7c31f0b7c09f017c01eff7be5ef87bd5eef7bb9eec7badee97ba1ee77b99ee57b7dedd7b6ded97b5ded5 else 0x8096023808a021808201d807201980620108032007801a0018001ffe7ff5ffb7fe9ff97fe1ff17fc1fef7fb9fed7fadfea7fa5fe07f6dfd87f35fcc7f2dfca7f11fc27f05fbe7ef5fb77ed5fb47ecdfb27eb1faa7e95fa37e85f9d7e6df9a7e65f977e59f947e45f8f7e19f837df5f7b) else (if page < 43 then 0x83ea0f883da0f383c20ee83a60e583920dc836a0d883520d383420cf833a0c683060c082fa0bc82e20b682c20ab828e0a2827a09c8262095820607f81fa07d81f207b81e607781da07581d207081b206a81a20598162050813a04c812e047811a045810e03d80e603880c602f809e026 else 0x87b21e887921e2875e1d6872e1c887161b886ce1a5868619d866a1998662194864218c862e188861e18385fe17885da17485ce1648586160854e14e8526148850e13d84e213784d213184b21268496122848211e846e11a8462117844a10f843610c842e109842210384020fd83f20fb)))) else (if page < 51 then (if page < 47 then (if page < 45 then 0x8b362ca8b262c48b0a2c18afa2bb8aea2b98ada2b58ac22af8aba2ac8aae2a78a9a2a28a8229e8a7629a8a662988a562948a2e2878a1a2848a0e28189fa27889da27289c626e89a225e8936249891e24688ea23488be22a889e224886a212884220a87ea1f887da1f587c61f087be1ed else (if page < 46 then 0x8f163bc8ed63b18eb63ac8ea63a88e8a39d8e6a38d8e323878e163838e0637f8df237b8de23718db636c8d8235c8d623578d4634c8d1a33d8ce23358cc63278c963248c8a3208c7e3158c3e30c8c2a3058bfa2fd8be22f58bb22e88b9e2e58b862e08b7e2de8b722db8b6a2d78b562d2 else 0x93c24ee93ae4ea93964e493764db93664d5934a4cd932e4ca93224bb92e64b692ca4b192b24a9927e49b92664969252492923648c9222487921648291f247391c246e91a6467917a455914e44790ee43890d643390ba429909a410902e4099022407901a4038fce3ec8fae3e18f5e3d5)) else (if page < 49 then (if page < 48 then 0x97225c6970a5c196fe5b996be5aa96a65a89682599964e590961e586961658295fe57e95f657a95de57695ce57195c256e95a2567958e562958655a9566555954e552953a54d952e545950e53f94f253794da53494be52e94b252994a2511942e509941e50293fe4fe93f64fa93e24f7 else 0x9a0667e99f667c99e267799da67399c667099b666c99ae66a99a6663997665c9956651994264c99226459912643990664098fe63e98f663798da63498c662c9896622988261f98766199862612983e60e983660c982e60598125fc97de5f6979e5dd976e5da974a5d197425cf973a5c9) else (if page < 50 then 0x9bd66f19bc26ef9bba6ed9bae6e59b866e09b7e6de9b766dc9b6e6d99b626d79b5a6d49b426cf9b3a6ca9b1e6c39b0a6c19b026bd9af26ba9ae66b59ad26b09abe6ad9ab26ab9aaa6a99aa26a69a926a39a8669e9a726989a5e6969a566929a466909a3e68e9a3668c9a266849a0e682 else 0x9e567949e4a78e9e3678c9e2e7849e0677a9de67789dde7769dd67729dc676f9db676b9d8a7619d7a75d9d567529d467509d3e74e9d3674b9d2a7499d1e7469d167449d0e7419cee73a9ce27379cda7349cce7329cc27249c8e7219c8271b9c667189c5e7149c327099c1e7049c026f8))) else (if page < 55 then (if page < 53 then (if page < 52 then 0xa10e842a106840a0fe83da0f283ba0ea838a0da835a0ce832a0c6830a0b682ca0ae82aa0a2826a08681fa07a81ca062817a04e80fa02e80aa0267fe9fea7f59fb67eb9fa27e49f7e7dc9f5e7d69f4e7d29f427cf9f2e7ca9f267c89f067be9eea7b99ede7ab9eaa7a79e9a7a49e6a798 else 0xa3fa8fda3d28efa3b28e7a3968e3a37e8d8a3528cca3228bba2e68b7a2da8b5a2d28b3a2ca8b0a2be8aea2b68a9a29e8a5a2928a3a266898a25e895a24a88fa23a88ca22a889a222887a20287da1ee874a1ce870a1ba86ca192860a17e85da17285ba14a850a13a84ca126848a11a845) else (if page < 54 then 0xa60e982a5fa97ca5ee97aa5e6978a5d6974a5ca971a5ba96ca5a6967a58e962a57695ca56e95aa566958a55e956a556951a54294fa53a94da526946a516942a506940a4fe93ea4e2936a4d2933a4be92da4ae928a49a924a48a921a48291fa47a91ca46e91aa466914a43e90da43290b else 0xa8aaa29a89ea26a886a1da85aa15a852a13a836a09a7f69fba7ea9f9a7de9f5a7be9eea7ae9e9a7969dfa7729d9a75e9d6a7529cea7269c8a71e9c6a70a9bfa6f29bba6e29b7a6d69b4a6be9aea6b29aba6aa9a8a69e9a6a6969a4a68e9a2a68699ca66e992a64698ca62e987a616984)) else (if page < 57 then (if page < 56 then 0xab5aad3ab42accab26ac8ab1eac6ab12ac3ab0aac1aafeabeaaeeabaaae6ab7aabeaadaab2aa7aa96aa4aa8aa9faa72a9aaa66a97aa56a94aa4aa91aa36a8baa2aa89aa06a7fa9faa7da9f2a7ba9e6a78a9dea76a9caa6da9b2a69a992a4da92aa46a912a41a8faa3da8daa2fa8baa2d else 0xaeeebb9aee2bb6aed2bb1aebababae7ab9cae66b96ae56b92ae3ab8aae1eb86ae12b82ae02b7cadd6b72adbeb6badaab69ada2b5ead76b5aad5eb48ad1eb42ad02b3eaceeb36acd2b2facaeb29ac92b23ac82b16ac26b04ac0ab01abfeafbabceaf2abb2aeaaba6ae7ab8aae0ab6ead8) else (if page < 58 then 0xb162c57b15ac53b14ac51b13ac4db132c4bb12ac46b10ac41b0fec3eb0f6c3cb0eac37b0d6c33b0c6c2cb0aec2ab0a6c27b09ac21b082c1fb076c1cb06ac19b062c17b04ec11b03ec0eaff2bf1afc2beeafb6becafa6be6af96be0af7abddaf46bd0af3ebcdaf2ebcaaf1ebc3af02bbc else 0x2cdbb35acc1b2a6c8db1d6c74b1cec72b1c6c70b1bec6eb1b2c6ab1a6c61b182c5fb16ec59))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def rhs (i : Nat) : Nat :=
  let r := refAt i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r) else prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet) (r-5054))

noncomputable def seedValue (i : Nat) : Nat := rhs (if i<3733 then i else 0)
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
theorem inPg0 : ∀ i : Fin 64, refAt (0+i.val)<11484 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg1 : ∀ i : Fin 64, refAt (64+i.val)<11484 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg2 : ∀ i : Fin 64, refAt (128+i.val)<11484 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg3 : ∀ i : Fin 64, refAt (192+i.val)<11484 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg4 : ∀ i : Fin 64, refAt (256+i.val)<11484 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg5 : ∀ i : Fin 64, refAt (320+i.val)<11484 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg6 : ∀ i : Fin 64, refAt (384+i.val)<11484 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg7 : ∀ i : Fin 64, refAt (448+i.val)<11484 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg8 : ∀ i : Fin 64, refAt (512+i.val)<11484 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg9 : ∀ i : Fin 64, refAt (576+i.val)<11484 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg10 : ∀ i : Fin 64, refAt (640+i.val)<11484 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg11 : ∀ i : Fin 64, refAt (704+i.val)<11484 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg12 : ∀ i : Fin 64, refAt (768+i.val)<11484 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg13 : ∀ i : Fin 64, refAt (832+i.val)<11484 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg14 : ∀ i : Fin 64, refAt (896+i.val)<11484 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg15 : ∀ i : Fin 64, refAt (960+i.val)<11484 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg16 : ∀ i : Fin 64, refAt (1024+i.val)<11484 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg17 : ∀ i : Fin 64, refAt (1088+i.val)<11484 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg18 : ∀ i : Fin 64, refAt (1152+i.val)<11484 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg19 : ∀ i : Fin 64, refAt (1216+i.val)<11484 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg20 : ∀ i : Fin 64, refAt (1280+i.val)<11484 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg21 : ∀ i : Fin 64, refAt (1344+i.val)<11484 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg22 : ∀ i : Fin 64, refAt (1408+i.val)<11484 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg23 : ∀ i : Fin 64, refAt (1472+i.val)<11484 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg24 : ∀ i : Fin 64, refAt (1536+i.val)<11484 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg25 : ∀ i : Fin 64, refAt (1600+i.val)<11484 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg26 : ∀ i : Fin 64, refAt (1664+i.val)<11484 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg27 : ∀ i : Fin 64, refAt (1728+i.val)<11484 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg28 : ∀ i : Fin 64, refAt (1792+i.val)<11484 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg29 : ∀ i : Fin 64, refAt (1856+i.val)<11484 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg30 : ∀ i : Fin 64, refAt (1920+i.val)<11484 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg31 : ∀ i : Fin 64, refAt (1984+i.val)<11484 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg32 : ∀ i : Fin 64, refAt (2048+i.val)<11484 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg33 : ∀ i : Fin 64, refAt (2112+i.val)<11484 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg34 : ∀ i : Fin 64, refAt (2176+i.val)<11484 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg35 : ∀ i : Fin 64, refAt (2240+i.val)<11484 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg36 : ∀ i : Fin 64, refAt (2304+i.val)<11484 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg37 : ∀ i : Fin 64, refAt (2368+i.val)<11484 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg38 : ∀ i : Fin 64, refAt (2432+i.val)<11484 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg39 : ∀ i : Fin 64, refAt (2496+i.val)<11484 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg40 : ∀ i : Fin 64, refAt (2560+i.val)<11484 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg41 : ∀ i : Fin 64, refAt (2624+i.val)<11484 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg42 : ∀ i : Fin 64, refAt (2688+i.val)<11484 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg43 : ∀ i : Fin 64, refAt (2752+i.val)<11484 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg44 : ∀ i : Fin 64, refAt (2816+i.val)<11484 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg45 : ∀ i : Fin 64, refAt (2880+i.val)<11484 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg46 : ∀ i : Fin 64, refAt (2944+i.val)<11484 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg47 : ∀ i : Fin 64, refAt (3008+i.val)<11484 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg48 : ∀ i : Fin 64, refAt (3072+i.val)<11484 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg49 : ∀ i : Fin 64, refAt (3136+i.val)<11484 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg50 : ∀ i : Fin 64, refAt (3200+i.val)<11484 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg51 : ∀ i : Fin 64, refAt (3264+i.val)<11484 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg52 : ∀ i : Fin 64, refAt (3328+i.val)<11484 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg53 : ∀ i : Fin 64, refAt (3392+i.val)<11484 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg54 : ∀ i : Fin 64, refAt (3456+i.val)<11484 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg55 : ∀ i : Fin 64, refAt (3520+i.val)<11484 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg56 : ∀ i : Fin 64, refAt (3584+i.val)<11484 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg57 : ∀ i : Fin 64, refAt (3648+i.val)<11484 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg58 : ∀ i : Fin 21, refAt (3712+i.val)<11484 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inEq (i : Nat) (hi : i<3733) : refAt i<11484 := by
  by_cases he0_29 : i<1856
  · by_cases he0_14 : i<896
    · by_cases he0_7 : i<448
      · by_cases he0_3 : i<192
        · by_cases he0_1 : i<64
          · have h := inPg0 ⟨i-0,by omega⟩
            rw [show 0+(i-0)=i by omega] at h
            exact h
          · by_cases he1_2 : i<128
            · have h := inPg1 ⟨i-64,by omega⟩
              rw [show 64+(i-64)=i by omega] at h
              exact h
            · have h := inPg2 ⟨i-128,by omega⟩
              rw [show 128+(i-128)=i by omega] at h
              exact h
        · by_cases he3_5 : i<320
          · by_cases he3_4 : i<256
            · have h := inPg3 ⟨i-192,by omega⟩
              rw [show 192+(i-192)=i by omega] at h
              exact h
            · have h := inPg4 ⟨i-256,by omega⟩
              rw [show 256+(i-256)=i by omega] at h
              exact h
          · by_cases he5_6 : i<384
            · have h := inPg5 ⟨i-320,by omega⟩
              rw [show 320+(i-320)=i by omega] at h
              exact h
            · have h := inPg6 ⟨i-384,by omega⟩
              rw [show 384+(i-384)=i by omega] at h
              exact h
      · by_cases he7_10 : i<640
        · by_cases he7_8 : i<512
          · have h := inPg7 ⟨i-448,by omega⟩
            rw [show 448+(i-448)=i by omega] at h
            exact h
          · by_cases he8_9 : i<576
            · have h := inPg8 ⟨i-512,by omega⟩
              rw [show 512+(i-512)=i by omega] at h
              exact h
            · have h := inPg9 ⟨i-576,by omega⟩
              rw [show 576+(i-576)=i by omega] at h
              exact h
        · by_cases he10_12 : i<768
          · by_cases he10_11 : i<704
            · have h := inPg10 ⟨i-640,by omega⟩
              rw [show 640+(i-640)=i by omega] at h
              exact h
            · have h := inPg11 ⟨i-704,by omega⟩
              rw [show 704+(i-704)=i by omega] at h
              exact h
          · by_cases he12_13 : i<832
            · have h := inPg12 ⟨i-768,by omega⟩
              rw [show 768+(i-768)=i by omega] at h
              exact h
            · have h := inPg13 ⟨i-832,by omega⟩
              rw [show 832+(i-832)=i by omega] at h
              exact h
    · by_cases he14_21 : i<1344
      · by_cases he14_17 : i<1088
        · by_cases he14_15 : i<960
          · have h := inPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
          · by_cases he15_16 : i<1024
            · have h := inPg15 ⟨i-960,by omega⟩
              rw [show 960+(i-960)=i by omega] at h
              exact h
            · have h := inPg16 ⟨i-1024,by omega⟩
              rw [show 1024+(i-1024)=i by omega] at h
              exact h
        · by_cases he17_19 : i<1216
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
            · have h := inPg20 ⟨i-1280,by omega⟩
              rw [show 1280+(i-1280)=i by omega] at h
              exact h
      · by_cases he21_25 : i<1600
        · by_cases he21_23 : i<1472
          · by_cases he21_22 : i<1408
            · have h := inPg21 ⟨i-1344,by omega⟩
              rw [show 1344+(i-1344)=i by omega] at h
              exact h
            · have h := inPg22 ⟨i-1408,by omega⟩
              rw [show 1408+(i-1408)=i by omega] at h
              exact h
          · by_cases he23_24 : i<1536
            · have h := inPg23 ⟨i-1472,by omega⟩
              rw [show 1472+(i-1472)=i by omega] at h
              exact h
            · have h := inPg24 ⟨i-1536,by omega⟩
              rw [show 1536+(i-1536)=i by omega] at h
              exact h
        · by_cases he25_27 : i<1728
          · by_cases he25_26 : i<1664
            · have h := inPg25 ⟨i-1600,by omega⟩
              rw [show 1600+(i-1600)=i by omega] at h
              exact h
            · have h := inPg26 ⟨i-1664,by omega⟩
              rw [show 1664+(i-1664)=i by omega] at h
              exact h
          · by_cases he27_28 : i<1792
            · have h := inPg27 ⟨i-1728,by omega⟩
              rw [show 1728+(i-1728)=i by omega] at h
              exact h
            · have h := inPg28 ⟨i-1792,by omega⟩
              rw [show 1792+(i-1792)=i by omega] at h
              exact h
  · by_cases he29_44 : i<2816
    · by_cases he29_36 : i<2304
      · by_cases he29_32 : i<2048
        · by_cases he29_30 : i<1920
          · have h := inPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
          · by_cases he30_31 : i<1984
            · have h := inPg30 ⟨i-1920,by omega⟩
              rw [show 1920+(i-1920)=i by omega] at h
              exact h
            · have h := inPg31 ⟨i-1984,by omega⟩
              rw [show 1984+(i-1984)=i by omega] at h
              exact h
        · by_cases he32_34 : i<2176
          · by_cases he32_33 : i<2112
            · have h := inPg32 ⟨i-2048,by omega⟩
              rw [show 2048+(i-2048)=i by omega] at h
              exact h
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
      · by_cases he36_40 : i<2560
        · by_cases he36_38 : i<2432
          · by_cases he36_37 : i<2368
            · have h := inPg36 ⟨i-2304,by omega⟩
              rw [show 2304+(i-2304)=i by omega] at h
              exact h
            · have h := inPg37 ⟨i-2368,by omega⟩
              rw [show 2368+(i-2368)=i by omega] at h
              exact h
          · by_cases he38_39 : i<2496
            · have h := inPg38 ⟨i-2432,by omega⟩
              rw [show 2432+(i-2432)=i by omega] at h
              exact h
            · have h := inPg39 ⟨i-2496,by omega⟩
              rw [show 2496+(i-2496)=i by omega] at h
              exact h
        · by_cases he40_42 : i<2688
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
            · have h := inPg43 ⟨i-2752,by omega⟩
              rw [show 2752+(i-2752)=i by omega] at h
              exact h
    · by_cases he44_51 : i<3264
      · by_cases he44_47 : i<3008
        · by_cases he44_45 : i<2880
          · have h := inPg44 ⟨i-2816,by omega⟩
            rw [show 2816+(i-2816)=i by omega] at h
            exact h
          · by_cases he45_46 : i<2944
            · have h := inPg45 ⟨i-2880,by omega⟩
              rw [show 2880+(i-2880)=i by omega] at h
              exact h
            · have h := inPg46 ⟨i-2944,by omega⟩
              rw [show 2944+(i-2944)=i by omega] at h
              exact h
        · by_cases he47_49 : i<3136
          · by_cases he47_48 : i<3072
            · have h := inPg47 ⟨i-3008,by omega⟩
              rw [show 3008+(i-3008)=i by omega] at h
              exact h
            · have h := inPg48 ⟨i-3072,by omega⟩
              rw [show 3072+(i-3072)=i by omega] at h
              exact h
          · by_cases he49_50 : i<3200
            · have h := inPg49 ⟨i-3136,by omega⟩
              rw [show 3136+(i-3136)=i by omega] at h
              exact h
            · have h := inPg50 ⟨i-3200,by omega⟩
              rw [show 3200+(i-3200)=i by omega] at h
              exact h
      · by_cases he51_55 : i<3520
        · by_cases he51_53 : i<3392
          · by_cases he51_52 : i<3328
            · have h := inPg51 ⟨i-3264,by omega⟩
              rw [show 3264+(i-3264)=i by omega] at h
              exact h
            · have h := inPg52 ⟨i-3328,by omega⟩
              rw [show 3328+(i-3328)=i by omega] at h
              exact h
          · by_cases he53_54 : i<3456
            · have h := inPg53 ⟨i-3392,by omega⟩
              rw [show 3392+(i-3392)=i by omega] at h
              exact h
            · have h := inPg54 ⟨i-3456,by omega⟩
              rw [show 3456+(i-3456)=i by omega] at h
              exact h
        · by_cases he55_57 : i<3648
          · by_cases he55_56 : i<3584
            · have h := inPg55 ⟨i-3520,by omega⟩
              rw [show 3520+(i-3520)=i by omega] at h
              exact h
            · have h := inPg56 ⟨i-3584,by omega⟩
              rw [show 3584+(i-3584)=i by omega] at h
              exact h
          · by_cases he57_58 : i<3712
            · have h := inPg57 ⟨i-3648,by omega⟩
              rw [show 3648+(i-3648)=i by omega] at h
              exact h
            · have h := inPg58 ⟨i-3712,by omega⟩
              rw [show 3712+(i-3712)=i by omega] at h
              exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedOk (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 6430, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet) j))) (i : Nat) (iok : i<3733) : Sat f (rhs i) := by
  have e := inEq i iok
  unfold rhs
  split
  · exact hr _ (by assumption)
  · exact hi _ (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem seedInit (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 6430, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet) j))) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  split
  · exact seedOk f hr hi _ (by assumption)
  · exact seedOk f hr hi 0 (by decide)

def p0 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 81700596766292561 194292271067370810 144201442055627994 137296637792303126) (.w4 260437391681196714 195982954876832110 151660223112263798 137294718045068606)) (.seq (.w4 263429987375714986 361495364974478105 61579263457170746 331937202872690723) (.w4 5982212991166498 265934103554228226 78607919773324542 214134681034626550))) (.seq (.seq (.w4 173606291286071242 14003906382336682 174590856764131766 47549606600574290) (.w4 151647145648659533 480703582489480938 137296272719951106 189061663746099638)) (.seq (.w4 77801209410038 472677963948299666 224412464431567062 331935201124355902) (.w4 472717559079179714 171067046653264673 187257264994850170 282258965100827362)))) (.seq (.seq (.seq (.w4 100002904274314150 147706495931584302 472682439375262422 95357484837705018) (.w4 236516202003108638 134477262217744190 472717559079179714 26117037268604157)) (.seq (.w4 260293986944882066 517715106958084378 151649907369512826 505189457433793338) (.w4 472680579656397934 525305267424265542 14011328096569782 447902217110094350))) (.seq (.seq (.w4 137296633497196558 168117529240212950 14676074449015486 40477745585258518) (.w4 82276173967070038 517707998641588882 439880283521224574 191197163027501270)) (.seq (.w4 479999616269102218 224553511198077422 168818811538053694 216249131783098094) (.seq (.w4 77347814144194678 40605164170585170 194293362046210882 241585697992676850) (.w4 136741173898195186 441003421755969302 477879976581599334 256788971733727410)))))) (.seq (.seq (.seq (.seq (.w4 134489082046646934 224553270678194542 196687857870509506 508564056167092906) (.w4 81983759765124207 481535814056349910 447911468898268510 196684834221267178)) (.seq (.w4 508564056211264962 44837717145072751 191197137250091866 281556059407851554) (.w4 140812030069508302 81980018665264630 75624064818306 354039847264653034))) (.seq (.seq (.w4 224419594360665438 216249131727919342 134384637150565054 40463366261118449) (.w4 460146988950172434 168116116041576694 169666878505422658 81983733837019314)) (.seq (.w4 95363072726077542 197388427121860930 224552665108001902 441051624199230914) (.w4 194290840755319233 107606855914296574 136735062429996346 147706495931582806)))) (.seq (.seq (.seq (.w4 256788971900187918 236516202001009302 299564895905583786 197388427089873262) (.w4 216249131783107694 77335680832485494 40463374624696622 168676785413100946)) (.seq (.w4 480000621230626294 197388427089883382 196684834291135598 508560066186646978) (.w4 308572202644452463 72870575804182 401188048658173818 236375460219532618))) (.seq (.seq (.w4 194268757541720766 518974743291836806 441296068177368318 195982104787882690) (.w4 26086032737507330 233836108165220502 135468158497528318 81980478299255894)) (.seq (.w4 444383797202588986 214279361283962126 236516202001668054 168968821765772374) (.seq (.w4 189087415005156822 342731741011318162 332498348704859310 44966398577417410) (.w4 137436087066105334 441285291853941122 141806538103657154 195982083313046614))))))) (.seq (.seq (.seq (.seq (.seq (.w4 135566157861820418 440172083639683338 26120537425906702 85644046960492546) (.w4 442977014924513006 241195470068716202 72029082953793 135465122126168806)) (.seq (.w4 451277258388082454 504910323194204262 25267591143561926 94931763487773950) (.w4 236516202003108638 183172454710055594 168968821765780590 508561513571751382))) (.seq (.seq (.w4 440728557037060815 13018731238726914 70392390811830 364033205512116726) (.w4 168961962777324678 108722262282188918 31045983673617030 191205602640860650)) (.seq (.w4 236510145943122422 82275710090940142 224413138953768830 191170063191704698) (.w4 441286498945675626 218777768008815298 450011432761471515 451274758583169186)))) (.seq (.seq (.seq (.w4 173182610003002490 84106354021172450 236380854626879770 134475441517172970) (.w4 85644764038377726 472250232277636546 49160542962259914 187263415531012106)) (.seq (.w4 256500104992985826 96057684769180150 189088248458850514 514612555414576386) (.w4 139402984118618454 134475441517177994 216671902568100094 137435287937554666))) (.seq (.seq (.w4 472250232156001750 25313083597592002 94369908778275925 77336045737324702) (.w4 517703742531250710 189091666998269242 439882452374854498 173181583462046978)) (.seq (.w4 139402984112731466 224411927619513482 243596928036705730 196684744232347753) (.seq (.w4 197784939620537794 386261190473625950 48919851623723214 85227400848539650) (.w4 517856552932807994 488993174278181818 216671915495201546 479990489118349546)))))) (.seq (.seq (.seq (.seq (.w4 508561513571751382 256508184051751691 139402984118628390 172204104914121198) (.w4 256923498599225358 87193473435896174 517894292823020474 168681024689734069)) (.seq (.w4 168962568499309702 173193171084968414 141800378201913462 6413956314630794) (.w4 191207681741750294 134481518650529738 87193473435896174 6444025232692154))) (.seq (.seq (.w4 73399146542077429 80020534551319382 149398867755217566 115478616195007618) (.w4 495050147647787746 96339159563450522 150391525090857762 189091636876228794)) (.seq (.w4 70159933611127022 216671971150463718 134481883730221290 216249131679030406) (.seq (.w4 173183481803508142 80015293343840374 432850792151844766 69314860275017018) (.w4 27521327946863870 379087486945264250 72248131398042 187256418905686198))))) (.seq (.seq (.seq (.w4 135889872668539170 216671902494951766 195979544786833134 196686062453987330) (.w4 389315918061048634 332498348704859950 29203825651424450 241159456585487762)) (.seq (.w4 94931763405465706 81983841505710878 256923498599219982 87193473435896174) (.w4 508560199312413626 445236636062745359 253548732454868222 517849518043117842))) (.seq (.seq (.w4 447897720287592630 195979544672802762 173182901898647554 191195191681159410) (.w4 440021526563750670 90437209052878322 197390364071245334 469584354879541114)) (.seq (.w4 362474656369945738 6403557925005418 173178319265401870 134481883730089998) (.seq (.w4 87193473435901062 27564883393057722 71992506102388205 174585887264150346) (.w4 219251670581870 26389080112693262 92821662846358882 92856774265211474))))))))
def a0 : List (Nat × Nat) := [(3732,328066599644465771098625633099391882084382),(975,328069424152507608781958960352591805128709),(3355,304926234402356482677753190027302443130885),(3656,7991851276714875955729976509161482),(179,304926234402356482677753190027302443147269),(1856,2497955714550517083953525000507227995382218757),(1730,2497980221692965191155103888012511939339223045),(2526,175867792327623651081141136243792069432498539353718794),(195,175868340256869198415932835352215428726424421244469253),(659,513362535838088912427094464640519117102107130321910179280542717979775093832100679734649749509)]
noncomputable def s1 := ReplayFast.carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s0,ReplayFast.get4 s0 0) p0).1 a0 = true := by
  simp only [s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : ReplayFast.Good4 f s0) : ReplayFast.Good4 f s1 := ReplayFast.splice4 h ok0

def p1 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 290276784345254477 89722891637295822 98027807577021562 81982071781657098) (.w4 169663549917835566 504910323124604862 84937734980318538 177688919681995790)) (.seq (.w4 17944555915248070 214983069930297298 196684744038095086 508560074776581570) (.w4 5559132942926279 36672206761434146 110977224180176186 292249222623335138))) (.seq (.seq (.w4 214137511168117102 168535902022211530 148130254586719538 325461345474392506) (.w4 81982638633587454 224553880808525926 95354808845802626 216249131783107914)) (.seq (.w4 92444865356570946 33003995505831481 121673436526879574 169662012341422626) (.w4 85224076261406854 171069237224608854 100003917680678266 147706495938660694)))) (.seq (.seq (.seq (.w4 477879396691811458 214983069929911626 195981056596318446 299562426328881154) (.w4 92444865524859334 379084866643362533 194293937563698298 169662360175709186)) (.seq (.w4 79316747056943930 315891316467373558 172200153610264802 82546705559785626) (.w4 84374617627496358 484637068528519458 216531165339519522 134481883730089998))) (.seq (.seq (.w4 92399446245706178 7670680873152670 195977521788553590 312054365868988418) (.w4 484644326653107330 85219231531473130 43845561501202550 256778865467659666)) (.seq (.w4 437910285044749054 195983492039639570 299564904550701058 191160862984176070) (.seq (.w4 108723023502705886 197819972863958147 195978290458203450 484467053348722690) (.w4 471543860653922950 46803051455911314 224412464687420158 299562426328878830)))))) (.seq (.seq (.seq (.seq (.w4 508561513571748206 193444105459369267 197396733734491222 191197592525937286) (.w4 500685870589875702 503350945429533734 214275731808794402 236516562787834090)) (.seq (.w4 299562426328878830 195984793041176942 92398329536518146 260344689132765638) (.w4 130408068689235569 401596916392336006 83683660776289602 84937756554762474))) (.seq (.seq (.w4 444243651350345846 172344150777071462 170081918524666054 370922569298935810) (.w4 81982007265267478 137293674239956458 95355238634305558 216671915452729978)) (.seq (.w4 134481883730221290 173186621340979910 195984793041176942 92398329536518146) (.seq (.w4 260299914098704838 29208798176458870 108582273033508154 216249131839194418) (.w4 15976524701569978 40467617073829334 370918299950452542 256917713311700370))))) (.seq (.seq (.seq (.w4 299562563737555898 214286494911889862 196685865005684162 140959231447957959) (.w4 401596933644160894 236375460096062926 508557514856533742 191192769312500887)) (.seq (.w4 91306759238519330 139554764044053641 82266304195665030 261292571503307926) (.w4 224412464687417794 195982954876836414 508560199144118274 191199310808915203))) (.seq (.seq (.w4 256929829567664926 214278068250549538 15979707346523586 195984385412995703) (.w4 243581895632951298 30905470507494473 253554461794833910 134481209392178802)) (.seq (.w4 196685298070001090 72368075782418 191199310531995754 15974476040449834) (.seq (.w4 68196853783040826 189088862256180646 183179988284937706 48921964612498190) (.w4 364017515785814758 191195191724806942 195977723646914346 238339424191715330))))))) (.seq (.seq (.seq (.seq (.seq (.w4 177653169438668362 88033959876570922 238380123574049398 238346910375676449) (.w4 327003556386609783 350793479161981726 15980244444581642 169943199522689822)) (.seq (.w4 144335333229268926 81983884207011146 236516623153303654 216249131809052118) (.w4 197783209020953414 372334861865259414 171778151166181378 15980239782882078))) (.seq (.seq (.w4 183178880015336278 140811961075186058 236523932880144666 172200643014629614) (.w4 195982954973574474 499946596519843842 451427346045800638 147706495972610806)) (.seq (.w4 222860722732872974 172193234417291998 236516202000880342 480001020423507902) (.w4 216249131783101046 79780511725686 453387105139230906 197812310356068210)))) (.seq (.seq (.seq (.w4 194303979297386386 272824936416621086 183184227219480802 134481205398930262) (.w4 81983884160078622 224553880808525926 238353584650127810 169665044630541762)) (.seq (.w4 160239119588112502 290284588232806666 141802058672708550 256930696992855126) (.w4 140810848628446138 81984206331645718 224553880808525926 195991600655176386))) (.seq (.seq (.w4 254996664575268866 197668222756656629 40323242795932658 194294126394946602) (.w4 245526171619235070 214983065874404666 296187200430347010 222865593626596438)) (.seq (.w4 144326781869034134 81983884207011146 236516623153303654 216249131809052118) (.seq (.w4 519819841808087158 388507204592801270 492832515235406 5842266110492986) (.w4 168397917683646466 171069442992442154 254961776543347798 15977808969406654)))))) (.seq (.seq (.seq (.seq (.w4 147706495940498206 168962207611172110 479989608613611970 196687239376345718) (.w4 518271222428448886 501525566763504726 214275508316871758 81982153656962798)) (.seq (.w4 236516623153303654 216249131809052118 94942744470337654 424821698678557046) (.w4 196687913950722442 254960883220944322 87187644376266870 254960883034428886))) (.seq (.seq (.w4 197817245273470895 348831056954591458 8375536312984234 26529821861937166) (.w4 194289045457410822 223576870206772478 191197055721347274 518278765694489686)) (.seq (.w4 254960883486626746 477878649355046818 236509836881900874 224553214843360726) (.seq (.w4 16024409366140354 189082046142292705 169662347289892242 373312211953456442) (.w4 168111417335943950 134759042133566179 296748233898297718 81419890596188538))))) (.seq (.seq (.seq (.w4 148274217957403874 193449705828453714 197671680354233414 344038006600961922) (.w4 314481274323805878 523899902928303682 170082210467615998 505890748368236982)) (.seq (.w4 173180080031204310 381339943687618562 214145757307024610 214842328146843594) (.w4 224553511197939678 4587126205257154 373312211953456442 168111417335943950))) (.seq (.seq (.w4 477149807760843490 523770541621611682 110138722028028782 85219442335353098) (.w4 523794877784732090 113801895408777769 189094197055000138 183183007746430330)) (.seq (.w4 195991489032567334 428762592991844354 17949267825595882 428801531317649862) (.seq (.w4 171784009855088721 173473701517924638 169947365810183774 4579206163665086) (.w4 143250604793335782 0 0 0))))))))
def a1 : List (Nat × Nat) := [(1082,11802226453731477417272892726165309423808674301795305760473098),(2853,319899989032538958225484519026211849027594),(113,554657589019458335554811731973),(2232,37222440787315881925322206579041378309),(1693,975562947209434326046587576330),(2709,129363954952749589391057053),(3046,37222440715515359646770150634892173317),(1017,29393201035008548737497318127314159546051927673098785547432960526761438945405003987798695008417226757)]
noncomputable def s2 := ReplayFast.carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s1,ReplayFast.get4 s1 0) p1).1 a1 = true := by
  simp only [s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : ReplayFast.Good4 f s1) : ReplayFast.Good4 f s2 := ReplayFast.splice4 h ok1

def p2 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 107459925099483109 384815849212152994 478867647263347474 81419139268022566) (.w4 112663793359849746 375608692053054278 477889489927999581 128715894475919334)) (.seq (.w4 353609757933513318 4587053391491038 18661098595366474 169947369979982266) (.w4 113790861492818650 171636451677378506 460822880427114950 17254887638632714))) (.seq (.seq (.w4 171212340927861442 460895610021415338 129130762433541873 460854047875074706) (.w4 171634789574183338 447897544249126878 113791441371601134 431200000012520430)) (.seq (.w4 489000351288863149 183174057022797350 81278384651834866 113791441630475522) (.w4 173188733638654070 254524317218840226 197667093362054074 112803796791791726)))) (.seq (.seq (.seq (.w4 81982071682433426 81278414228624854 477462733683230998 224552252988010462) (.w4 170788414758392542 264212609194724334 517286061004096398 132084922480003686)) (.seq (.w4 85795474290705302 196683141870858710 81841330281316354 447911627697108314) (.w4 113791557335585502 508570661869524946 177681601295462871 503496712327083278))) (.seq (.seq (.w4 81431559982354526 499691813632805138 85365372438001338 516017791482278358) (.w4 169947369979981790 107456544980800218 232433963563464822 337679970124118162)) (.seq (.w4 482956056635324926 148000353529961766 232431331525726510 81704994755263006) (.seq (.w4 492939055257684266 480550651589495054 124204727335990530 173604878268445114) (.w4 508558193485484222 522351820448376211 169947400292480550 112815762188604230)))))) (.seq (.seq (.seq (.seq (.w4 447911627443603738 522356866084223094 317580046308417858 196685937977004250) (.w4 81841351402141018 224551265146714066 107466741537377442 339261418118297718)) (.seq (.w4 449178578740252502 81982106070356078 477466594487503142 508558386862174650) (.w4 469578367609255259 196684743899812070 480554207825172942 107466230306781514))) (.seq (.seq (.w4 431199999983555318 352210212807194601 85360759328285914 81983028618705014) (.w4 332782933530191854 422847452358705562 224412829502879142 107597282486982894)) (.seq (.w4 422896488216466950 380630565284685073 138149803204089334 437627268213061570) (.seq (.w4 359669235498422386 232294309116711646 232434015977019402 224562010880412162) (.w4 174317993030651014 81419998145877346 331935368896656742 150803691354010042))))) (.seq (.seq (.seq (.w4 508110874083002746 470138706302665766 43992124199217654 192612608470490346) (.w4 502935913847657170 480972851195489006 171495482598436594 171210627205763910)) (.seq (.w4 183182998907716734 198376574485596538 508565044035525070 138148300020559603) (.w4 239610996489390526 18648282237835918 228359956277170886 196687733299818226))) (.seq (.seq (.w4 183183509907383514 169804966082844906 285210422904731766 306467617326830078) (.w4 148986417739011566 225112230866395954 169945742376900874 196694279093424318)) (.seq (.w4 82967539089479918 107750209078102630 159671239859572954 447911627443603738) (.seq (.w4 183182998907716762 446632904422266354 113791441374615786 307412730287691998) (.w4 311103639070519706 225125360589945078 446917076308668382 110139417845765590))))))) (.seq (.seq (.seq (.seq (.seq (.w4 446632904412172582 113790891557851962 224420612198439570 159669380065204570) (.w4 147987966605464098 447911627444128042 317405091960920286 306458279771707642)) (.seq (.w4 516020033497667062 265622483749247198 79733008174219482 7678282100750666) (.w4 524185479310817746 384568474869764830 524217245189343450 112102570037550461))) (.seq (.seq (.w4 254104767286938094 384581183702110038 513070408895236314 194303850351503390) (.w4 477179987243244930 149397716739230090 524051699565663730 81419134639608102)) (.seq (.w4 477466616337871262 223997381634109846 169804966082844906 228350047478027078) (.w4 508558202110808890 79765404997294335 183182999078114705 118163717198289118)))) (.seq (.seq (.seq (.w4 97464728786504962 94790592085172886 131946113822695942 147427383254398338) (.w4 81701545925217710 110130450218944778 377251989640646134 407939943477876210)) (.seq (.w4 437065430651057738 85361403822025034 173182111643801854 169804966290856170) (.w4 150807054693764250 169107836180346998 172207240340766850 480985968014463930))) (.seq (.seq (.w4 81982097535340374 110411933766715658 107599863859711034 224553498327849414) (.w4 274559175413928666 366421332029810309 220748792742477838 353194129545300130)) (.seq (.w4 59186043098307022 517005195090171382 242846442610045122 169673965547487362) (.seq (.w4 177688846794561006 97747513724179022 481266871829073750 479578035147966730) (.w4 112668737206826834 125764195202959822 223997381660051850 150803682822001374)))))) (.seq (.seq (.seq (.seq (.w4 98731631702816886 111691129477466866 77486765740199478 307021071023669254) (.w4 112661624480273910 118857110474656206 174589916077296890 225254566083238562)) (.seq (.w4 82263555356301562 226240767871891118 493510634205558310 427356468384183614) (.w4 505884365942493918 194293692783604154 508561750077812702 101555461804570287))) (.seq (.seq (.w4 223987632282088518 244087324453571570 470146931201743046 4574490559852686) (.w4 224553498327718342 216668646905025246 17150309288056326 90720883000682997)) (.seq (.w4 502653455237977586 177685294640084546 198382824018215398 183182998907729582) (.seq (.w4 232151089506629498 113511637376899534 437110974532499786 180643444771207125) (.w4 169096610277689854 238344191592835574 81700613886915882 81420075239934466))))) (.seq (.seq (.seq (.w4 445800741435941478 224418967066973586 516017465363077358 85362404349646314) (.w4 168118023163677682 508568252487371178 512364398142206335 224408582035026310)) (.seq (.w4 516017465363077358 198372773418834142 508562007717520154 131662430887915903) (.w4 166541247542671018 93248101767258354 81423949602425914 401184548013020630))) (.seq (.seq (.w4 131111618765337958 155871585315010694 94086006828371838 168538324600690922) (.w4 125752637785312838 516020853780843506 198339407285786846 59182143274690734)) (.seq (.w4 196686062529223118 236518804778977458 311818489196516850 110552743952064694) (.seq (.w4 128569732344776994 224550354610754302 488995686898799326 223999460332220546) (.w4 155695222 0 0 0))))))))
def a2 : List (Nat × Nat) := [(3274,93805009608809013106729958187364302518797798257858789012328931344),(3620,2687544723489225601229197873765043340661293060),(3063,40047537140387677943259304662997401672),(2358,72846045705484264208179339),(3004,328069424254055854084328901408552838037569),(1599,40047760293936853657290627125026226248),(566,113643639274786305232871477),(1950,22016477904412019330432227481484103446589315080264),(3104,38884462644073760491553275218190139464),(3105,40047537142865068736373676194614804544),(3167,2609492115460623287184579682827657451288395807),(3169,318542182350853799450099943820083621789760),(1187,21376959408487311855373411281452317879717901959232)]
noncomputable def s3 := ReplayFast.carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s2,ReplayFast.get4 s2 0) p2).1 a2 = true := by
  simp only [s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : ReplayFast.Good4 f s2) : ReplayFast.Good4 f s3 := ReplayFast.splice4 h ok2

def p3 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 447912310682359253 508561750093008374 31600666583807871 169096627332256782) (.w4 232437611010528774 223989715341350378 293802841127692659 125751568080247006)) (.seq (.w4 94942804636055670 177692471897044298 85929202840582014 508561750093011182) (.w4 510257149481891711 177688919637963538 81711501627165190 468169278886580326))) (.seq (.seq (.w4 134477356953711886 236525105577801034 169945750815838990 499834780274461850) (.w4 508558197753977054 198383085739620691 196687733522116990 223998966464461138)) (.seq (.w4 480702229681715539 224553498592224026 485759458407463030 187260739630074914) (.w4 384847626285285898 516027669997365570 359067859310023610 31607508550100126)))) (.seq (.seq (.seq (.w4 174590882465777386 131242915652111726 223999460374810270 187252338537565843) (.w4 323632612810228650 125470806186464610 297736060170474234 171493789981283342)) (.seq (.w4 223989135594303930 18403640722392022 187260739558643041 18376110176936498) (.w4 374572827412464018 52858268061729102 194293280423097870 359660675340110258))) (.seq (.seq (.w4 232441300143776402 239890676106467782 104360101513337502 196696078359267638) (.w4 172207003720026386 479436923619055902 436934739377469130 183185597460975170)) (.seq (.w4 169954186131617662 508561750093008026 168814976198817663 522213458053071183) (.seq (.w4 194291893273300390 128426246027416286 362476155126844839 70379538940894) (.w4 8655714176795034 36557569808204814 483926968348120077 192613995404006134)))))) (.seq (.seq (.seq (.seq (.w4 171502251335946990 107739832505930458 197391416727376050 239328018263126150) (.w4 516017465423633050 223997381610774850 101276416955889782 446354659101709326)) (.seq (.w4 81713898251554102 91411530657237290 82404288468160162 299574456852482314) (.w4 483800155494101406 198380079528354586 169954186131609834 173184448486247578))) (.seq (.seq (.w4 197385940394915710 177695937647816838 492843019929065694 299575491556227445) (.w4 180641989115192982 354025154112591830 85782967605834103 169806649684734326)) (.seq (.w4 170929040817460674 354025154118491810 517602582939248882 197393976477954421) (.w4 516020033517336274 189082097693033618 481676538684717430 224420921137236762)))) (.seq (.seq (.seq (.w4 354025154118491810 195991587797149938 517612817846316914 316176184466546693) (.w4 516028971347416466 168815899369866386 354025154118491810 490551972671824451)) (.seq (.w4 195982104507529574 382600283766108018 197681794864188626 195988409840633010) (.w4 214567970175790962 354025154118491810 402133646678370546 194297244999158586))) (.seq (.seq (.w4 195982104385758254 81982638630580082 271277511472253206 133637213998750354) (.w4 447911627443341586 316181736893683002 16401941499944966 308566954132580782)) (.seq (.w4 362485196258346718 173192243592243442 195984041546553690 81278384346967922) (.seq (.w4 133632742793220590 447911627443341586 354025154118490126 177686321450367351) (.w4 256216117531186674 316172065572859758 427355364613502582 477454426845286702))))))) (.seq (.seq (.seq (.seq (.seq (.w4 419727413318070714 158973061968659286 169664945760966130 447206544242190206) (.w4 168680419233563894 28785968579946962 352236761448462 172198925147637266)) (.seq (.w4 355755020931373510 298728399397921869 30204213807097726 423273418863482346) (.w4 163330577667927918 139544851175377178 133638936136190242 240183614321920274))) (.seq (.seq (.w4 82547053523573410 224560331849009446 168826112962140106 12888284174812526) (.w4 216535691868831754 427355364579545886 508560749068229062 64247971274993519)) (.seq (.w4 490552049978126754 417792379114043722 191204915480035970 81984515658289854) (.w4 214708707664136470 71165804091358 362611815932831566 195991587796228106)))) (.seq (.seq (.seq (.w4 508560916604989298 112102587285942127 197669695842747586 377954019202110866) (.w4 195984037240578842 81984309388586866 26120473267996950 516019187557531650)) (.seq (.w4 367126817892051186 352236978381098 362625229338510866 483799803322247634) (.w4 232151639066088222 427355364342045130 82404318568191446 216531165339530498))) (.seq (.seq (.w4 66513978011531382 286195706335532410 108442128625512826 192601621636657950) (.w4 357876183414878 61855433988048054 362480308585574034 243973721244117234)) (.seq (.w4 232292376611730750 123503148646602178 81841351449186798 147987949425070458) (.seq (.w4 82265320480508202 81702190326941982 216679032501111054 354025154151776658) (.w4 287788499659461342 192613995327589797 298017346205196830 644994575434626)))))) (.seq (.seq (.seq (.seq (.w4 446216627171824570 362474544758464834 316174007010273522 517565401364239850) (.w4 437063734191264570 516022782291556222 195984045889624518 112804466501824370)) (.seq (.w4 81841351390203318 133632759973612798 447911627443341586 70800590182354) (.w4 177654677284529998 197671826327414422 40463318749484434 195982207684261182))) (.seq (.seq (.w4 81982956552007538 214708707664136470 354025154118484190 193422112113500146) (.w4 168968529908272714 168820546835254254 81982286458984902 239894378531326230)) (.seq (.w4 446219461953664270 477454444025679982 427355364342051258 177656562775168470) (.seq (.w4 382635237039877786 167976095905298497 171775982207311650 187266112767331210) (.w4 419760165470672362 109144973898879930 106611179388602650 214701586239392010))))) (.seq (.seq (.seq (.w4 354025154137489630 147996724128724238 447911627444128042 170797983969908974) (.w4 508560916745101634 197813663409942171 63688934134449922 87333635688040282)) (.seq (.w4 359659829466052286 437210149820377722 77627391538308338 477874156743231246) (.w4 173182626990589458 446219462143191106 224553751730655934 112807099531597250))) (.seq (.seq (.w4 81982917807247662 82404318568188182 216531165339530498 354025154118490126) (.w4 446258911334961886 477880045366485825 376548435226341358 368803518279390610)) (.seq (.w4 275928604515051714 189082098071711630 168819803723215242 195983805371455942) (.seq (.w4 81983029566451570 82404318568188182 26107236151276802 287788499508592642) (.w4 85787790987826377 194293525386179362 41729956258718766 271735998996743294))))))))
def a3 : List (Nat × Nat) := [(2087,38884462644073760491553275219398099016),(3551,579423645795409683156478525504),(83,703167775925434314868914225163),(3501,304927065778402903149933510893427872735236),(2192,380152198166479350060251063857595915718346796362342405),(2667,404097989055616052592634911494491493767542371470516229),(3677,319902647468235729379454572870269447372805),(3007,27203745819652618990002181),(3035,318541518000551986407483085582778040033285),(2044,37222562553584907995907930300287787013),(1930,239672921868810491905202345196115524802231790024413671642602489209246599133138179399932204289358848655365)]
noncomputable def s4 := ReplayFast.carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s3,ReplayFast.get4 s3 0) p3).1 a3 = true := by
  simp only [s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : ReplayFast.Good4 f s3) : ReplayFast.Good4 f s4 := ReplayFast.splice4 h ok3

def p4 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 214567342918931905 508560684619732950 271703370370817579 639342404501786) (.w4 61856022709862410 168542185616122434 483800911307155518 287743630053413690)) (.seq (.w4 70607128035946 232293772409907022 81422639628359106 81984515544779014) (.w4 287786648492640534 267190617781634621 315046904328173902 517005195793470866))) (.seq (.seq (.w4 81841351412094206 197780971349938974 506632210168142 42860494408586738) (.w4 163335469873307370 346988640512704658 427355364579547598 402581383178697034)) (.seq (.w4 95917853363868354 447911627443603738 77344824461998198 169800464750684566) (.w4 232438551265488754 171081249949646931 195983805547887002 508560070285012850)))) (.seq (.seq (.seq (.w4 194297257581525403 322510251988423522 518828753015867482 2900896257738326) (.w4 516028971457775242 147987966605464098 447911627444128042 232438551271773498)) (.seq (.w4 173188794718558866 232293205432808766 58949343511124038 85783023301899497) (.w4 427355364526199738 517040118293403094 79311611384901677 419198078957458274))) (.seq (.seq (.w4 517005187227124570 493377952490286 421720388695556098 441996027578753286) (.w4 81278384321008322 5139415924804050 221176056412050746 218642777164818730)) (.seq (.w4 82265320630978186 195982207873911070 133638936327696242 447911627443341586) (.seq (.w4 197781302055474646 195982280515596518 101125397310320498 195992962391413690) (.w4 38080186631040882 180642281210329602 195979570411544038 123500515616829298)))))) (.seq (.seq (.seq (.seq (.w4 104359345215310618 118996761263147274 133638936136452394 191205546740091154) (.w4 347531989437320662 192615198045845006 460579380378679870 8375386202510590)) (.seq (.w4 498510413235162 414823749075009554 69033849079662518 30201632416542366) (.w4 224411077179672426 81841351390202534 11893887754633362 239612877733308038))) (.seq (.seq (.w4 173188794718427278 243970233711401418 479565497760812926 287750836793185054) (.w4 81559867854888862 299565746598262018 76609193619694638 498146376651966326)) (.seq (.w4 172339752697139962 398639354538694130 9078012600459550 161509309738455742) (.w4 447911627443603738 232438551271774278 128855574081681526 197666431755687290)))) (.seq (.seq (.seq (.w4 197807908225492682 233280420866242362 322646462501159570 28789313962980754) (.w4 195976993339015402 81984571391553394 82122834993678614 486881498148713730)) (.seq (.w4 508560336596179406 40470383941951211 13868675045069562 298305272226578822) (.w4 492858248200430 161501419880390378 447911627443603738 346988640512710726))) (.seq (.seq (.w4 427355364293293374 508562007475959310 491531006476590827 170084765994137066) (.w4 172339757275620130 168826782789735922 81984515517647114 82546168413358358)) (.seq (.w4 2890889190902054 139548665084970146 133638936136190242 447911627443341586) (.seq (.w4 479568276873353358 218642777186046750 232438551271780210 14572332529554746) (.w4 39949782231090286 463949387910686861 524042070533408342 39899153276144850))))))) (.seq (.seq (.seq (.seq (.seq (.w4 34974938816654242 224553511212487358 81983952876931338 173606445945260310) (.w4 41728753520291486 82265320630978186 81702190326941982 221182632128481550)) (.seq (.w4 172206952265099562 427356055838987714 191198971392360786 221360404858347506) (.w4 153911624241058421 230323911587734322 138149837492260618 167829530191138002))) (.seq (.seq (.w4 81278384372781758 143064379356287626 139543717304144418 447911627443865890) (.w4 195991587775386438 109669764510192894 169527154949691666 197665834755231206)) (.seq (.w4 102821678283559606 276906138705535954 44826683252606422 522362368967513590) (.w4 1623658720728466 8234751584436294 221309715472384062 170364003114620158)))) (.seq (.seq (.seq (.w4 110415412444074686 163329014277933734 81419821808027930 51445386711730438) (.w4 221176056412045650 218642777164818730 139548665084973826 284791088824125730)) (.seq (.w4 477454418255089366 173609637162070458 172206952494862498 508560916786779586) (.w4 402443991271114167 224411077448638186 81982746008554150 58903863882483990))) (.seq (.seq (.w4 82122834993683222 427355364293293374 81702190326947826 196694309154654478) (.w4 51452366332305730 115491100736075894 42010227699978970 387386965538152171)) (.seq (.w4 85783023626036234 325881870056494334 419894868548719970 173188794718553738) (.seq (.w4 218636051531373334 224413014183318302 81278384561788354 81983952927788098) (.w4 82122834993678614 81559867854888862 287748384601486594 508560749068229070)))))) (.seq (.seq (.seq (.seq (.w4 197670125737381859 252137140074648418 5138956315078158 81841351447483706) (.w4 427355364550063362 69038831378572934 352718089158658 220753839489231250)) (.seq (.w4 5187622745217478 197671830526437101 140109497639176430 233282451206017402) (.w4 524886340558849958 81984571352221962 82404318541187350 221034975204941726))) (.seq (.seq (.w4 133637484584049322 69036975826864402 401177465791774722 477454435435483006) (.w4 427355364341920186 524931167241443458 171208389404604937 129692789313804775)) (.seq (.w4 496177963204256927 334051576383081998 54396037899683190 34832530515886090) (.seq (.w4 36253043736118242 507720554677863642 232151712032306826 81841351449195930) (.w4 82265320514587902 239612877727533342 477882897175755322 82404318568192586))))) (.seq (.seq (.seq (.w4 85784771642078466 110132855104672698 232434016191187210 220753599012476374) (.w4 334091133049050562 365330556055136469 129554448339908169 197668996189457934)) (.seq (.w4 75237328229700986 44132350187078614 118997118119384466 286899084954770074) (.w4 82547053299053838 172768936134248742 189086650483935622 198383119991376954))) (.seq (.seq (.w4 220753599012477390 197808569456727490 30189172681155862 196685830473843590) (.w4 322479505626830314 441999313219422358 183175873831443690 170799474381763026)) (.seq (.w4 524468444645242266 172762493683699890 31460543131357922 177683696859288890) (.seq (.w4 197385274634732422 446632904036787846 220753345590139114 477454444025679982) (.w4 415995398 0 0 0))))))))
def a4 : List (Nat × Nat) := [(2044,4543769842965542466118394092691461),(20,187853812720789768385827533791011845390340),(3686,14191709383897083971166675517534998416502544949902741947342634475935973387),(3129,319902647346365476716179685283307962220548),(3454,89728021761866351639020219638966124616),(1016,37222562553584605764453037091038953501),(36,2676394353216109235235776535959519035229012033),(571,735050791016171152881737615951262437146689),(3729,21925022534740718786287690321662786979335378305053),(1657,2292135138298393419729645928161305),(2343,8884770015431628992054531240304790),(2373,12806660817094363895922628022284813460230418468284743649918992),(2595,10425787448507227767205630161961019),(3173,12153940323064186219797343836192299412520982116040904051572740)]
noncomputable def s5 := ReplayFast.carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s4,ReplayFast.get4 s4 0) p4).1 a4 = true := by
  simp only [s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : ReplayFast.Good4 f s4) : ReplayFast.Good4 f s5 := ReplayFast.splice4 h ok4

def p5 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 216671365756301717 177659526302609850 30053477631597682 197365149343744830) (.w4 170086582614303434 189083987740112283 177682034707600586 106611179470795194)) (.seq (.w4 194291382198117359 323770236421342426 197385287517932426 239894365536853106) (.w4 323630568298974266 483365569062544815 197393096005595410 171076774585631602))) (.seq (.seq (.w4 196693681827289550 154466362212684514 448614437878211566 318001515435864518) (.w4 118268366001214122 240174427419249986 81172072209062 441855590381595458)) (.seq (.w4 82263877405453474 228351800101385930 196693681857174090 180651489184389698) (.w4 512362275316152438 169954001319955462 196693681827289434 449599634751855170)))) (.seq (.seq (.seq (.w4 418602196485608898 310819436681297922 172203520819668614 441851274312627518) (.w4 180650256967729654 484916305590687218 187259545724985318 25685538693518826)) (.seq (.w4 228072068622652670 90149454646285106 427355364276778394 236516575779689942) (.w4 228115804417626794 233277977244937493 106619005044331250 170086410870786778))) (.seq (.seq (.w4 236796061899756746 498256251705561886 508562140667126730 339390976561161163) (.w4 85780459252157322 236806477389437610 81419890868425442 339430490321134538)) (.seq (.w4 168114015851448829 214564637115589619 483363197971662378 8660576107298822) (.seq (.w4 100703263305052082 169945673456751302 171636460404017586 483403600753788022) (.w4 493640023997625413 406103611914041462 483377272728787430 97752066403271718)))))) (.seq (.seq (.seq (.seq (.w4 192604507791886850 322369574869207306 170094923623504458 224547622770510258) (.w4 198344664011966854 232434866626966950 523030439418073870 438482658477150746)) (.seq (.w4 107609407191974414 224561409600983774 189083433805093098 438518349605443010) (.w4 197666857070701589 466766344818333026 110132988132534414 81421857666962934))) (.seq (.seq (.w4 446917179329947082 479577682962757326 85795152383783086 32159463303877886) (.w4 168960541105259390 483227404139039154 427355364341913838 317976825122468282)) (.seq (.w4 512920389982424918 139544147176271022 168125500593473826 516019191940712882) (.w4 491387442504212302 402868372756306578 171643035991881126 508567956022696170)))) (.seq (.seq (.seq (.w4 233274180460919027 225115636345931618 197812443492058134 171070379323896262) (.w4 484072181477082238 479578644736576302 170787607304679838 281983305575903698)) (.seq (.w4 239339094902901530 483234460835058370 224411163312330990 512968480945411522) (.w4 138139559304041961 402441461523227634 170096907853957946 82265320493102554))) (.seq (.seq (.w4 87332742307580190 81982638803859786 239610730256086670 447903909761199290) (.w4 427355364341912334 285351027332986998 192604967452356586 520806546792318074)) (.seq (.w4 19775109927862826 66500883802161154 168116215195702722 19533363243071818) (.seq (.w4 19498165968386389 320113320856065426 402448556988902590 479568134888300582) (.w4 145466893816630330 82122834993679014 281970223103685890 239339094902901530))))))) (.seq (.seq (.seq (.seq (.seq (.w4 483234460835058370 224411163312330990 508570567578293698 68751502477402151) (.w4 69041988341537790 365284153219286854 36808876958484686 416518500380118870)) (.seq (.w4 171070370794247670 403011566965819778 479568276902846306 139544147173116170) (.w4 168125500593473826 100002590924016050 168962658820098330 224561409816337050))) (.seq (.seq (.w4 195983801020002746 289572895359315826 81515632900214 272684920310531938) (.w4 484069608571997802 239612877675889790 81982638702537914 171638148520162958)) (.seq (.w4 224561409887769286 447910098541549802 48030631555961538 189081977433172638) (.w4 448744962797802698 173184568674946666 281983305498834238 239339094902901530)))) (.seq (.seq (.seq (.w4 483234460835058370 195983801277290734 289572895359315826 100703263086159494) (.w4 232440243635294990 40475708716464246 114637554483533054 100703263087859178)) (.seq (.w4 168963960218135726 171641661616364178 491387442504217918 224419594125129126) (.w4 282018262554318274 81173127177861 448332251175650670 446494907046102138))) (.seq (.seq (.w4 195982190463881974 169111015284092786 346988280080282003 317443724125603182) (.w4 173184572719170586 149824730952054346 138138477086837946 330080365009507778)) (.seq (.w4 387392222578153866 503497059847703002 193445080532465994 507722259700721130) (.seq (.w4 174590882707215762 523206669144892210 114637554205135066 239336432130658134) (.w4 479577704397483194 148412038841307918 95927297915556134 483237162222686754)))))) (.seq (.seq (.seq (.seq (.w4 427355364341913838 477454444025679982 281982480942051770 423669738279473862) (.w4 197668330461532914 258479891555101966 239336432105895134 103233806094511290)) (.seq (.w4 148000464960295458 169955087942355242 324624488215941830 286898586390170614) (.w4 441569640083295390 482111189386732314 110141720001712910 224561409889732874))) (.seq (.seq (.w4 427355364341920186 423696240142301302 183182827247436838 169101278591791290) (.w4 113648809946715490 438938083658895538 61863864970839413 334050494204810618)) (.seq (.w4 404134787064600054 117028506899913370 169943031969287478 170939150929957546) (.seq (.w4 85794843081121754 107744453857457410 481676538637257886 316180243226235058) (.w4 171644079915209542 224561409887772494 447910098541549802 258515101841692050))))) (.seq (.seq (.seq (.w4 197670456455931133 174587274593375734 482101564497796274 163340490497273018) (.w4 224561409898776858 427355364341920186 489043107789616714 34563429496202069)) (.seq (.w4 61578163746048302 334050249391669750 342912922733849266 193456874065171542) (.w4 169242003342562658 110001691222676218 85784088425471962 232300700166458526))) (.seq (.seq (.w4 93664168111446250 118997117745432842 447905747633899818 168960579754857182) (.w4 194295071511614266 81841351449193170 82122834993683222 195979441544433366)) (.seq (.w4 441614574111108978 180642156283766045 193455414223646710 197530393225790586) (.seq (.w4 493361036025337330 149831023366973462 197388543035513086 271283957948559622) (.w4 483792561906462978 485058602154660666 81841351449186606 485089418408169594))))))))
def a5 : List (Nat × Nat) := [(3173,326708294989211059100593302973601871732785),(3726,675159765210090199908168883387968610770991),(3430,82416821529942330083288229069581721649),(2299,89727575506757855526075928808102830129),(3187,2452173223458764729416868578716396610700379287584424558637),(3194,1373265678370435207943105048078040327103333283772888358928),(1620,735048298551360352470758049215314666201137),(2290,1332093306149795069723999051921),(2300,990405230400082916979938279564),(2411,1416193515187583552765446924419782719553976790615144751153),(3433,69521647329543669150695503),(2003,38219848633796461405637380411742609480),(3172,1846853031342445852441589863341714497396184125141406288539230140850221),(3671,1819900901675750941992605311322693907976595680619215941255728468434976),(3474,38219848633796461479424356706580815944),(3446,148390692399537147520356032722348192471870418532741933673262251634749273824180420656787774966046709029819918028365840)]
noncomputable def s6 := ReplayFast.carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s5,ReplayFast.get4 s5 0) p5).1 a5 = true := by
  simp only [s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : ReplayFast.Good4 f s5) : ReplayFast.Good4 f s6 := ReplayFast.splice4 h ok5

def p6 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 139544851208156633 133638936136190242 168116167629015314 147991506033251074) (.w4 447911627444128042 168968396621289710 129273311634765942 442562748453297758)) (.seq (.w4 256221280011359486 232151784991039462 154744311022819786 148000250211797274) (.w4 447911627444128042 508567956022696174 441709828024344551 35373774935241186))) (.seq (.seq (.w4 354171767139664902 193449448190849994 31455947531662283 71154090119599306) (.w4 415105228365956090 427356472450689858 193444916916982530 75225950679640339)) (.seq (.w4 72617218868850 427355991527860466 366559181915133426 34552124985638934) (.w4 168253804105761734 403434775796716898 169096631431926798 12181882475709466)))) (.seq (.seq (.seq (.w4 57783328574613778 193456874202009534 232294309367451238 98027030250330574) (.w4 139546204103185034 133638936136190242 171212340833224978 85781940998845894)) (.seq (.w4 318705971620807906 287321606580409598 171644457863549726 82547053523572214) (.w4 427355364342040870 477454426845285510 318750746801156538 39619486682392637))) (.seq (.seq (.w4 489846056413495302 216249746193196678 30193377466190050 329116246820434235) (.w4 212744826848986 232858337524776962 15979759140936150 443399438216404102)) (.seq (.w4 80014418655385046 489169246459331810 75226470610969537 73678018639890034) (.seq (.w4 80020066463711234 368850814459511938 310683720246826337 170649717353428842) (.w4 391044271814939734 43994134238799002 427361274190435086 192575960606508162)))))) (.seq (.seq (.seq (.seq (.w4 380497812143813162 173324966465183106 322077791743711722 85784655431401574) (.w4 5002161744057598 3742211447652814 187252999962952250 73687501914832954)) (.seq (.w4 49904481360223730 346988649444605954 197667041534089678 327117314134841802) (.w4 430880948445053214 268886919741913610 16255182415397758 12173799575060754))) (.seq (.seq (.w4 368813177863602318 172194801743891162 107597098091755346 189087668391185566) (.w4 427363095256575750 171214239349281550 43985642768634562 508560749069141122)) (.seq (.w4 20478333522456187 512777062468627306 362618533517143582 54406225697244250) (.seq (.w4 172192319598036066 479986151136375290 171210438187881726 43985677211863266) (.w4 232714554633159810 441282882401671642 508560916546131394 489133688748550323))))) (.seq (.seq (.seq (.w4 231735460997432154 195990419419633158 40607943048106690 362586141874656754) (.w4 450162598252447242 183176942998991830 198380938172369934 216244390030554102)) (.seq (.w4 443399291836635130 447903089130416306 488012526172550135 183172137239651346) (.w4 384298841283559426 215964117786892762 508560946513647614 189080912567380651))) (.seq (.seq (.w4 192606762628327111 85505800529449746 183175001822923934 391049224145146810) (.w4 62419183180260506 173599930281297262 171489868699994338 81841351381288746)) (.seq (.w4 410885350266938523 12183853703693410 40604107925697950 447911627568780786) (.seq (.w4 482941123305450155 172204856548589570 260435072295056942 466902388077956086) (.w4 191206161202348914 196691826420298042 169665074651279802 63096766944969954))))))) (.seq (.seq (.seq (.seq (.seq (.w4 68755548087458274 63404371313109054 28921560300193498 66793585873716010) (.w4 418628845314048150 173601034404960714 366591150560708834 422158015653551037)) (.seq (.w4 384148135037306790 62981519017445918 141806765618300866 73351687506314) (.w4 81422226913689622 66780807982416678 498281998834152090 108860604187226534))) (.seq (.seq (.w4 460566709950942202 449310412492445934 168962443773947762 508560091829572422) (.w4 352489703720792547 432847974880444926 196685796267338758 217243262282147619)) (.seq (.w4 352483639288871410 30194120529089622 472250063827076958 421032025673381474) (.w4 260444997956337666 421052744467288770 4448179718270989 50595137827838642)))) (.seq (.seq (.seq (.w4 421017560095205154 66363010770994574 354000725462558782 28365942311420358) (.w4 352487873050281206 518688015531050922 173601575567034206 432813718912174306)) (.seq (.w4 240450134602749954 68761019807367978 252132848960216506 173615520988333994) (.w4 441263040616268634 64533908882000890 520250772852541230 196686621202517010))) (.seq (.seq (.w4 521518690397173878 183171874945710514 252136388363762070 196685959634949522) (.w4 410473689394418370 183175877913543934 195982207912983010 189094282929832818)) (.seq (.w4 191195187303091206 80020448553278462 508560916546130778 30203140258569215) (.seq (.w4 351216172579362106 183169843484493166 169661462912118210 171212409677879298) (.w4 54790016294916802 215972742250039226 30061933545099998 109156531817747386)))))) (.seq (.seq (.seq (.seq (.w4 183172338694294594 233841391143433474 169955466195442134 496316007778947798) (.w4 196685873806913978 260440745935049410 42166783545948278 245383432537583218)) (.seq (.w4 477029718935157134 17944972977963106 81421565851931578 477454426844629274) (.w4 191195157239108862 44973575550350630 226101365871547094 171502152682649370))) (.seq (.seq (.w4 25094406683694550 189081758353917734 254389032823396338 177686231346788098) (.w4 477454426845285442 196696065553012226 520698756161154930 521516951631107561)) (.seq (.w4 81982956853728342 216249200764061974 488012474760499930 508561496607364566) (.seq (.w4 497617434671233487 316217699567346457 316182657263670585 489276487618335674) (.w4 477457163116027518 226098591279428026 464483377974284994 76637594853249218))))) (.seq (.seq (.seq (.w4 48906279422863830 38071910876120410 442414009282790270 59192988186123750) (.w4 169098873628334534 450436333921440562 141806486833019110 44971608480614794)) (.seq (.w4 168960536811091118 103515414232896258 81419426671036698 82404318568188166) (.w4 226098591538427138 279413580787026574 521784867335637142 9360166293411018))) (.seq (.seq (.w4 421866134172147174 91131103674710586 512509310112174790 85924564270514326) (.w4 169805760926521582 98027030200783554 494484324429009390 95075073365446766)) (.seq (.w4 478301574992172346 82546108511752934 341081239546824998 81841351412093358) (.seq (.w4 474502478983673090 380042259350623634 17945148927455242 170086677248028058) (.w4 489289763416775954 521517604579644906 519539037640666994 483889898))))))))
def a6 : List (Nat × Nat) := [(3446,21468303254014845685611619694636216904105436127263),(2041,1563325810487589952593154568534682466656354800342393167903),(3138,2636080920453621305756593103599694654185936177866612252703),(2264,188590164214384099782768279841814808481541889878138911),(3150,182412120149162582860128840292308615512095),(2620,23021148743672781403327945589162672899807837937669),(2481,3345416706014543380971811773743184014435762187),(2604,41875225622203769432982067749354692639),(3192,304926235254289495319405472274342654517279),(1791,37222440787311651312250947423688990751),(2843,2576088874865616672892068024369166),(1850,2497981582823345662578654420156185111618396191),(24,408376062745915938246646887486217378938897),(3699,2609492114463337206973027970635580010350092353),(3535,77077101521116440363786378),(2246,495229517064865056334102921247),(3371,175120051630467305671855588075571369954528995876282399),(3691,253120412472425695589269366440971499672091068084871341377238023888976133939258452240216954567467888640031)]
noncomputable def s7 := ReplayFast.carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s6,ReplayFast.get4 s6 0) p6).1 a6 = true := by
  simp only [s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : ReplayFast.Good4 f s6) : ReplayFast.Good4 f s7 := ReplayFast.splice4 h ok6

def p7 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 129000505007871353 341083137900745470 197811399922755294 169806679726044334) (.w4 81841351412091970 117025701986897598 447911627444128042 474547146407349730)) (.seq (.w4 479568994185582017 518380656283825710 294086807208919042 81982286519417294) (.w4 171503471265122582 499246946157539770 170086969299634478 419619123169395750))) (.seq (.seq (.w4 44968026651034978 197681692111345142 170929482917680482 235671901638565838) (.w4 168960536808338942 106611145028997890 147987949425069758 447911627444128042)) (.seq (.w4 17246271686252826 508564215365571670 159248404745861583 197671839132223714) (.w4 170929500381196050 193444204038263554 508814144623161326 447902380422934810)))) (.seq (.seq (.seq (.w4 193448834263619030 158967599692680787 42297493097615290 197819770604029090) (.w4 171213178670747218 163330951365464862 447911627443603738 232438551662768402)) (.seq (.w4 168968821908510166 422288255544295914 441999240050840890 441296978770729634) (.w4 304772187299846382 494483662936281390 477454444025679982 442036786586923450))) (.seq (.seq (.w4 489852709302637497 197818160095508938 520663515996163054 486324990430228338) (.w4 168960945082144194 194297403586589114 164323509751165203 7812423389352802)) (.seq (.w4 400327787934187554 177681626684926994 197818160184365278 521510711393850858) (.seq (.w4 235671523669389170 226099931333604862 81984309386351390 81278384287451414) (.w4 191193241999979778 43005603340454894 76083238602094 28363210521772038)))))) (.seq (.seq (.seq (.seq (.w4 447195824006955818 170376231067660770 169098873628339926 97052244447009442) (.w4 141806486833018922 44692100598925706 95073351067178298 441991234109650094)) (.seq (.w4 171212310850639250 98027030325172506 91411496286620542 148000559448918282) (.w4 447911627444128042 425388774940194934 104081087128212494 150948547795160114))) (.seq (.seq (.w4 48349359690810486 171212336777995986 339006576969057506 37230780231006057) (.w4 192600479391617778 169096631445561982 81982578514535842 441296063916214550)) (.seq (.w4 289964756360172226 197681000254738626 79308016452048374 447911627443079434) (.w4 376798923386984686 174445922912110742 197677057653678722 43985720164946114)))) (.seq (.seq (.seq (.w4 196687724686152458 505885229362123454 304773931055788286 192600479515874618) (.w4 197385287517942738 239902139413372018 82547053287650574 110413750240872742)) (.seq (.w4 447911627443603738 310869447365560710 66509963094862869 368812314351044242) (.w4 310822095372621298 169804970657125690 103513764965454622 196687724686152458))) (.seq (.seq (.w4 197388654887242118 81841351441194098 224562101375933090 148000559530586366) (.w4 447911627444128042 310869447552997658 346988387066389069 1770439536214126)) (.seq (.w4 48907773999644678 310829086391376334 256218621374571134 239889546501493038) (.seq (.w4 494488018427917582 477454444025679982 168814735604396474 441288397111495046) (.w4 172195476110906050 310869447427301846 367858646820399317 197530779418700129))))))) (.seq (.seq (.seq (.seq (.seq (.w4 276065433341599662 72983612771743562 308989265209655318 362612159852773518) (.w4 54397206402770766 172199217025843250 81841351447481410 171495482598438146)) (.seq (.w4 85784629707479494 126598690224673470 349629273805099202 187256388689265726) (.w4 117735617239391610 109577129378255406 126597977591848614 480137127872369498))) (.seq (.seq (.w4 110415459637863042 81982917864524514 170798611297274134 141795641804655486) (.w4 442664072232247766 17944998325463538 169809265301466886 43994134289126146)) (.seq (.w4 441288397114641278 252553531591070402 346988430022746702 54536286029027338) (.w4 77898206247714870 66219249642834074 59187207208109282 150948917253022287)))) (.seq (.seq (.seq (.w4 76637594853248526 368661857261400290 197808346204931938 169799893562892930) (.w4 161501522990797570 477454426845287050 224549821660344762 168968821823705866)) (.seq (.w4 304771358293037758 325562802519085894 442691889252079774 71002077937206750) (.w4 310824775360249966 367818145235020742 367687492380206726 173601497920111714))) (.seq (.seq (.w4 43989766023090906 172911442864180094 82547053287650574 232441631196907814) (.w4 168819773801436630 307548404009601418 211477931426254 384859330236854562)) (.seq (.w4 192604495005942902 323640739170295702 17949864966687906 177696521607786202) (.seq (.w4 169801585918286962 81278384447623966 494483662936281390 477881462641986430) (.w4 82404318568192238 232435046984529154 508560070691198422 113799137972749971)))))) (.seq (.seq (.seq (.seq (.w4 197392146698146746 141794825714344574 154750169408934618 505895992337041690) (.w4 477881462639636734 82404318568192238 59230818506978562 129695430720953325)) (.seq (.w4 233559898659041514 429742416788259266 346988283987177750 431723780064744826) (.w4 183171075913613638 239894133666678418 477889580153648858 168962207550615806))) (.seq (.seq (.w4 154750169358735646 118997117745957146 82404318568199910 43985677471003906) (.w4 380743558790581118 23167197693815918 417508348649092706 427354539540152810)) (.seq (.w4 518411960163997698 217803300059556690 2193554015197238 70383789737898) (.seq (.w4 81423537227770334 447911898394986758 417508348458637306 427354539540152810) (.w4 195992833354438658 106444170866660126 432562385094249374 13872463418168050))))) (.seq (.seq (.seq (.w4 8796524711974378 177681081301936978 375001611174227422 148000559472513794) (.w4 215976517217487146 132792720347699562 447911627443079434 346988369892541566)) (.seq (.w4 168956696963919450 520382698108301170 103525889737823318 375045742243025694) (.w4 13875843604616569 14145610380553318 390194688796459258 167970323514076546))) (.seq (.seq (.w4 17246933152240386 152776133692162134 393690449645999606 16255186349269586) (.w4 375006658138538426 11482846644615622 168960944708190698 81278384324155674)) (.seq (.w4 477454426845285510 447911898046727394 427355974219669974 450689364591056322) (.seq (.w4 368921897215135246 394312600213728198 170504573127295981 17669699744374026) (.w4 43985621233769390 305337675604597679 284404562 0))))))))
def a7 : List (Nat × Nat) := [(2165,70730425570695507790790728),(916,190836127033990998523000748201776053116697959706386436),(735,38884462631688314104195512863788843039),(2207,1508149235685999643794841277870331120222955489112768446529),(3135,38884462644075876037792963898336878623),(3697,22931130261464230917971314848116760605),(2966,38884462631688314768467463896291614751),(3202,5172640917321295261094795998396493),(2801,10506597689927852907310504820858891),(1771,1998606180956437963711844429607851367451518218009969803270),(2169,14909214563310329088060189847078325051096677407214848977520565468820676639)]
noncomputable def s8 := ReplayFast.carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s7,ReplayFast.get4 s7 0) p7).1 a7 = true := by
  simp only [s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : ReplayFast.Good4 f s7) : ReplayFast.Good4 f s8 := ReplayFast.splice4 h ok7

def p8 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 4860866028836153 35819230764400762 394276080078881230 215968219275274698) (.w4 228634030973196286 305369217880103274 177692986952988337 520951957351105022)) (.seq (.w4 126177036257670558 81841351399901586 132792720347706878 447911627443079434) (.w4 427361003582199810 86242151064737786 86204320917823345 169096640051352506))) (.seq (.seq (.w4 172198353949897226 81841351388367938 477454409664892606 197389479432761786) (.w4 304780498085951958 7365679249165182 443546102514123262 409055793060714530)) (.seq (.w4 174304618499344158 323322731969976314 286755976315998882 379794562922386146) (.seq (.w4 169804910055863422 228634640661939426 231731342161680746 115484838810589654) (.w4 165020733523563450 197669666124403554 75236331885769022 495753826423341278))))) (.seq (.seq (.seq (.w4 232861421340928066 231590608968423894 81984309386351390 235679765606893846) (.w4 81420689599043866 215975345059334406 168828084334696446 318821494865735258)) (.seq (.w4 72834018121583826 368109967012857362 253719831142537210 4860866141164857) (.w4 174170383801712762 126606683176244066 110413814669578178 477454426845286894))) (.seq (.seq (.w4 216253740312768954 77485961733706590 73406632764440582 172205629437970618) (.w4 12180387866150114 241835502892820102 177686913841302686 180601531186086026)) (.seq (.w4 249316999819245022 35819230536729018 394276080078881230 380779029562198418) (.seq (.w4 346988649460995574 228922266315598282 216249741686550386 195986674646194730) (.w4 103517634669129982 81982071708389054 226100030011541766 168969023787840770)))))) (.seq (.seq (.seq (.seq (.w4 460287287211440246 190924050395202787 261141877936952022 362582336508599002) (.w4 216249758970485190 261178849360811522 168818935967196037 80725178715441534)) (.seq (.w4 192321448009575551 412865420119577342 125894835157804178 281129126884873058) (.w4 180355295652939442 18090688213359986 195133500597285490 218502086977856854))) (.seq (.seq (.w4 169945699225508338 168962439501517030 32862716962214054 60589260889849878) (.w4 499258077413378 216670648617862882 31919323134760454 6695341034112689)) (.seq (.w4 233842481890401650 168962486767523906 196374137168663338 132656015753557094) (.seq (.w4 332779712252293774 135185459478467266 16818578898752958 60589260889849878) (.w4 218781710947123202 281098105158570754 332786970654868802 169947653495259654))))) (.seq (.seq (.seq (.w4 232152463671759078 216676622579995294 53698019961017862 173188669958588090) (.w4 363570273347508298 153902441600976126 332779772086263570 173182056040301450)) (.seq (.w4 152212779987704274 216672448053974470 477276981485573638 455357271018636466) (.w4 196543869073429962 168960382183871078 193167423459889822 455357434655838823))) (.seq (.seq (.w4 196543869073425434 169100479708337610 490829547777498006 171212272195146342) (.w4 171070903310824754 361217351900269674 148130254598904390 147706495952424046)) (.seq (.w4 137585903897621774 384990683118769602 508560100527640806 196542288525431399) (.seq (.w4 248476423140742602 165723720675954966 105486164505212178 81983635078713426) (.w4 477888764064239730 195981151323365334 152212780049570374 508558198033028550))))))) (.seq (.seq (.seq (.seq (.seq (.w4 168955490422404763 399349355786444759 50324843104376906 62708565084256571) (.w4 158273128139555442 482241820952039838 81419147498294978 154464120225597714)) (.seq (.w4 222440228417638698 165019302966268022 164319591728134262 470947835985465566) (.w4 184864517517152002 44122574883198346 193985839456000578 471014479828693646))) (.seq (.seq (.w4 482239557321171461 226098900459655334 155170698255742222 83953968549148726) (.w4 81700631064416354 89722904132520450 78616260799042246 137859587756987226)) (.seq (.w4 84808731398181534 508560912259026130 453533520937923679 125189288142639290) (.seq (.w4 481960504694968759 152634391146865386 125189288204898050 455499799952668043) (.w4 477289909594043022 121989335558730826 195981473111421569 236523224533775630))))) (.seq (.seq (.seq (.w4 508560907939155430 196402985648206459 30047589416613615 454235365813955347) (.w4 401177465575115422 491821036663017350 107882498434472178 168960652772184766)) (.seq (.w4 470989844036266686 508560891043054098 148130254924319391 171214372721866394) (.w4 428103775226499910 71741341644021 174167497591821778 149681511029216022))) (.seq (.seq (.w4 454935685726277326 455356712816284350 149959919316055114 80211138622083) (.w4 44977234983453578 279861759239198162 149679058727017646 173611441207971638)) (.seq (.w4 137575471280886586 262129440188503486 111962567274472302 110834227479262146) (.seq (.w4 454939911978159802 428058355929655922 236516571257704678 387948713133149178) (.w4 195850111430505546 361636240144108191 196544290096747282 152641572343579902)))))) (.seq (.seq (.seq (.seq (.w4 18652847706803970 385586502414445246 44969040023328209 418739025333523198) (.w4 196541274775303326 171213131192799478 473946270974842310 174445489120019806)) (.seq (.w4 146020110614631170 223007752414764866 468177873087434546 81700622475530142) (.w4 143766782581476494 236374609898704474 508566663155489346 44978407558914527))) (.seq (.seq (.w4 195988718934499806 95637108403938530 470989844036258810 95672284580610578) (.w4 385586906353576505 164456516414548861 193167706951061386 329542036667302974)) (.seq (.w4 163573613805503830 174167136674580778 164456026731647046 172338296681465734) (.seq (.w4 255798432131655310 399348127530555334 14294898856755830 63695561167405730) (.w4 492592107952258 382327446692757510 48907774045521270 196543847549568342))))) (.seq (.seq (.seq (.w4 196127828475980494 113367519688070338 387948712863666914 107880496925315742) (.w4 470991901165163198 79118755403198 170084727433139506 196123666652663622)) (.seq (.w4 286754992883148003 112533501304701782 143773482913564938 196123688073105630) (.w4 80152441380476354 455356712745898850 163048878253249982 435385188189941102))) (.seq (.seq (.w4 196123688073105402 80152441380476354 87897779390845794 163048878238709878) (.w4 435385188189941102 87897779390845514 451184723293441862 455359169757515377)) (.seq (.w4 48915277544231622 171208071951351810 195842195922422210 44828865126274182) (.seq (.w4 254292977133360434 420044582850203249 470985763804744522 137576192784012034) (.w4 190911771022396178 3976147839866 0 0))))))))
def a8 : List (Nat × Nat) := [(2265,129364397836760034615468177),(1802,316951037953241040086234546182),(3182,4746638504844764905297303816380447),(312,43850312402084961541554657892826140788511775850512),(1718,320295211195262391553741025544824427316870963201056799),(1855,12470985395409440538762),(2273,124527661441531108635418769),(2847,6855734249802914990146880551788561),(3494,175118498617722050770877401136065810110772488417320991),(2037,10425502707184331709038783050801169),(3662,710594988437437685340174471037045491236905),(1567,10587833802973971803701629833052201),(1867,344407132434001139399434272070368664576112),(1167,149916210593220421794209937),(3346,34397912497722150036760779826422882365),(3351,190087381454092025756083741823731581906691358296834064),(1133,344405802516326673560721398561558246809724),(3426,5132031524111147786058237622714507),(3236,89395329312951685804147906088092655692),(866,18910452381233447539549638202278720342534696402976),(3230,1477496330160304700977111389242151007765464746687396904977),(3515,2623812722482887641518978529276828836692060439967737380881),(2756,2819571871134091075735711566258193),(2284,39280164908099709523724620684749449721131934531615),(2569,12053500550348688594207540773395390337168319891367254894567453),(2975,1471291511804620618792020474865534521785684603140686733341),(2739,1471299743073208235850186294231269150801350654462854946845),(341,16070943766154884323085038943155301513888563598190624932962336),(679,2274948267217873913726366962838973437521944593),(568,34397912497717918796410169961124266049),(3205,631422266118142912062102429835),(925,301277248374799869577749526586485464271566653143254546208144863711788191572580425446469666239221183553566)]
noncomputable def s9 := ReplayFast.carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s8,ReplayFast.get4 s8 0) p8).1 a8 = true := by
  simp only [s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : ReplayFast.Good4 f s8) : ReplayFast.Good4 f s9 := ReplayFast.splice4 h ok8

def p9 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 196544066593033845 195841856668512790 157987035988867190 36948085559331114) (.w4 407370555119186602 260717681246933746 42163708977284462 44828865209238334)) (.seq (.w4 435524108623615282 172196438112672102 494355011870071066 236372775800869206) (.w4 80011944496536130 451140016978857798 184865913124761686 193976210139321790))) (.seq (.seq (.w4 90994579870918862 177407118287512514 37512246689868722 180363391534441990) (.w4 169101299916413998 75232143998136318 26108296641054322 295772662993584350)) (.seq (.w4 80011944499417858 90146753023775558 44826176520523034 184864672116839890) (.w4 193975045756753342 193175652760881810 48907800194390034 44830531640165094)))) (.seq (.seq (.seq (.w4 44836892749771435 269587819772816299 71861315378418 480269180924144554) (.w4 218781680744466466 236373905381199130 87895880954354242 196544294220400866)) (.seq (.w4 195841856668512790 151695347978539082 115899845395553429 118966220916724658) (.w4 119841031762938154 94510929603398558 193172783600311014 508415523199718222))) (.seq (.seq (.w4 78612472526604430 190917015257814482 422432593307150267 357830091544268798) (.w4 184868953939842354 461132377837779062 422423715186683626 21887044127764250)) (.seq (.w4 180360732774302290 172192898987524102 42163636325527278 168117482012873434) (.seq (.w4 461413437099284934 461981020248581462 192323281926168594 41588510207055242) (.w4 165446764184670970 196117928418158242 366000682616946690 214701586321835258)))))) (.seq (.seq (.seq (.seq (.w4 171634497589549066 182892710481569574 366029016780190522 52883724403283397) (.w4 353889635431814537 7810932777627322 196541515255195938 352617921126017186)) (.seq (.w4 169810042741404474 196404295538251730 294366257915204318 292103142164729262) (.w4 236652970856752886 350979631598079582 42010709614209269 14291467371884498))) (.seq (.seq (.w4 164040251506524906 490941346887308750 164746998043052854 452272831831674694) (.w4 26260991669507150 440770149241529686 87903852330029269 435386403677737302)) (.seq (.w4 184861772906959658 508560890747099718 453111055034912583 29208215431884214) (.seq (.w4 196123688007042298 417781104688411311 216814529942067622 219067320819362438) (.w4 196412077879269394 478971908554293990 236516562704469762 508562136235455746))))) (.seq (.seq (.seq (.w4 46232284295507555 316739774215432126 358117150168264858 476895033248651278) (.w4 196400451417222726 310402292295074342 170790523853289794 123359099497812750)) (.seq (.w4 417786958837781150 236652576047696902 182928835525285170 198369513467091897) (.w4 58337924786495114 358252407305864482 168817063305491054 77196172414616874))) (.seq (.seq (.w4 46549502339121154 317436461076391433 470699014519589750 196121123954692262) (.w4 46518930398983106 168960592642250098 152635091238062538 167834585421382170)) (.seq (.w4 477455234611878938 83955738147490062 80155581085583770 342591651771913678) (.seq (.w4 103240635100633710 149970158436550946 111821919640030346 46523796725760902) (.w4 196401611023133298 168960485328231606 318564224857868746 417786958837780162))))))) (.seq (.seq (.seq (.seq (.seq (.w4 236652576047696902 152635091238062418 139271987742840114 479005622944993982) (.w4 508560895134210622 317438694598546511 520100651834217938 456628766081617742)) (.seq (.w4 382323443941573490 168819855177746662 177405430337180474 42016121033659138) (.w4 294356269128526451 170790145828134114 188803105276234386 417786958846691690))) (.seq (.seq (.w4 508557476297772038 180358177531275891 370353211453410078 232716543124112906) (.w4 259455613939023874 80723191381955778 173324202125624178 260161251335933162)) (.seq (.w4 108302614900314870 171212439698737810 260194193334665754 357273974998249009) (.seq (.w4 174167497483290234 54396574883058490 116464138306554002 345585758231268758) (.w4 421452270887043746 260159240926341062 18930474587592050 195982190406472450))))) (.seq (.seq (.seq (.w4 123359314244995530 168819739169721886 84800098574865210 108310247135581106) (.w4 166531514751325490 229199609364160366 314059491728499430 78471498567983030)) (.seq (.w4 196547507101702838 293234638062033518 131803408857107230 148834672234140310) (.w4 132647567489829154 112523064461563342 297323120840346438 127162275986869426))) (.seq (.seq (.w4 236373849564451762 195982108863306310 123359971307489738 108310247135585118) (.w4 226382076284832082 508558970981128746 509408717337300511 196126518778333406)) (.seq (.w4 124214687180723662 169807672126278810 18794036224660906 226101687911125674) (.seq (.w4 171634579204676138 86486551789901250 318564224892210422 417786958837780162) (.w4 168817179408010246 113513847931779190 253123272828328482 83952551450457390)))))) (.seq (.seq (.seq (.seq (.w4 508558219369585214 418914250407187535 74804270720942438 174168639835932462) (.w4 257066224631088738 314634527452890306 319409002070610594 253123272832389126)) (.seq (.w4 127170939095295514 123360701496372834 236373823773018450 167692658165226050) (.w4 168817523005393926 508565177178854826 99156851538961947 343190858675981442))) (.seq (.seq (.w4 129129336520379206 195135433327840262 188813155751994907 238906299846301138) (.w4 306778525361574670 453819861762914597 305192656025882250 336298209348752690)) (.seq (.w4 263114439554864582 452693962256757822 401462999312438738 319835698400007622) (.seq (.w4 91974996024434830 236657300226904822 108301438004040386 195982907595625778) (.w4 235357579777746262 182903005629452962 236652726315978270 108302614863219146))))) (.seq (.seq (.seq (.w4 336297380327003442 306707754201716138 81701550395827070 343193779178247246) (.w4 129136908572104130 253091662964263942 235421199970015778 173188691913283077)) (.seq (.w4 3314514385515858 186975738681300214 196545093053789398 238484087201139810) (.w4 195987409115093638 236516562738549494 167692658089988802 168817523005393926))) (.seq (.seq (.w4 343193779178115842 508558352389573398 343626222422625147 188805046923629262) (.w4 152219531782589538 177400173255925974 180360230360655386 236664004738746930)) (.seq (.w4 129133859052262082 91974996097305034 436465291585458170 512642354423498214) (.seq (.w4 7965026991577518 214708960622739626 294321665357060038 374684205729910246) (.w4 82149378 0 0 0))))))))
def a9 : List (Nat × Nat) := [(925,14853370400902424305433204646001416897137650240616819448334337844613488670),(1109,49145847378703123626864319049205493818208568221726),(1077,3310370727713809124716516440667967401024823106386220392478),(1829,2687522945251589139405758149155696045954629648),(2542,47498862043691333460920047533428790585259076662259580424030666998691276709007564621488133),(3001,3187594673044646491808380233848099936352501304367242460497153548879932298297355799388024712970245),(1649,1477494085385133613038092635952108132993292395163838193669),(375,190834208411645915548247655357649283699958389837799429),(1650,168383624996688312178084935114275558792297932788998149),(2493,348491518001368829342677511788763657764922),(3060,156558291928517983810494469),(3213,347125402995702611435649484543428510941242),(3131,47318959159889322772637177296778435784656145227781),(977,23386713743378899230955316533788167752271165497374),(3243,5731637282788139801174883730966643381604048941),(1962,18883802615865221189697680075565817659337733368227669735759917),(1641,5753935299746127767870277390232029527038984237),(2968,36374700235),(903,405594018669138430984417646248651214539036530770821149),(734,49693743190834821340388360833980133858539458641949),(3101,5128631743989529550865),(3642,42012976429466284409888772),(1022,12972377063786445531565735327174114237691681972229),(1356,1094415467957192289694763925643),(626,1280082592805396578292038230030)]
noncomputable def s10 := ReplayFast.carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s9,ReplayFast.get4 s9 0) p9).1 a9 = true := by
  simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : ReplayFast.Good4 f s9) : ReplayFast.Good4 f s10 := ReplayFast.splice4 h ok9

def p10 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 420771398703319497 312508274010827661 222674797135690 272680376235261954) (.w4 19352643787752278 168116227990137747 12174499651822763 23187886781306830)) (.seq (.w4 486718277242400453 237780000322162238 106163932778011194 237642505541454750) (.w4 489849516993254098 272680376549572610 386575878045238518 429180051142286573))) (.seq (.seq (.w4 35678308694170890 44438873748997526 82405538277952957 84656548185454374) (.w4 500958197296602462 168118177817762406 101874277530014454 483084867051261173)) (.seq (.w4 170789596022508650 116464005156419702 81841351412092318 488162549499628186) (.seq (.w4 488198682755930682 6100257173483673 388083789553666070 7813037291936566) (.w4 144995019918086814 145455245881840422 235958642161813786 145080686143936738))))) (.seq (.seq (.seq (.w4 93103030534616873 168534119509331614 478027130750967410 236093980966197862) (.w4 170088506950883898 387701894250015891 111819338366006545 274267366825466422)) (.seq (.w4 111819338357484605 232856227270464222 373201436105186054 50040597639927825) (.w4 264417228492571370 259449957345467861 514184415854395794 222722197226989750))) (.seq (.seq (.w4 350369561560258747 161499259433721886 123500893504997790 168825305457790371) (.w4 350265352737198938 272819623334190269 289330117744991686 272397410909890625)) (.seq (.w4 466729009898259822 163048625195814038 409627225567333082 168821457237380610) (.seq (.w4 487869099785140018 287436025645177402 147708377119395922 143673311553992198) (.w4 147012657141194729 93944766782050166 93992977922329194 386363398585919301)))))) (.seq (.seq (.seq (.seq (.w4 174445614053916678 347706514527138975 214983121471744818 26249034079475670) (.w4 399178575904309254 312518182613751906 54396553226036362 75366417515480790)) (.seq (.w4 174308496827285510 114213104181085571 223850004396154579 485342211962086539) (.w4 82547048860028350 236232175745567010 71054239242811 260717565170887562))) (.seq (.seq (.w4 420186444409701182 49057960416051206 11196560241689966 49505921463681042) (.w4 139826437868555713 404698102148959250 185709161232807430 98838569954255974)) (.seq (.w4 402863966431287954 224408525957567886 167695505744140510 194680799524231598) (.seq (.w4 84106354278348822 85228792133257498 167695566147751662 236369979798133166) (.w4 195956417696045614 332645228113375470 184864611750195854 220893155402659146))))) (.seq (.seq (.seq (.w4 171775230606644018 282820205781914398 8234691742213074 493382271436618) (.w4 338685059941466118 214701595022791346 171071569124595206 168541661414884586)) (.seq (.w4 82547052046033110 99152874206999822 224413142968906790 94369642175731950) (.w4 332120808320076226 401177465581415821 508561762627293094 84247091773615503))) (.seq (.seq (.w4 84282091173253226 185143698696510241 118579329382036970 119277416279249782) (.w4 184301399792493466 46092925620270710 171636426035234042 98169631765764654)) (.seq (.w4 401176984536157490 508561762717470590 76913039605535071 185283065955032362) (.seq (.w4 120123120827569266 153481689421122878 282264290929479942 299565196786341006) (.w4 171495825938522326 147706495974705526 336299446326736142 299610448228063662))))))) (.seq (.seq (.seq (.seq (.seq (.w4 299571875431912965 168821676217140034 337992143473840910 434949532088605886) (.w4 177693540950802434 470564934317189130 171634519138050970 174166677120555566)) (.seq (.w4 222447869065368238 91130322259348030 121823833373225474 140389370632407782) (.w4 140961670776162950 224410184016269246 132648302073032078 504899032012230770))) (.seq (.seq (.w4 85219119813701974 336299446326726382 362584097760680366 53693201032096734) (.w4 137443430975471918 102951261966111402 299575491917714430 235810899609198806)) (.seq (.w4 174165805242192650 222447869065368238 91130322259348030 121823833373225474) (.seq (.w4 140389370632407782 140961670776162950 224410184016269246 132648302073032078) (.w4 504899032012230770 85219119813701974 336299446326726382 195528699082906030))))) (.seq (.seq (.seq (.w4 351613179335608502 78466808543118146 351674995405429166 29354660876850693) (.w4 470566523748684730 336301370743530394 171634519078015646 156434896049084974)) (.seq (.w4 405960100719176866 169109838386629166 122233504489748614 172195209793965454) (.w4 401176537867693970 236381133878923134 477878662287133622 82274623773150202))) (.seq (.seq (.w4 224550766591543642 198343448850012738 309986449403357090 185427419970732862) (.w4 231307179638720722 170792138496742078 509123024688974470 236372870526470886)) (.seq (.w4 294889683689347306 460146516459849878 30057605014949690 235810899667391146) (.seq (.w4 147706495972610826 169103310160606478 308395208351617794 29217444930715650) (.w4 231316422431019966 171212315147180590 415955416488982646 102399500045719026)))))) (.seq (.seq (.seq (.seq (.w4 460145352245195890 171636425955810438 141797123518962222 135884646079992534) (.w4 224561246369941786 137199386796169794 171208441287485005 397521864604953339)) (.seq (.w4 387103978779510402 171636425984246590 508560147798759982 434960145234039959) (.w4 434820932175986690 435236341534626934 460146507591521094 168115124146348466))) (.seq (.seq (.w4 309978503709002606 402021409622135554 171634519078017202 92258635719449134) (.w4 135885337513364354 105487255166848814 410334730999369402 122234234682945426)) (.seq (.w4 91702862653362886 121823833635228190 141798274498760598 401175206766776230) (.seq (.w4 85219119813693310 236375829594443502 362578686101887210 390757643175790094) (.w4 76631564629116602 59602637035122766 70607124766566 173472232507121074))))) (.seq (.seq (.seq (.w4 177833647208734550 231304486981538834 171495825938522326 415920504434525434) (.w4 197953309668214970 235810899667387642 379231689210958602 51728545656516143)) (.seq (.w4 28500224007929878 198376591782124506 499975221090922030 387662307357433686) (.seq (.w4 180079584688280490 168406765224670838 406663989911161646 168821676174807746) (.w4 503352860740096782 444391695892026014 107880462521144150 450433112629252806)))) (.seq (.seq (.w4 94790982750648454 504900041016546078 224410184016268006 477878649355046702) (.w4 84233897409195298 236516201926691190 64259932040575094 75225852304631874)) (.seq (.w4 28921556004700182 231302919188185898 232012821379748574 362575812511996374) (.seq (.w4 174305679333863494 81705012301312071 120126904644871942 434669040767144814) (.w4 247357747298243338 177123448573466754 247388379248530362 0))))))))
def a10 : List (Nat × Nat) := [(2989,3579607193385455951445009838220114194246000654),(2788,1544932114056880829053007590369342331494905693875864985617),(2346,23097932854995948913173898461234593809),(164,85405048904786403241397458235885346830),(2993,24848516369983439541113419935373171486005770960900),(2952,335272134063608185100128941564029067980719928203804712),(2787,128153553299031272254152849),(2746,14433756085128387784528239707079798419302935420957),(315,46952769573248385383794362053708947123445749243920),(723,555407288291988191878207077543930340974616),(1083,2843664909810518293853676951531563497299230766),(3468,60755533040655773189005450),(3110,370272079575857389067802991643140808646668),(51,386130195668004009253954128634532651735886201410953228),(1030,42207532665726421163453681138746474638),(2852,12369358504243873651546892283974241864883623936661359277575398422097567790),(2754,2819571881713372670065171339935761),(1948,71454564539612183517074177646514225294),(792,588079380912522726463430536504492044714126),(2651,1282547894782865559154680217612),(1878,705093644507981334568531583381097859489804),(1582,116745939810118942441540765168226941920220072292630557),(872,3359419565492705393700476619625384300096416868692912996410),(2488,745940990197250584985256607240774520881292),(2055,12756002587618423727467947771017998285802849914128426340614150),(1935,794787731687496779637297774617),(3316,8681319497554024196403322854408236),(3466,68009493759687173298430105),(1020,1053966021353005213),(667,1842095956142842013),(886,1094395518762666722904153235610),(3367,53337869793773568528658464643312222267),(2764,3579503739403761635935231940409725900850020357),(352,794799520116375219458399502340),(1972,149915694025836263833460905),(2338,13624746155),(1678,1176119509295648791376551952442),(1852,2141045784734447933437032542860971589692137504),(2548,29323294675393287884315932332388004607914399760413),(351,53338356504744715946416471577695821832),(3410,296760788081915138780338861561074007097391),(314,943675479949389090594358859635920743938021966088429772480496879673350),(2359,512569140722953648919572258955),(2915,1366762880583378507859318235293),(598,11155894803342715052996534933225611),(3666,76169706198113177305677888),(2750,189218266232149878332441555077078437961760),(3091,1557183097912954651453620515016217902742390512000518324252),(2955,309512212423376514032452444165),(2888,4503207501151283026226626750832687),(199,1550076036641403989314994037295036828112732167),(3089,156560616569594378648764502),(1757,25976305976161300688485768222037445733423918035644715203507773977597710257751597135485773048480661508)]
noncomputable def s11 := ReplayFast.carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s10,ReplayFast.get4 s10 0) p10).1 a10 = true := by
  simp only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : ReplayFast.Good4 f s10) : ReplayFast.Good4 f s11 := ReplayFast.splice4 h ok10

def p11 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 54817266793519989 362611807342626918 247396840205654486 176848892762076765) (.w4 224410029184324462 177407324315518102 247357489875852786 492591993391206)) (.seq (.w4 222446666379888146 198376596076958554 164881185520947422 151976823131411370) (.w4 60457748673005205 215968361201741810 60729074640687326 211976013547162))) (.seq (.seq (.w4 232012821375692870 29493693051378134 177686510200099546 231302949186118998) (.w4 29103529500017474 219205323300086101 64961541758582786 29069040946315970)) (.seq (.w4 198376596075643678 300263442213929787 219200598790187410 314449419752249410) (.w4 330493497616174538 507966867762253370 115343509404322818 365390498111360070)))) (.seq (.seq (.seq (.w4 109821552533121146 487740680613992650 481931497930692846 229901716205146650) (.w4 387356180372855182 105908303709278670 135467707508002874 142782895746657774)) (.seq (.w4 374434572491886350 228353539594204546 229901711807158506 108172159562881426) (.w4 99436680632700758 83054300435142 174599528231015894 141237004000499170))) (.seq (.seq (.w4 460008355672297406 135746042813035898 500816845617826058 214275581326985730) (.w4 481962703800310998 173183486089563990 229897988070512874 188943374685247890)) (.seq (.w4 226801496233719926 18800086780975418 403289292462033078 235107207807834850) (.seq (.w4 139122050408191958 222442449119548190 196647851596124866 268746697264932182) (.w4 214696303426998970 480829631126640602 173184328195183390 214279614425937746)))))) (.seq (.seq (.seq (.seq (.w4 41497894714283522 475918198645533525 281697217011095494 72218068589686) (.w4 213470811600226 281727875324258550 310261559100252425 65377504824462062)) (.seq (.w4 281691410923852246 341925574280418702 196695021856430862 172486099391943422) (.w4 94654999903144718 139124240827359226 58055010788380570 214287499776821062))) (.seq (.seq (.w4 368943332238099866 216531238098113310 99717666848314882 224420624855931418) (.w4 224561869186207914 7362324964513970 344456825969770658 214701586170970514)) (.seq (.w4 453211721181106858 61575007392827450 194149188399859094 195277184369628470) (.seq (.w4 216671902610163922 169801765471490814 135467351152076874 196821384047560126) (.w4 53271503802404622 277471463823708946 67063674523301714 222440885508578890))))) (.seq (.seq (.seq (.w4 195843067868551114 197107982964692994 508560933751820990 348259951108332367) (.w4 161087711752826126 224408714851061646 348291016646898095 320393825155223857)) (.seq (.w4 297564013476257926 171779882206692162 66647668447590686 256365247471752002) (.w4 216421301553306 216531160971028646 197109451841280014 172335053854802662))) (.seq (.seq (.w4 195273696754738750 369787752846665386 401711150752536038 366133861142698302) (.w4 65515150014223806 14144691278648098 172479794540642306 245989465321969126)) (.seq (.w4 161921721029168105 170649240720445558 192463108969403590 30892834369377758) (.seq (.w4 467045913012802274 193317464052008062 191055059720672686 234831011413826382) (.w4 197109451841280542 48907331631120918 196694472263139330 197248853597033214))))))) (.seq (.seq (.seq (.seq (.seq (.w4 155307866506697551 115057421774031818 171776115520377014 280284714730329286) (.w4 350516608618538550 191057039607936214 127723211434956206 7812423333909902)) (.seq (.w4 234834331607433218 216249127504910878 18794469953705474 171072436653200854) (.w4 318139594381111891 99585605113951886 224413100132604642 168961404433405374))) (.seq (.seq (.w4 447480351673137270 66650580469749210 234832411651418194 195842750058142286) (.w4 256394538992605186 314764437405635025 195279164503559634 224553511038027030)) (.seq (.w4 508560839262932922 79455256627816531 194158448588034914 216249127436883414) (.seq (.w4 77477527269086690 216670618559119366 366104476005767178 168825700500964622) (.w4 76388324016662 198235291596567906 388511027552364627 5992426596146786))))) (.seq (.seq (.seq (.w4 453245083396014302 158686773460936950 491397260867604650 155730950855407306) (.w4 82263563877027702 100137774615169290 172481181563685650 216531165141473458)) (.seq (.w4 195843067875760142 168960485293627394 242189553134933474 172196640012701589) (.w4 140682180371616158 99996478781589786 224408959669963550 140717824004921582))) (.seq (.seq (.w4 344462851814400289 58056101638635530 232568701992239506 214277978233451874) (.w4 428657817462052866 270675147268892473 357415653053760806 234404899159349238)) (.seq (.w4 168816139861301770 343753834453313455 259172356330557530 196832216303997046) (.seq (.w4 79307037169096158 214983061303003334 197107188231382358 169102678792672702) (.w4 481678634942891347 81700596755281254 508561762634109002 413287323590624591)))))) (.seq (.seq (.seq (.seq (.w4 47922573167760862 177545850166521538 169096661355135502 172198993690175406) (.w4 234267812393588806 72552316339952138 195842230280459750 500498121587628034)) (.seq (.w4 102398817496012978 508561762900969858 265925904822874143 500397905999365290) (.w4 139556494832109958 290142626962020530 197107188420126038 195849068139713618))) (.seq (.seq (.w4 172616168400947114 61719988062065322 504623860573386870 165449783243774130) (.w4 150955011621459418 341223806691912650 275921062197527678 77475993826693830)) (.seq (.w4 142084757502755214 172909230966773218 195849067937868514 69033737358742302) (.seq (.w4 168116197667844110 14054084529166326 169096657288500233 170929277041581818) (.w4 161501016123707870 139404727867476234 479293759538139538 14144545081728858))))) (.seq (.seq (.seq (.w4 224416188210680618 183035118840125678 216677151021805598 172198916402392770) (.w4 359344580022966262 272262501815747830 17245133505509002 192467030561328662)) (.seq (.w4 160937713943123082 425102413404377558 224411150171050550 173181815347943662) (.w4 188941360348336298 388053447099491670 53839775543003342 211915895277502))) (.seq (.seq (.w4 214707028133478418 65971979916094178 160656754362490617 196964526939378518) (.w4 517145164685447218 18512625827779594 164035562136207850 500397905898312418)) (.seq (.w4 93663983318012230 95915650006977062 85786648125706734 215823440287172898) (.seq (.w4 139123266165484258 235107259394625402 234827287735769622 290142627034770570) (.w4 270241734 0 0 0))))))))
def a11 : List (Nat × Nat) := [(206,1226104198983651113025040595084634677112043892582046318596),(1556,316950433490416809961532858413),(1557,1059748007372928260785797431435),(2348,75442573065329141606620913049003171999),(184,1361810516664262915250434703499),(2590,155351653743868622733172743),(2596,2687561061861451579983154421928996277756936236),(2660,328071418704591154184522577224315434238086),(3424,1477502319028661381236719332315436106426278567140798627884),(3268,176617633944521779272798137578435132155550128140779564),(1833,1025081153760223143524782161950),(294,402598214132300464942496874942174589409504502881689617),(2001,190085827381952469110001945152696094127003084655828997),(2046,49145289811071834099425888054464667055177777512465),(424,1277593111979129104004917895173),(3179,27118630569452043124046085490053190760407925027903045100044312),(2474,792320012116377257125915893777),(2276,42041906565857915537513501899051343984),(1720,167637071758525901272342804454622753267994660085932049),(999,5131999337064667255611055261466762),(3045,36556893682205318681274281595416846341),(412,945824577762743863131821842479),(2539,85742954237507595892582589849659482117),(339,1190974790468175741262194942028),(3079,79758345258442704068789441379020546193),(340,3175716921562305452337535546331946002706348818495695339525),(1533,702422563568616336110231935241644910690309),(2061,268786664031788853337023648878623596831332229154011677892396372313361040488820363124225301554867415908357)]
noncomputable def s12 := ReplayFast.carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s11,ReplayFast.get4 s11 0) p11).1 a11 = true := by
  simp only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : ReplayFast.Good4 f s11) : ReplayFast.Good4 f s12 := ReplayFast.splice4 h ok11

def p12 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 172197585050342881 195843067875763542 214700190691562154 270119280148420622) (.w4 172479502500432022 266357969948054242 341371072568564250 147003233700484570)) (.seq (.w4 188942580345276938 84941965577369230 216671924085397738 197245988887794482) (.w4 341409482414564694 44833134302928325 114634221348918470 214983061339837154))) (.seq (.seq (.w4 402198564042905614 403848707555145081 355156199694207490 195843063392051394) (.w4 214983065635204802 393623090594387982 14575888494953197 44826236525946482)) (.seq (.w4 23726127720765550 214701577940303874 42293357060233178 17240907279836646) (.w4 195849067893297862 440028030370124574 234685781297399994 393617833583913698)))) (.seq (.seq (.seq (.w4 82693309931713 191059324583877842 402169383878591806 214137219080073434) (.w4 234681052523337686 180506246431180986 169106355099337230 216677151044470818)) (.seq (.w4 172198293841973950 403855016067184758 188940999565445554 173320207784023178) (.w4 248059377538509538 57070342466121754 216672035715093182 174309978727717098))) (.seq (.seq (.w4 336298247894927394 248100527532738374 326593756642751321 89726958705248682) (.w4 135744071796208998 146721324915558666 102399749267066966 336297814162475394)) (.seq (.w4 195843063764030122 174024113349572726 242429487315495170 70441331343171606) (.seq (.w4 633651590006318 366984870394527754 46937299145131326 33155384821744882) (.w4 42299185130701070 218781693736978006 214279361017352990 216671962740365266)))))) (.seq (.seq (.seq (.seq (.w4 336298247894927394 234264702841197362 414133280779901450 76083140586053086) (.w4 26389930542827446 14566778869317654 214700190338711934 73259182207342554)) (.seq (.w4 404374399865784506 433403979597419034 346290515018191954 171067785084078922) (.w4 408777680866973806 172615253527046950 214277956563047198 195843063764031502))) (.seq (.seq (.w4 197245988737456130 234405027968001366 149830265929316470 81420779975554406) (.w4 147145521654991138 142218356975407182 386261820482762870 183030845254738894)) (.seq (.w4 269025715877515350 72007338504206 168116184893686434 216256003729987598) (.w4 197245988737454938 234686502944712022 23719457567048355 221597890668167843)))) (.seq (.seq (.seq (.w4 322513176897848638 216249702883722418 78607206632331278 297873731186368707) (.w4 86912209010371830 142218356655065590 90438471448466090 81984025952586466)) (.seq (.w4 81420912738645290 232968087915935078 357444712776542126 197105251220267981) (.w4 198381629745211274 28782364777064366 16818132006404118 59039851300061654))) (.seq (.seq (.w4 353462556381086186 86908055668987190 154745543602148006 172206930705320458) (.w4 197248720581630022 508560890698084034 264657592383209915 13587092693000074)) (.seq (.w4 168676785817723558 90576898241136930 185002080668944898 51863476205460586) (.seq (.w4 40049236448313346 780806084034978 198382145214163238 168117602232506442) (.w4 84940191884972734 57071450335548862 57119755948065970 197104594072971341))))))) (.seq (.seq (.seq (.seq (.seq (.w4 402868359936947354 15558461208989434 172198993736567150 224418778055910742) (.w4 290095624013682110 81990665972023970 479577987661763386 224411180278809018)) (.seq (.w4 473843458986022334 153760179382587869 174590169510125322 77206107049371450) (.w4 215825274302169090 234539748326446562 147004745579960838 81982071943664110))) (.seq (.seq (.w4 479577987897692986 214137343628874538 421162910559311886 59049639231297538) (.w4 150147235751072906 215826266299902945 197107188255625286 363039650732376738)) (.seq (.w4 172621498213543098 195843063532165194 336293600868511426 146628798542186126) (.w4 215827679405615005 196823798047113218 169102768969168578 44968752288694602)))) (.seq (.seq (.seq (.w4 101688481126229334 195850828749017170 395311940442724354 308859583170029469) (.w4 218778661252039330 11616003394312134 336293600762467410 197246693216159374)) (.seq (.w4 172204577354981963 395311940483749310 337001922702546269 174590169531355630) (.w4 453388320713549626 491389521247152686 222442753832058882 173181952967776246))) (.seq (.seq (.w4 197107188255632354 11612215086359114 102392031246357586 218781586147183434) (.w4 214138108242498334 195843063573583830 11661547227131586 47789231775355985)) (.seq (.w4 363033075098128326 172198993742074682 11617442398803390 247071487945252919) (.seq (.w4 404977313599657210 135885036898430658 79309910903687450 195848475489932762) (.w4 223752942160913750 187118404519400925 263815928970941750 170094008758770542)))))) (.seq (.seq (.seq (.seq (.w4 432844972457800858 351863112795646 81700128524535206 172900254655388126) (.w4 196833672182433998 172618865696645818 214138108242499658 421162064450754574)) (.seq (.w4 479565583957688650 81983733894810122 216249127575172394 196801246353101598) (.w4 422706989923896530 473801758986547226 197245988737450314 76981187061078))) (.seq (.seq (.w4 50454396088026518 232992456013318302 214147140429087394 22594196236245066) (.w4 115478607622382882 66083785540735714 404977313521931738 53986035967005778)) (.seq (.w4 211116994398130 365854211345024414 290145384140964514 218781693582323394) (.seq (.w4 214138108242498334 216249127506745302 356845165580431043 172627493868344458) (.w4 197245988831564546 142220328098669910 184973099421210046 172619793005227130))))) (.seq (.seq (.seq (.w4 197245988831564546 142220328098669910 77069290781322363 113369757453855866) (.w4 21746117622043958 351845868832926 232992456059848098 220889886912355914)) (.seq (.w4 336293197101860894 404142333097084758 195850828749024410 71334242249676802) (.w4 301390699417503065 362756801369802754 173741479531982514 271555266557183342))) (.seq (.seq (.w4 308287841211852874 218784708882930522 216671971329774338 73119866224972634) (.w4 51723043517043526 70300151424682078 423141894320362746 478861806038745834)) (.seq (.w4 168819902440871358 69320747742115958 71285082052689930 172618869812959710) (.seq (.w4 220894087373330374 188946097575232390 301434778533834490 418778318778871121) (.w4 214274117062165010 73115524102166530 75365893588718406 456235952917229183))))))))
def a12 : List (Nat × Nat) := [(1045,2687552893589466813731118932559193533874053196),(2877,42207735507157245265938587713495343249),(110,23203847606888823134435111162274819633926296371229),(2376,3345439846212983067566052575530233798104457228),(2992,5152289174612261769661171733430277),(2061,225446880895095636732235250683823950290926910538280836619632254981),(2846,410085487410643757779753755124359555814014138775617608),(2141,3175520846593851160399568351345478661422471502327275724805),(2975,47318947876112409241431383643462228070303143174149),(3241,6125560071594482711352551655350289)]
noncomputable def s13 := ReplayFast.carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s12,ReplayFast.get4 s12 0) p12).1 a12 = true := by
  simp only [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : ReplayFast.Good4 f s12) : ReplayFast.Good4 f s13 := ReplayFast.splice4 h ok12

def p13 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 283939354104640165 35960328864990458 243275836099855154 353941876582470) (.w4 173741479531970574 77759831036331946 81443570255950 308292613138357794)) (.seq (.w4 494067279055625050 142224429866226462 70311288642671698 23855805318628982) (.w4 171212422409816158 216671971329775558 174309978727717102 73119866313050298))) (.seq (.seq (.w4 336293196999496518 142265936403171158 50456754207660509 345158890232783223) (.w4 72141172218463578 44825811703367586 362758300425199106 74807277230032002)) (.seq (.w4 216671971331612198 75366868648661850 171209299951420070 301389337779842810) (.w4 78327153289004886 28816879081166790 332351980670491661 72138504820438270)))) (.seq (.seq (.seq (.w4 242561982773537862 432845681214956910 322079033128847442 34697088884081458) (.w4 33285144063181926 48907078608946806 418905136301409782 214280344699212502)) (.seq (.w4 63688998486218754 73115141968429062 21046789374810246 481255279887286871) (.w4 479577622833334546 458880226993048366 476477309147747410 214137279028729142))) (.seq (.seq (.w4 195843067866716106 408073765745530106 78333196239968258 59886083320166518) (.w4 78325731624562310 512511161191935623 125047876343759366 511091262488741543)) (.seq (.w4 125047086169789578 85786038410748198 475769004493968830 68763051553260794) (.seq (.w4 21052707932153490 69036915636896766 492600536925550 77900568479213642) (.w4 494071737070979234 233842013646954018 224553201918876158 173604977044952510)))))) (.seq (.seq (.seq (.seq (.w4 12739042699314962 423133024756105622 66085448455488234 214134478887651358) (.w4 122618180374566374 194152586147859078 364304204883371934 188941742618519394)) (.seq (.w4 183043738731622138 213406349864986 220889719270744438 123499536240416710) (.w4 272824876515264794 508560199330633150 111818612582679683 356843185386751230))) (.seq (.seq (.w4 171778958985860406 177541310207821730 287879771712073410 112805772137405690) (.w4 183029114419873714 433261902389261610 21048580520219422 216249127699027194)) (.seq (.w4 63689011484234586 301389337779832926 78327153289004886 423177963160410054) (.w4 119280212006604429 71570912030435286 328707919778351086 69315581868708690)))) (.seq (.seq (.seq (.w4 369369569170884290 170928181426324434 354743453072956966 216670618584811082) (.w4 173182798939624894 50034477124621126 196691757681280974 212770926437718)) (.seq (.w4 220889719270744438 216530645430765746 301957926296467574 167972844516082430) (.w4 177548392755041590 191062116403551563 169104143203369474 263788214571045590))) (.seq (.seq (.w4 180501414470290258 359665975541571382 188955774177319174 72217945637226) (.w4 246372048097193602 16679335890982858 216676279054958610 301389337806186610)) (.seq (.w4 78327153289004886 479296151896790982 90427205924229914 195850828749016198) (.seq (.w4 508560104801245186 183039023013865587 317865420734666038 74803729725433783) (.w4 109886113509608950 510108612244087169 23297979504202890 309845664682678542))))))) (.seq (.seq (.seq (.seq (.seq (.w4 364301086748906422 357690093127666738 112804865899306998 479284018488347362) (.w4 224420560729617766 75370223018775998 336298230823716618 69040063992639226)) (.seq (.w4 362896791697424386 216249690314971994 213049866519998 220889719270744438) (.w4 508560933768071346 23301166426010935 185004554567619894 134759042531669614))) (.seq (.seq (.w4 272826766056560586 102260742670979798 216249127412241210 168683167043523510) (.w4 45670025878779110 82266987023370982 490274101465921238 224551814579425214)) (.seq (.w4 362893278035916086 173184018557115226 271414623558238682 109850852038221386) (.w4 301389337825580462 63690248479246166 195838832897099954 196682265787045890)))) (.seq (.seq (.seq (.w4 508560238178018646 269303707734161007 192460415960945862 271555266588780802) (.w4 183041230499812362 109849125171967598 195842827350250746 233701735684051802)) (.seq (.w4 169660891261241438 214274404650920010 214141286205297466 77757477554433714) (.w4 73119724671933986 66078348923966390 72475484951366 196683030495178370))) (.seq (.seq (.w4 508560238178018646 492374834008993459 194151258680533914 321234015281157202) (.w4 53274557835453258 173605668542416802 336298230823728438 69033672991256314)) (.seq (.w4 362896791697424386 216249689993845594 63688998600518662 73115141968429062) (.seq (.w4 508561449037666438 492374834008993459 194152783406244762 22882896588772434) (.w4 173184332337587114 66078640991441734 184974048881218262 194156580515821758)))))) (.seq (.seq (.seq (.seq (.w4 339811376476128002 173604977043116714 169667368224233982 188946677516667274) (.w4 493922134947431171 30329480821806218 281128293418210230 32299642352121454)) (.seq (.w4 77898219147560634 109850787498499618 420599174717052154 51728545472129098) (.w4 418905136301414346 195850841616624646 195283528100550658 213406349995770))) (.seq (.seq (.w4 214138829545349494 508557145480431378 359527153276193843 187121763022738258) (.w4 29907538786714578 180504116024772502 397374053123827290 321236669563479230)) (.seq (.w4 35963606249575138 72557693587761226 77617903852914602 23856020095043534) (.w4 271412248488904798 234123948184902138 272832405147162070 479290714579735982)))) (.seq (.seq (.seq (.w4 78322429150964742 214279360976193566 216249127506745354 63690454593246042) (.w4 185013114537150643 494881520690366 50455938390097926 172194561340159294)) (.seq (.w4 195842754333579338 220892773093283842 273530546780747894 81701550236048230) (.w4 139553462829266234 107468098378993082 508558837833734378 333060242017269419))) (.seq (.seq (.w4 87332784970599542 336438611891390854 75610815140790 359936699863073690) (.w4 330955836786673754 492376027987127894 73543663620011738 214279360991661638)) (.seq (.w4 216249127514085334 63690454593246042 171209592051144166 508560104693503226) (.seq (.w4 267051813141645355 29766552339556946 198242404101985206 183043786170505750) (.w4 106613361430176458 218781676348443138 274438382 0))))))))
def a13 : List (Nat × Nat) := [(2141,10547169944936821951573445610897414),(2977,4237577170254507234502541257422145807081496624),(3006,42207167537763230024264363123298279429),(556,4178671592755965227191584099467269),(3498,347126898519179689964395405511660246786221),(522,154165771615223700494438093600061021700922955083784197),(2093,1000501553736733314916341278974715511302084665226939873123797142048433314187321391)]
noncomputable def s14 := ReplayFast.carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s13,ReplayFast.get4 s13 0) p13).1 a13 = true := by
  simp only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : ReplayFast.Good4 f s13) : ReplayFast.Good4 f s14 := ReplayFast.splice4 h ok13

def p14 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 336298230801572021 294684636266697474 240038616361931277 174450969881819078) (.w4 508570416933048870 42716265532663655 292950667800151650 226804336009874266)) (.seq (.w4 177545308938247570 29907642121524422 196687376794063582 174449307443864918) (.w4 148410934992376646 272824605629026786 301289033248871938 10630841015145481))) (.seq (.seq (.w4 183029106021043026 63685957669821702 171217417591788346 272826177644206026) (.w4 276030164169331962 287180860231323130 246788479559078614 301254424563627690)) (.seq (.w4 172197507630437626 198232194914782882 173182464049362282 261393895172806894) (.w4 633320914495542 379228486344573230 170790450585214142 478582989650987866)))) (.seq (.seq (.seq (.w4 246788479626318550 31179184409744310 301253775762195270 214279373898718794) (.w4 342077148000491010 170086488304194362 112803848003720030 342113169836149790)) (.seq (.w4 87051125296674721 505896224662950414 508561767252431710 180496372138555327) (.w4 185008733668975878 319550478127401050 261425470378278914 196823321006120930))) (.seq (.seq (.w4 169664335901165614 492373528351544718 336298230800125510 226250590172287746) (.w4 214279996631225594 233701744292206546 172197550605016650 493498513449487078)) (.seq (.w4 222450231227780226 128614400010295534 60592649300157825 72986983210198) (.seq (.w4 66358651568460726 214278016672139026 198237078360234486 81419388100481802) (.w4 173184332248725330 73726779412121646 73682081819336885 171217417567679822)))))) (.seq (.seq (.seq (.seq (.w4 172197550605016650 109148710879430922 237086882833565978 508560744799212346) (.w4 169108141957756239 360930198955822446 196965905436185166 170647376765822995)) (.seq (.w4 331660503548237150 492583415253006 67069696118163602 79598064292268062) (.w4 187116493233919454 30048362462647726 220752757413712822 234825689948559494))) (.seq (.seq (.w4 233983206368549398 90157421671026350 222450806753135574 267100088551938286) (.w4 79869828217778793 196686513501836370 195281402365027226 30193901576594774)) (.seq (.w4 267054682024248158 198237078300989570 82264057843749642 81421166155871946) (.seq (.w4 173184332248725330 73688334318549110 508555835755664186 381189271994140719) (.w4 183030355599754850 102251658817901706 295345545833286470 82264431429760910))))) (.seq (.seq (.seq (.w4 491389529895143706 171495478260477066 198235304541755570 508560916554123654) (.w4 241728187748497039 109569780797224430 110271011437218498 81700910252887726)) (.seq (.w4 266360967552764194 183032941291440986 198235540753422570 172198083076232622) (.w4 94095245266946755 500395831448373806 381197866156364810 41027935097783906))) (.seq (.seq (.w4 234825732947514090 214842328165980338 14154380587242926 214278081361281026) (.w4 103944519298946562 163047130414157142 225395677021550418 508557532161710318)) (.seq (.w4 110272746405796103 381193360853246966 79870773514672390 336298187772073430) (.seq (.w4 30329850185323446 79909475165733714 196827396911209285 197113266055095402) (.w4 18796694645835362 65515407681328054 225815922223546770 295343449912573954))))))) (.seq (.seq (.seq (.seq (.seq (.w4 150381294205744482 498288673332073274 110272325549766010 106611140734028042) (.w4 103944520117062622 214279614392765934 195843067875760142 336298230826473474)) (.seq (.w4 278984483489387266 158686416803664474 224410677714040122 141656124018465006) (.w4 163047362185771126 234964314450894842 168820666945050046 40041333780685691))) (.seq (.seq (.w4 170786323245112430 297742419863245662 237217363881826986 119002534068166558) (.w4 91552723400855262 81700622475529914 99856303950727974 100843562430437662)) (.seq (.w4 45541279013505666 29349691413049462 188945496489534910 300406821244048694) (.seq (.w4 97885412529355006 100843635547510230 240177609286060674 118716149764397654) (.w4 144473051671496978 91834249933691182 94649038420384030 258854465459129914))))) (.seq (.seq (.seq (.w4 247920151756218670 22035997951207526 8938357428650298 492591965996554) (.w4 8092407728111638 7811173277303018 19211601316741334 486890461569386195)) (.seq (.w4 21189034358812666 169524921327360138 374447430711738394 188943597983184422) (.w4 38084061279098286 325744847640278430 224552170967339730 508561466329207458))) (.seq (.seq (.w4 487737193124109503 214701088103799022 268285440782176446 372181952461733894) (.w4 169525406669285442 115335533677688787 2609409668620030 432140512201225474)) (.seq (.w4 196826619713632210 919967263293642 29771955402244642 323104641048974262) (.seq (.w4 233005650353004301 22033459457369130 28360139362731406 8092407728111626) (.w4 214704897590755554 177541250113929762 83058397324255 291115733193002554)))))) (.seq (.seq (.seq (.seq (.w4 29780859153613014 198233925801939678 355160713716348395 20196502048023962) (.w4 353417835249714 7951915052761094 198374907945091294 286869523626145182)) (.seq (.w4 188946084745656862 169523495220478850 30648085689207874 185009189207083773) (.w4 30621740439896186 477880066840793914 240177202080724334 485620534107381842))) (.seq (.seq (.w4 105345641553272734 82545030242046062 81841364257933594 477457828564899166) (.w4 37085490005349042 10209522111943410 216393829290153474 219346043742132302)) (.seq (.w4 180495856890877962 508560890828100534 93241676446210139 170645336388867082) (.seq (.w4 49330613580235807 279293758287458302 31328949636104218 101406778631721994) (.w4 196686599338396470 21187552744606539 62705283729141690 177507071827706482))))) (.seq (.seq (.seq (.w4 266066706593161210 261703981824292914 40327163952043258 142078705747559550) (.w4 40371994833785014 62711670239729153 48767040806525054 79307986385570002)) (.seq (.w4 85789202615866066 30475084508108026 40323203850896202 137998435334040826) (.w4 79030110946006462 79452314466588130 508560873512965594 506177660759083851))) (.seq (.seq (.w4 508557532083074882 198382342954727475 500822277848929418 362587318986158010) (.w4 492918415236862 102673506086233646 317730069288260294 84941634986651330)) (.seq (.w4 196971141011814394 508560920866131794 38077803554710343 102673583528281258) (.seq (.w4 266069987886828382 171219518114041042 150523079694026022 168116945125447102) (.w4 466458634 0 0 0))))))))
def a14 : List (Nat × Nat) := [(2521,9776755331338132644082184449671344),(2430,225461243001968368574975968475148368965791500410326975281805983793),(3567,191585237900070463090988521776765831090519787755847726),(913,190833660370839471958510190810025867881020127585902636),(3411,1563309345757916954284115462927408771994097793044549427249),(1938,20006600916786957715399641205889670676791670743087),(688,795408528401377665908456376062454092535926977760246774587502499299356),(2301,128153258137611445594300551),(1601,8744680034976421519495),(567,2297255820222967682556773601128833780690575404),(1768,34231677851281879612867265838751219756),(1106,10993692469035336430463373125173372),(2270,2442212025144060915343770753475467582659690513),(321,2596462902912839802818504759353386),(1819,8417742265519709499576745486164102),(707,298121585100593376477364689851580001402952),(436,6184477024955613426116710633128501651666902931746172065072856839370162188),(1071,7849889266583838693207719735001101),(3572,2271852730206378702227442665594887),(2295,209539693791620313188973915512608968247876162630565901),(1558,3122384753698413270543970121237629573498404876),(263,4549646058696944578798305173491092465580957737),(445,154165040150783905132933120578557898026129089318166560),(722,154165771604119608955935622378693710263590189904691206),(3596,23386713758354813004735078709358789747266852618316),(1892,1557183853327427470346036749168824665232862725707527331846),(2878,97095817856195893273852019173703468606270462608919478057159950352),(2257,105325048186127668097194506619587441630364770065471899746812952582),(3558,3673275272479268652871135908976131503258579356029557718378108265231113713490864709637)]
noncomputable def s15 := ReplayFast.carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s14,ReplayFast.get4 s14 0) p14).1 a14 = true := by
  simp only [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : ReplayFast.Good4 f s14) : ReplayFast.Good4 f s15 := ReplayFast.splice4 h ok14

def p15 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 198241605239912345 174446537103716282 500865056622843350 161642879108846989) (.w4 346005625564637446 233986088566587994 21886588713507318 61575007392835922)) (.seq (.w4 77530602340942 42020759842004358 85782112816141394 214279678799198106) (.w4 216671971330430930 317727999124385474 195840550999232694 79030110946005858))) (.seq (.seq (.w4 174446537103709666 500865056622843350 106330413102348073 81702160094268394) (.w4 405117578397026694 187114027973283958 429889824553383834 174449444879934278)) (.seq (.w4 150523079694031086 79030110946006462 79311581273986518 107291168271570402) (.w4 153758946725662394 289676211612752402 86521010373996098 403288527862833185)))) (.seq (.seq (.seq (.w4 139123296212688938 161076565906885026 353469209477059058 116183467558247262) (.w4 424821754415614226 120685671283627318 137999955817206082 198234170589908934)) (.seq (.w4 508560920858005622 81421114820562279 169096674495239178 246220448650826834) (.w4 7953310966948522 192459784736407558 137999122610064742 177546348255188414))) (.seq (.seq (.w4 198235304520915478 172192319598005607 81417206545328022 487026792350683962) (.w4 224409608412531082 195840808697139026 214278244305802714 120733100675372546)) (.seq (.w4 173192179107181921 224410639362754826 173192152556877942 224420625172206366) (.seq (.w4 62664637400422638 258188795790296226 187111760007074274 356558429349290810) (.w4 46378330479460882 142078705783739870 196827354052105686 198235291601540578)))))) (.seq (.seq (.seq (.seq (.w4 79307973501464506 70591118288390351 35015010991014882 48640695794083453) (.w4 90715221293372162 502659240558922050 173181695011534374 362474819538326778)) (.seq (.w4 170082210335228770 61573327933088774 525163005097345038 214983061299069986) (.w4 216249127514085390 343942757215965906 107603974039615313 488725812843460522))) (.seq (.seq (.w4 501428006582163694 87056769075721489 504617466500946098 286898002234902794) (.w4 191066441476022362 501416010738504410 198370153663637581 58628359066812418)) (.seq (.w4 183034749356803358 167972844655941078 300135340632642330 500117904340495338) (.seq (.w4 90287632261910302 133494006834989370 81700631195750138 110271200588138762) (.w4 171495482339167290 173184448163942582 234975274306091126 224562062596581778))))) (.seq (.seq (.seq (.w4 501380826366415578 169524311375941126 259742186944772011 502646458737035794) (.w4 177542959450372010 196825971141579474 501428006619910874 365465254983575697)) (.seq (.w4 102824349872893657 162344367274923438 174026648459612534 353466868629578458) (.w4 153197285264400210 236791397686382894 196686225657891082 507162217712790754))) (.seq (.seq (.w4 135464155558907858 505884185604199734 171495478048666882 344047674650333914) (.w4 136166687615563330 224562002223501186 103844602081775798 183030059706946697)) (.seq (.w4 450436290929172286 174589907574000734 160521720720592146 227931314007783246) (.seq (.w4 135464765574680830 141654792513849618 401750221277181242 136166687729326674) (.w4 109566653774498594 174318294070142514 150523977422803666 508558769063269850))))))) (.seq (.seq (.seq (.seq (.seq (.w4 71861290186307 196686651168326718 342349100972315490 44827924585064094) (.w4 197250545841674558 161641144041017098 141654792513850142 493511209451329550)) (.seq (.w4 234968411736714394 171495482343626930 508560070462083254 515458552446491163) (.w4 70379508020430 38211699160319350 165020707496854054 44830600362791518))) (.seq (.seq (.w4 49160070224090422 170650937036963850 333342052041429366 153193346706775186) (.w4 147716361463600598 481125687714847374 197244958106001594 195279271744967434)) (.seq (.w4 224562101108806854 508559718236753994 48202600544906495 144476254404974718) (.seq (.w4 150525596793124202 192427741285126706 170645340796162370 187116450197609618) (.w4 70379961622927 48218199865886070 19360628274562110 115480527455195914))))) (.seq (.seq (.seq (.w4 191052478431827142 196824897372490914 183033452500924619 333373151792534878) (.w4 220607501203473781 155450428227949314 48770747397640566 187112949820630274)) (.seq (.w4 196825971039615178 225257241842845939 49224072750374058 447620080844213205) (.w4 118297184500528398 37371702464023090 258188796205925382 344751555582693306))) (.seq (.seq (.w4 157838594455834742 82264629024722814 170648802555017318 91881915597396202) (.w4 81423936457085301 235116652724694250 258189796693315514 37230939155403074)) (.seq (.w4 422285636383478982 150664663321875270 91881915547194194 343473450337510985) (.seq (.w4 494062580442412394 82265878887605830 494109657316931686 447630788197682133) (.w4 273925544590645426 498296155455032806 36241043745346570 401176533681902942)))))) (.seq (.seq (.seq (.seq (.w4 139546036648224326 49190262762835194 150664779288885350 508561767001297650) (.w4 480975342551336311 141657120773970458 240876023313406226 422285636455574402)) (.seq (.w4 113791969672234018 173601193135770822 508559512092611330 21618505462744439) (.w4 81995062893446178 187120298470356986 90713238051818034 115489993872836906))) (.seq (.seq (.w4 173605110116190598 508560147798757562 155445692086520199 115060222078162118) (.w4 507996772879513318 161217303395504234 224549280499306994 407472832490705650)) (.seq (.w4 133916528515561190 81700596766543562 161641925411146018 284791513255229558) (.seq (.w4 133247282411676510 192467176162137285 239889550864879918 284789546978320766) (.w4 198234063215866766 49228144521189378 193317068696266557 295200736737690630))))) (.seq (.seq (.seq (.w4 156047288083619714 37225725269451897 62849302412203206 54817266765726326) (.w4 172207463418112066 240034695221418410 106618369368597406 110271878867128578)) (.seq (.w4 133492001009895690 139542720919834330 173610212532750626 216109004158997210) (.w4 216249200478335870 508564919767734742 20065668699164363 21614575445803010))) (.seq (.seq (.w4 361912161626031138 173606664988987510 327862133389727746 169104867996701426) (.w4 115480527535813342 81703345877360890 157839603676418430 508559739691272822)) (.seq (.w4 225257357495536851 194150889389230470 236938874292735210 227092180714204386) (.seq (.w4 126319775233284390 37230964975670622 174308552650327098 81421844801721158) (.w4 116359638512505210 0 0 0))))))))
def a15 : List (Nat × Nat) := [(3263,34231677732423917997624987844048453638),(762,348489191507637140688121276203220501135400),(857,862822795393459952899885647118732128801672913527768717716828358836264),(3460,85412979671129568009091985754167017482),(295,2423219187772112906),(563,18819063890654554946692093215755859352867477782557),(248,1307319087722577223830697582597),(3700,53175083176752405822758043014400442407),(2443,21559446399632765702539841011987434730104360869893),(3562,23112314198222285446077875809819930032145806204944),(2596,40047780601105862557637012331619803276),(3472,1551060605946263406597433175996140353329809947546601463825),(1746,1575594755102392703542765574260459204066368512977612963857),(2879,14908628191464215073877935601771248580836263226145986514276563745293860881),(1828,17539893099785777680928924102596526445386692632608),(1026,2843689418615718427039882734716403016879095920),(2147,1698581965028539326330850954271347899139701509741249088347711851593760),(3634,207346431277895619376804439029378890329163544070022999439068168251),(2368,380154116710799047927778510970614967088819137895964731),(346,1873451813613272130607046041158791642713759776),(572,941272091226989988168919371138342522495974470958394422865228522380805739286757408),(3540,5050916749138774475864285398491176),(609,23386847580523346008308032307518542443723096596537),(2895,1260298224258792210696351711366),(946,377160961357545359582592206925569384402866252150218809),(349,22747306787935997333946268532156440771563920605192),(826,222991230048697119035587364421544383189549605772914148285904003113)]
noncomputable def s16 := ReplayFast.carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s15,ReplayFast.get4 s15 0) p15).1 a15 = true := by
  simp only [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : ReplayFast.Good4 f s15) : ReplayFast.Good4 f s16 := ReplayFast.splice4 h ok15

def p16 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 154745676738661609 116370238508960026 28373119199686281 30058081705984002) (.w4 191056726228141306 348684757575079398 502367097020683734 85783710578052950)) (.seq (.w4 173463457773852910 30058853809371254 320535460312715974 180509957269948718) (.w4 36241043745344806 499280995678623070 228209657859476998 404275331090161914))) (.seq (.seq (.w4 231732141074881110 216258533715285506 239895327579645030 150662992715652994) (.w4 116746249949221618 157558111572004546 107035672481435950 94228565336329950)) (.seq (.w4 508559739691273530 109708452506406135 225820088726658174 235679624003791930) (.w4 226523917651483022 494485020310054342 193308448730847582 36663277539888362)))) (.seq (.seq (.seq (.w4 148692032036738246 161219515305103070 110272325523410806 81982097498900746) (.w4 157841918732863762 169805099164438914 83296928757518522 404280678327980405)) (.seq (.w4 139264664853090234 508559658172355410 239190669493178499 454101121066832722) (.w4 158828180826827622 258193305654465314 174307431779738626 216671971289929966))) (.seq (.seq (.w4 390909486363153490 329935787603199102 365014605421808282 493794606777270) (.w4 422284721506025482 27233548360427582 273242046497106806 21745434502045182)) (.seq (.w4 41592770384691422 173605011318060410 224409780074386138 214560840246694666) (.seq (.w4 169524917026363350 508560332290594166 197246010446092243 81421552920498578) (.w4 174308964950415314 214594903630745786 422286207768925493 93524993875708194)))))) (.seq (.seq (.seq (.seq (.w4 85924585380060330 38070150045702098 93805390880113682 177546391228849694) (.w4 237220202994676138 239467454431825622 148691649760006466 126351678092413246)) (.seq (.w4 187115015623609289 237220202994929158 228349068184456918 239469434278973570) (.w4 155484947985928514 504058382129366389 83251406545555146 137997652605646966))) (.seq (.seq (.w4 108160902436036610 134630094328629626 237225331091247518 173184448214667450) (.w4 148277464611883398 155450429290910918 508560121897357002 137997829913217343)) (.seq (.w4 106752647021267226 115055437620513770 36245613590548598 133212776698938402) (.seq (.w4 133247815024579314 76242271156813 158696192116855254 401177495674490810) (.w4 147567506560857358 224553511158354778 198235291656985166 132648863640696950))))) (.seq (.seq (.seq (.w4 170226933626249818 242992840865944658 369230016975406242 71423224003150) (.w4 174308634352498018 173184018633003858 187111764546459595 225254699062596690)) (.seq (.w4 174026502275535706 352284211979067 71431765960810 126609397477610578) (.w4 160938220801299194 214287525622387170 222442448833024858 447339525038872538))) (.seq (.seq (.w4 317299838163683846 237074792507053406 173183529022983882 40191046823164022) (.w4 158830916591359174 173605011422124414 81702830196462418 192463113212467794)) (.seq (.w4 234123952526629399 193314006279979946 115066556907193866 343908079640969218) (.seq (.w4 161652005730190454 493508262978720542 174309252991359510 222442453127992134) (.w4 154603388875642890 150663546691717394 161644883715405942 493508262978719674))))))) (.seq (.seq (.seq (.seq (.seq (.w4 493546707361536238 31354985719333465 148270455214902221 493505684955173586) (.w4 451844321828507834 34692042135634914 34727217917527438 124496711766183577)) (.seq (.w4 193317601577209382 187111626821146030 271278748293337206 165019912923715930) (.w4 165065409540202398 183035157715689705 135464954369879626 172196640012832530))) (.seq (.seq (.w4 171496491875371282 508559507801184434 218787530673008203 267483165347092990) (.w4 72028795896614 7951674581123294 379111860513210682 303652802942937189)) (.seq (.w4 115762294700846166 11059461371139502 353379222357390 8092407728111630) (.seq (.w4 436497558512140522 22312400217772770 144470672045015275 183034388742605618) (.w4 398925627018909154 65662480351174890 27663109112136426 214983126044447398))))) (.seq (.seq (.seq (.w4 169805077818316978 22320212927779498 45112264196298158 27695811035206794) (.w4 236798127825821325 173604040675241258 119279029915719914 172198190747553266)) (.seq (.w4 10774606515208758 100844120748005610 10817122267895214 404837258732965525) (.w4 260017764788143238 224411433760924638 185005387730982334 41316276797159542))) (.seq (.seq (.w4 221599574425933282 251432808109643938 10625682581035890 75365726072284126) (.w4 100841290192191494 249743794838115410 198384369967765978 115760125547053842)) (.seq (.w4 195279164402898406 43841104201975054 195841513095762686 282817224878403702) (.seq (.w4 19215797657338090 115762293298402314 221042603171059118 49900706220152962) (.w4 267471598776681066 180501019468437974 218784587442782842 379253143815127042)))))) (.seq (.seq (.seq (.seq (.w4 275646785697155861 142499307650353970 183035063027445322 295487404464346594) (.w4 167981086708935194 171771442702793002 168111610600431462 195843063539892770)) (.seq (.w4 135425235665105014 498565063115607834 100842759349799654 85267253591738742) (.w4 81421574347240805 174307534835222826 498852438245881974 222439712985263338))) (.seq (.seq (.w4 223893679622918814 167695944126635673 95259615197467330 195274156373390545) (.w4 100419224019079934 196689635930214074 226813145013883986 191055463459000238)) (.seq (.w4 427494254886589690 83954054746677486 223850837543553298 173606544662796466) (.seq (.w4 508560890707645122 196681217982241947 141832531201168466 73113921989057989) (.w4 476045840746361406 170086432436458982 502659528707743758 135603089104507434))))) (.seq (.seq (.seq (.w4 224550989976637214 239891161490199286 172197593716693670 191057194400421902) (.w4 195841332712649162 280284292937529462 48911467955164410 85708311574318)) (.seq (.w4 44827409163028746 136167679785907406 163892939278980582 372186303189291614) (.w4 257625300550489518 448465837187864070 508560890775148890 135462325896915283))) (.seq (.seq (.w4 127732299738976554 173607008586508626 195840327717556930 133635169820123283) (.w4 222450282912222226 154428533529842334 293380323352842778 141659598729849170)) (.seq (.w4 95214208923668214 360049542836327870 211696841076722 26529817898188818) (.seq (.w4 196693647468606682 173604955504451222 172338382580427998 142502291626768502) (.w4 476052240389440682 61048646 0 0))))))))
def a16 : List (Nat × Nat) := [(1701,18595471084709408858296),(946,348491185613324425226236856712286601486393),(1684,49511222804376880606429230534489748797814708174904),(2254,23386847580523345440398086013298055562751895994433),(3506,5192923331459046219118077214564487),(222,3300790715286982675192595309720374751736766472),(817,1049848417838419373960239300744),(1070,23386847580523346008308032307518542475059580698689),(246,371618254822885889397330750566877641482276),(1172,13915572118650406645989386324263525905008255475288264921175081906915049529),(2693,3044258634375436632306058321717864291862052889),(2694,50013785547638650326696718216825348101),(136,22016165661307479649054529411463160619698118565905),(605,344404971769114191356410813971051605745740),(1149,139338035848583476233642171),(1590,191583959108419486607669860981748889928381468354109552),(676,532376181240771714880283705483),(1006,313097664906089004024458875162474346283147),(1830,99153502089300830789070756691626775651739451137475533968325017606),(1035,63415968137564067406753322536529193969448272481713112855212293888896025283008293444304901),(465,212285154293480731825682583180807382151376052333154148076564348933)]
noncomputable def s17 := ReplayFast.carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s16,ReplayFast.get4 s16 0) p16).1 a16 = true := by
  simp only [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : ReplayFast.Good4 f s16) : ReplayFast.Good4 f s17 := ReplayFast.splice4 h ok16

def p17 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 214701014957360965 475628360280806650 165477150820472278 162483751898253389) (.w4 26675773440724574 476045841000630050 218783050789492194 61574581960255550)) (.seq (.w4 65513303024928150 169664808366444590 404130251446619914 191056416994433038) (.w4 84095977355424202 133916704606195750 224418168116807970 426933130447622882))) (.seq (.seq (.w4 228361188559098158 222441577013128426 508560212237425314 239331411222108831) (.w4 219173346972354 387802391986898114 214704064575242454 387843941393049666)) (.seq (.w4 7541290481418461 153861490198913238 293653676663314814 121114171734308110) (.w4 395828685121588566 155871701199292690 82264422858297006 165578447588761918)))) (.seq (.seq (.seq (.w4 195278975428006070 30048362176779738 222583151957967710 86910817242387766) (.w4 224553511211701730 119562394629027958 45815269028204186 374721678107284222)) (.seq (.w4 8092407728111626 514899180023382242 191060166516348942 231307828265030582) (.w4 192462181254740267 417083168200010766 169099169773453406 127723069857795738))) (.seq (.seq (.w4 50324984683238798 28399013268751142 170647853591369077 260013190669577727) (.w4 414272876728618450 328557376987665886 165582880084007050 101270563741538455)) (.seq (.w4 348964527561183942 362471288897602350 49893653883852818 70693034459878) (.seq (.w4 514894155121230630 239329350022010342 157564309301041806 167976980670779094) (.w4 177546172186302670 173604925513075110 490546530918404278 188945234306994946)))))) (.seq (.seq (.seq (.seq (.w4 502611434436106670 312933960839661866 312980509803613962 250451923373733133) (.w4 224550040800530746 313883162943622350 224410712183475542 198339093753174254)) (.seq (.w4 16130160101758990 7811190449307670 169101312846274406 395828186883888266) (.w4 171776029588656490 312938169969088894 336298230914687126 132228168308560642))) (.seq (.seq (.w4 25968577160483150 511375683497037950 313366601605520018 115337736890159402) (.w4 134061148733902942 222440653477710122 110129569738985666 188943920444283854)) (.seq (.w4 293558736416871870 509680949704859113 131524828761884290 18793361841662962) (.seq (.w4 183034397367145782 142505402264263766 511375683609106690 237227620407251770) (.w4 496456023655391946 110270306841071710 336298230875098170 150947809043747586))))) (.seq (.seq (.seq (.w4 155870803582718790 284783100185088498 165581033118699234 188943920147675418) (.w4 125940387777419694 257203814181969361 267514943576801682 373455105317612537)) (.seq (.w4 17387614820440514 223433813282037187 174307513558045150 150523977422805226) (.w4 150569448111542102 473657727246739309 193303226039470946 167980043041443390))) (.seq (.seq (.w4 112390702068864310 168819773665907454 382455909179523398 343308374413477386) (.w4 229900517724459686 95786474903121038 81700613946149202 167695570147676706)) (.seq (.w4 508560126272017090 80291022950142495 128292513581176182 322795884437246738) (.seq (.w4 214976648919585578 22172895845750794 775763449020430 489848130747957666) (.w4 58476905405158710 402868372821709506 231731385251599134 11470597440875262))))))) (.seq (.seq (.seq (.seq (.seq (.w4 222437260397318910 275752219951438498 80864955134968870 337279231710397986) (.w4 402867067331088594 55945309917873118 476760020805944834 492604831896350)) (.seq (.w4 14707507973007990 214842336738607518 4448179837671902 387251197545748922) (.w4 224406417003185674 11475373234524938 162345642927002462 344505707090744630))) (.seq (.seq (.w4 60313433367709945 284094183087210690 359233119815664002 56793630763982274) (.w4 172202477224928630 168960622704138314 14144231407030974 80996720264938890)) (.seq (.w4 373453529217140991 138391739363955394 477878276090827538 136027023799826206) (.seq (.w4 82263546685231210 150949896386056674 188945337463674338 342211052239002618) (.w4 380208378748278746 171495482609571246 168819773552007842 80966562495529286))))) (.seq (.seq (.seq (.w4 171489061428594302 511911464560563010 154753918742500066 81983635157092602) (.w4 60310521466390050 196834557039945074 197115146835921154 385974346373857302)) (.seq (.w4 382454569148429550 232996330462451846 231724410324718370 387249711508296358) (.w4 70860564792842 171495482390295310 174444467017028254 191056094838199038))) (.seq (.seq (.w4 386786758164679802 177541237099276194 191056094766250266 112419302400789626) (.w4 29345022932495089 45390432486364086 6834436982019518 39059981352377086)) (.seq (.w4 3745175050321926 58478159431008718 216384569259010778 380214142644584898) (.seq (.w4 231872114141633986 168960472408864354 373483494860591806 164176286915433901) (.w4 478831892736577786 163330835327291130 197108167700849314 58488944473746654)))))) (.seq (.seq (.seq (.seq (.w4 220895049423992046 393157284383893570 50315312144123250 70375234666954) (.w4 222443801598820758 168819773551219358 195843063414063430 373453533357488410)) (.seq (.w4 216575330232636254 54407037596670429 187087305476212118 234262757127160414) (.w4 21327438927337998 162594146572769794 479434513144320862 112666335951526126))) (.seq (.seq (.w4 222441650127968258 287009440903402806 148133518799342906 508570352876991850) (.w4 477463678232475691 81700613884677254 104641571834366942 224550139604831558)) (.seq (.w4 106576726371670366 111678446257508890 111717367359148754 174590071017903585) (.seq (.w4 183036561939439110 171217417591793522 197248613077654307 457328300268783134) (.w4 177545849905293854 336298230737079122 102004650956362498 250309081310631161))))) (.seq (.seq (.seq (.w4 183029105810017106 196691483004316258 198376561659946326 37937872732002306) (.w4 180497510680559906 10238976556079550 188943915749547889 10205991364405006)) (.seq (.w4 157711446534730638 132930807721430750 81982952165019746 132226901212727586) (.w4 168821208184983206 196687712023019522 381755722280543574 508564919499691526))) (.seq (.seq (.w4 131663715140807267 327853204306995058 486750209549314659 97465970006364614) (.w4 84656122820113082 351780338073799634 188955314753575466 133925591048861414)) (.seq (.w4 142933142307015650 97887426539228866 81700622522190378 131663947011395254) (.seq (.w4 169524229747182214 222440825486513622 168824622609929734 161359555980671094) (.w4 250339403952890206 0 0 0))))))))
def a17 : List (Nat × Nat) := [(1175,699663252970860450392982157335926936035333),(1703,812265489718215473739949534751259161569421944606396289400977182228486),(702,15274872471415669604494),(53,130215412931343404075315655927312054815306809763545093),(1581,4178683994220508802683911872823345),(3658,830055597385414214720406049613116031745718904032301367704289137208996833448280069),(201,1732360882731903975609127175042938821059985770248064780878249965494279),(623,27319424253973117788019504088194662784327978506096662085746736),(2223,22016500199713198795684113018481624555221915631660),(1114,10142413105359481413196940450472121),(894,2821372334047513463361600756005986105379094545),(1900,7935212974768462175409751507824837906402147658713866214547482),(1904,18278852548718574748675396969125093383),(1069,3420910223619984527943291021074554822656396726259055468683),(1704,7841246671103467307362919816584488966314650735141621573129363296218243101),(798,190835487247886135587117291453690101908648669401571357),(3654,18819063847097580381609525272272110961965190602781),(2653,12698200571000086448030382496961022931089595015172),(1538,12806752760091668129765236853247093182506612249150725596373021),(2793,85405718206968536197719854427029061638),(2717,402928554112242423829358392251506693013512),(1667,49185614515647033940504718290404540424),(1155,154147487882384119948886206),(2448,39549279468540251196880324183632445486),(3594,2609500285892826722428873359940048652086591542),(759,39549178041634836846950862741262352430),(793,39549178016873315461604258168014225454),(724,32155901947463780343206388100838276483954736619527),(72,386135859633587970779831058482469124301826184221614084),(2712,105734013722213442204065885814459805532699688557083600290635317279),(939,12906984096949883081551011451960425480065879950815869176070175),(1778,2274948268215139832864275067719359500062531723)]
noncomputable def s18 := ReplayFast.carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s17,ReplayFast.get4 s17 0) p17).1 a17 = true := by
  simp only [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : ReplayFast.Good4 f s17) : ReplayFast.Good4 f s18 := ReplayFast.splice4 h ok17

def p18 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 457895184474774473 196822994946295422 132224264210420302 171217417591794274) (.w4 168965360098285062 58478284041005667 10921180563572294 196967623300165098)) (.seq (.w4 196685847737601390 413597621970609494 84796860469021165 319274775752807434) (.w4 165865145312155102 52993671031755342 168960683103687442 177553301677485546))) (.seq (.seq (.w4 72664460634818 216249204815506074 171217417591792742 42715964531581811) (.w4 341787804730856798 180498352550656098 188949950178330142 457754691742139874)) (.seq (.w4 164878990756091354 319264781371642426 177540343764158554 424687124647580474) (.seq (.w4 196692290245822046 174591445091558742 327854578525744618 55108597955278966) (.w4 197108859136837090 196685650209477190 196791204405388630 335449420733551210))))) (.seq (.seq (.seq (.w4 164176299617759950 73497684284426 196692393511949238 174591445091558742) (.w4 58487491679851202 53128404427802122 102248897159300794 196692290434045010)) (.seq (.w4 232716027782309206 168965360098285062 197115808386427491 124345417222264206) (.w4 196691993775248122 354152425268566 180473601633224414 10490064810221082))) (.seq (.seq (.w4 396248243495831494 197250301021457970 171500494477658190 56513203504355322) (.w4 638543838516694 353701364696806 74702437203511006 363463053011925105)) (.seq (.w4 216109004159387258 185003326376552539 295766422762881314 76968146180570) (.seq (.w4 131946547493406422 122480698431834386 70031643001951062 74670495414817514) (.w4 198372992501617350 353173083723778 197104590102922974 81702138681567566)))))) (.seq (.seq (.seq (.seq (.w4 81420397366031294 194150257947128458 188942674820141758 306011441372795658) (.w4 251292079183571646 112673315371556546 171494554902399250 372604388059187122)) (.seq (.w4 196822994703681322 307164985758422266 138571023401816898 83108242224519962) (.w4 81419130339789950 113512869737073726 171494460337622002 187116256963401218))) (.seq (.seq (.w4 10485541203448646 58343856030025398 280857005059314474 112522115244428350) (.w4 513213120913575042 81700596752397306 478018085489675190 113793709060335642)) (.seq (.w4 280857005110966390 309276640655412282 76598790897862854 174445906022565138) (.seq (.w4 188943361955903447 57217947732481398 165864372217910750 271842076220002914) (.w4 384989188410643294 114494664903561994 271876702087091674 98450492612747621))))) (.seq (.seq (.seq (.w4 294497255398639898 154193309719141534 183034521861819226 70874384562591198) (.w4 223564783934969082 242849985897109694 114498242843449930 76779401787021490)) (.seq (.w4 384989416066454338 58619502572148022 112665593061512030 173181557962510634) (.w4 362577298396361906 356009613679855118 457186287323383270 76638337782847934))) (.seq (.seq (.w4 216113548424578322 174445905887042010 172192697534290087 458488946622273982) (.w4 270432794418419169 384991305780241906 400196679780472182 231729598210311302)) (.seq (.w4 177545575136958934 334568893358086574 361908794498945890 125758010648889618) (.seq (.w4 451702842265507066 90849053168444446 170790265834376886 474642464595317442) (.w4 231307647882298642 191051851644961419 83786624880286138 243830982502060570))))))) (.seq (.seq (.seq (.seq (.seq (.w4 125795879256788470 174587261960525277 499420009506903510 336297462103479778) (.w4 97011860233720578 403994186867217186 404037664651547730 403990806872004065)) (.seq (.w4 196824365035361630 76633905375676690 504481393512876226 159953097172393886) (.w4 140249281708233102 22873889988611814 75657264127349770 54535787475305578))) (.seq (.seq (.w4 168674260236174866 231870335833544882 216113548424581878 173184581350791642) (.w4 84655388142154930 196691375412677466 183034337183212886 474612259477985710)) (.seq (.w4 198376080620329126 79483921098807298 241304287244912309 355856356725425970) (.seq (.w4 216109004197803086 471165173066051442 174444827695981917 153760372839318167) (.w4 228212810460502966 109425920934321079 309836478043860266 326596432541201766))))) (.seq (.seq (.seq (.w4 113085842609223510 82545021696413458 90285866970319122 224411098549655730) (.w4 401843483280349422 90708049544812742 91697322067825322 77336741370104550)) (.seq (.w4 80713870887168758 154753879018013942 157698849007024182 157606322529177982) (.w4 171492845543700309 154743370408986890 508559632269643538 257773047504342803))) (.seq (.seq (.w4 81702361984213854 154884116490424618 154461878232883102 355444772991252598) (.w4 87061501894407490 95776364255189170 132648538220071186 183572235980312894)) (.seq (.w4 231307725210069614 41166083041957019 184301374019414346 471792892362822794) (.seq (.w4 232434015937702250 361207984517716431 130826119499954150 81421140425772178) (.w4 155308532202802874 134899474810474794 508559546375277754 148973116201539823)))))) (.seq (.seq (.seq (.seq (.w4 153905138826949866 138139142819484474 149260110446108579 503490858233301666) (.w4 288304879067271466 87049450327578802 138136436974881978 90861769513078522)) (.seq (.w4 132648533925628230 134901038096386346 129940004065315854 262278816188273406) (.w4 149538317004253210 82545021664300674 108584158565961486 151788879603763626))) (.seq (.seq (.w4 188768312837082958 467047674246271414 114636003738977306 281511289800824234) (.w4 145597108707069974 81700622475537602 361206202090458254 44967416417817970)) (.seq (.w4 195138517099156946 475350541477293574 513908094998485422 173602348424696542) (.seq (.w4 137859583382981818 379510300639170306 114671153750933998 158264148462739265) (.w4 81428940074455070 114635402430843154 327855192649699074 168960622689324794))))) (.seq (.seq (.seq (.w4 167689248157280878 411140970392130362 74100625537991174 198383974966298454) (.w4 45674638784403458 61715323878156911 482940697781535390 74100626697160858)) (.seq (.w4 216248435876759318 45671103987652602 368949981157295883 292804716377605694) (.w4 77487332945494022 215968275169884118 52989453382129662 362586300664317202))) (.seq (.seq (.w4 54971293168380358 62135611846887582 215973021382149854 63403632275560446) (.w4 285912084067297607 215685773795079518 81841351447490418 82404318568199650)) (.seq (.w4 508561513573856514 170092277890720843 426651556455449514 170929525868528734) (.seq (.w4 425675138866549202 110413771758445642 109146850799586018 318561802492121294) (.w4 82404318568199650 477454409664892606 117806594 0))))))))
def a18 : List (Nat × Nat) := [(2938,2865926183916142784746529743207148606902755335),(2736,2865926183916142725297904758196634462164590599),(2712,23477667304086722800186198806096178535401072623647),(2582,34894779011852227169713805067744473637696708206599),(3016,12656108448424551288464236448153669847301517135927567800811564),(1882,10160166033060991938766228529817193154746086094292407791024528402093031468),(414,2157969254850731779340706695095636445214353497526806642695),(783,130270464719407738065846412),(808,39280544067047483853352715770560175473910338338862),(1995,163213693303906383076589708),(561,5620122668424927160435394306698666879169921089),(3573,2596462902913688519692825775038471),(3257,314469112138772060618606501895),(2941,5865376413118126087880831561832159593189826567),(893,277703978471339173794290631107499445542940),(560,5620430284017174116287359630615944518634684488),(2389,1262926001072481258845688238060609261883224533538189828103),(564,344185717895128154304401596447),(3347,18481945520140520250666725102762202945412418116494813624115207),(165,21270224100668332259393747153410547759),(1773,10061298321016272663418587726594160),(697,413075536716078972024160525125516385673566833162682396),(317,2141086620612462433928407810562908895232385038),(1119,83912710127539783423727930499023380619),(964,1230588872500152240241711915147),(948,1230589779489646826601206841478),(3577,5542063253087268940724856034828441215476793483),(1318,5152242131075830718852577603960929),(1314,280425904815702002201694026356516329193502),(1651,344186021233513814169890447391),(1595,3046791223719000859672076303858854976214560089441154228270),(958,189339092593515973211699445525704636928152383611568160),(967,76601895303493935278511752110142529675),(2696,2821372339032828349223835422621017189344600093),(2921,792320314938272089629331398687),(2715,344186021233545337717880479775),(450,316951037621276214000441843743),(2641,7464243685181768060641513451249695),(2322,42041906548521312459831374272432439324),(898,175840469847713068449310707494763599379282579297826255585349296517735737883990016393251761835665533272068)]
noncomputable def s19 := ReplayFast.carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s18,ReplayFast.get4 s18 0) p18).1 a18 = true := by
  simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : ReplayFast.Good4 f s18) : ReplayFast.Good4 f s19 := ReplayFast.splice4 h ok18

def p19 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 126493051278396937 490414606625743933 224694386369301614 236524018946215090) (.w4 197108451113636882 427355965588049418 112804088464347894 132788317863087134)) (.seq (.w4 485336443452066058 477454444025679982 126503337725072898 175021736348032957) (.w4 215685619171398570 81841351447490418 82404318568199650 508561513573856514))) (.seq (.seq (.w4 126040237119419683 190634470810920006 485342950697537034 98027030242202378) (.w4 81841351438045678 147987949425069758 198243323101776170 82688971061172226)) (.seq (.w4 426651191619431706 171497453730467326 226664324398127090 160514981827096415) (.w4 114358828324690298 426651268941812686 228353174258391026 171495594069926750)))) (.seq (.seq (.seq (.w4 189370796939325279 289155140886139642 426651294621176850 436082299969285346) (.w4 170791524316296986 161499710395321410 93663296100305574 105344490453405374)) (.seq (.w4 81700918828140842 82122834993678606 228212436770043138 114357267880196214) (.w4 184020113788573114 451562030849956398 186271539948887986 264102819801009330))) (.seq (.seq (.w4 436117488479836774 175573214778952645 175858495064711818 176429566650824490) (.w4 436080444329893810 112803856831286782 104359705992431898 105344490453404630)) (.seq (.w4 228353539222735146 237642445514414694 82122834993687790 508561513573856514) (.seq (.w4 186842796373216151 406248043885169178 177264688579551350 81982346881469334) (.w4 81278384251013398 477454418255088182 237361030659905026 175115805899299374)))))) (.seq (.seq (.seq (.seq (.w4 235811633988575990 215399939708097270 218081240094675622 172053467313018938) (.w4 359803341273892710 285769804760033342 12174288858450074 368954813063299078)) (.seq (.w4 174164881734314218 81990932207307166 81839452945844138 18226035187057154) (.w4 394994331745850054 45680978014055814 215968258078347970 216249200717404158))) (.seq (.seq (.w4 52989453382128454 405827201714783507 405690969548339166 182475764113681690) (.w4 427354616971727826 88456155098712586 93663588157950234 81700918827092234)) (.seq (.w4 216249200764061966 235812501694519910 485904894580857438 329118037574620550) (.w4 96759959123988374 198241794395015866 112805127956273154 81841351428214198)))) (.seq (.seq (.seq (.w4 105344490453404262 81700918828140842 235812862473472270 139553570043140702) (.w4 96666990068828450 96621785733338105 123510187782775046 404693145365580242)) (.seq (.w4 349946270985555838 198243323100989714 88504215887353858 508570202224790941) (.w4 193869380047768031 195695527108217310 358477351157818 388095398850275314))) (.seq (.seq (.w4 215682900537447138 90425453721491454 69034235638123958 368535851870912514) (.w4 82265320780665630 167844910464829726 477454418255095514 508562110591079938)) (.seq (.w4 188388121313970643 14850504871055774 399629318760628650 215972355473738110) (.seq (.w4 235810079189174546 81984025978147626 506444408264657174 169096622703968770) (.w4 172205359014160974 82122834993687790 58623763301872898 508560070322754362))))))) (.seq (.seq (.seq (.seq (.seq (.w4 503219484769816595 291827894907245454 177274154982247886 506448269383373734) (.w4 18226035187057154 368523220294767302 404704810580770818 58630205725547054)) (.seq (.w4 81983355962066194 81278384251013398 139543734484536574 198243323101514018) (.w4 174694826342291458 216249200520278854 85512745342907207 298157572880544582))) (.seq (.seq (.w4 174021923902914842 168394782239961978 55382051091850210 411601274135840202) (.w4 51159801707962298 482940693642543454 413428567986481498 46106476132116906)) (.seq (.w4 216109004197794526 58622487673646962 81703396990060002 82545751841638670) (.w4 402303232667224358 98026588121930026 226522143692359962 132792784687536682)))) (.seq (.seq (.seq (.w4 198243323100727562 148448017815771138 114351883048001629 477992248110158822) (.w4 108442892774090778 229058853354314074 360223444897963978 51163894725021134)) (.seq (.w4 89159902632020458 215682810480241946 236373896851428866 360257907777018154) (.w4 124345035124714701 177123461516440390 132088715194340234 136729113639980166))) (.seq (.seq (.w4 82404318528473702 318561793901922870 139553557452888638 402303232288688418) (.w4 98026588121930026 235671837077080346 81278384287455574 171495228962845954)) (.seq (.w4 394955571213308606 427354539541070342 89306527386800990 215692753324804566) (.seq (.w4 286372818029975042 124345035124714701 177123461516440390 229620232642433930) (.w4 112805127944480766 91974807068281246 488577404299053330 82122834993687778)))))) (.seq (.seq (.seq (.seq (.w4 496317670104568482 81841351388367526 132792784772208934 198243323100727562) (.w4 508560066144966658 89304965337622527 87613744771577458 190352940114840754)) (.seq (.w4 148418674619913122 45675897165917354 112804088574181894 105344868462037670) (.w4 81700918828140842 82265320780269838 145467340648941854 488577404299315482))) (.seq (.seq (.w4 226663048768983746 228210254961514790 477454409664892606 508560147791025666) (.w4 25828617085948027 367970629904310402 114351883048004234 179792672197911294)) (.seq (.w4 182331328351507746 172619827707975666 228347131097318882 81841351402132282) (.seq (.w4 82404318528473702 228210254961522238 477454409664892606 148412915089741314) (.w4 17392309376169587 51163267591640134 172627571336874426 112806381891028450))))) (.seq (.seq (.seq (.w4 82545751779641626 216249200764061990 187508513038743102 191482288610942134) (.w4 412583640504806746 181622259546532698 172619827707975666 81984515603236322)) (.seq (.w4 235671837297543446 81420689527738386 216249200764061958 82695670998995722) (.w4 215685357395847166 81841351402127878 81559867816086118 496323090433645118))) (.seq (.seq (.w4 226660231186288510 132792784687536682 198243323100727562 508562806334101506) (.w4 177833733307935971 177123470172553710 215695166958939362 123497702390837106)) (.seq (.w4 95917754560621746 496325323437836570 402621369214373906 175012510934438937) (.seq (.w4 482941222088283206 169941924140362714 215685357151005874 173178035781971826) (.w4 228210254961511014 138251966 0 0))))))))
def a19 : List (Nat × Nat) := [(3400,41543121496863019226056474929588830224),(1390,66466511454160731100600223804854337552),(324,38690312209622945191387167),(3598,33400098970868801186769294758546440208),(631,8965451518039196902622483631546426),(1028,4766863950466598987704971265941535),(3281,11034158247295438897078571628691472),(363,585355792647670632027482806786646378332206),(129,4685981954811600838687),(2559,175864960255584444591011469079258449886008656546611231),(1837,2620592120951678387031348552461059589222547487),(1054,404097440769440150358298250413630206550997282821636100)]
noncomputable def s20 := ReplayFast.carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s19,ReplayFast.get4 s19 0) p19).1 a19 = true := by
  simp only [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : ReplayFast.Good4 f s19) : ReplayFast.Good4 f s20 := ReplayFast.splice4 h ok19

def p20 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 477454409664893049 148448099461830146 148983634538206617 90008893256965126) (.w4 90429121426426354 81984146155442670 228213029745920278 477454409664892606)) (.seq (.w4 235705342242133506 171494000546357761 108443956876777458 237919333396059366) (.w4 89582158189238898 169523431028363098 345309694961330330 211842849909542))) (.seq (.seq (.w4 60589342015815682 218073114242656898 170082042965334078 292819083058421698) (.w4 46098633677941858 394991454460383998 148412824710622042 427355978514372594)) (.seq (.w4 45670932081087302 112803856594567686 82968986498044054 496318339820488970) (.w4 477454426845286438 488577404424492546 174449384751173650 24147017306640507)))) (.seq (.seq (.seq (.w4 382878186054549506 218360868246592254 232859110613133902 412442903016440670) (.w4 168126243563189830 172627571337140226 488888243940558466 193730970502501613)) (.seq (.w4 188203833844631950 152640799194287094 86061973022511826 345310588308754266) (.w4 12326214690079406 215968782354426446 243125864412420158 248617993767032886))) (.seq (.seq (.w4 488577404358571802 173603134429925226 383166747750896446 52998893930091234) (.w4 169108146127573802 148412837976937310 110412977149916742 198243323101251866)) (.seq (.w4 215681594638407682 360225493625120767 365711489663568270 492587674183254) (.seq (.w4 12321950143678142 25830618568792118 292819083058418402 171067823914560610) (.w4 169108146441496794 236376199207784570 138841950091425562 110412002166509358)))))) (.seq (.seq (.seq (.seq (.w4 168969925523343642 198241794217809906 172619853241456642 18226898508252802) (.w4 166708637112439610 305625391434107146 127582022997182826 181342914578550218)) (.seq (.w4 183034667906310270 124249059714732810 302810641369729753 373875050013725438) (.w4 152639729800383110 198376084959988750 87190999431059458 236380901952657706))) (.seq (.seq (.w4 173188833327651158 187506761030898442 215685434802647350 443303424158012190) (.w4 325177435119359205 226530514608529822 135181018672601386 228212419565263422)) (.seq (.w4 84658884549481246 123928417938684022 132647975554199330 454517643732784438) (.seq (.w4 215685434437869982 424680639074217842 174027189510018566 190777265585032651) (.w4 249077366313393502 249040562766287917 466336160977984478 424688412896074286))))) (.seq (.seq (.seq (.w4 124241303004321286 264521931299689645 68470688930271906 81700867445560034) (.w4 427355978532860870 190806827828319046 113226528885247093 114353253078206998)) (.seq (.w4 132648400755960510 454517643732784438 427355965588051026 198376591777928706) (.w4 30753229846190082 315431940723508970 182330903158786406 178394385238237959))) (.seq (.seq (.w4 81419624250548634 291541145354176786 325148410822337286 182612803242363526) (.w4 135181671274717958 315505177481513390 515875847105098257 132513972633277482)) (.seq (.w4 228353788335303862 171492419929969966 172205277279097670 17808452737499138) (.seq (.w4 198376596217070082 346286705767684098 167690605013828266 62135620805268306) (.w4 372041275097557342 508561504848646970 289147654555602379 124345048113032514))))))) (.seq (.seq (.seq (.seq (.seq (.w4 236372505222777478 176842025138066298 215685434487542698 372044805572341618) (.w4 517398633486422842 81701906706534054 175153205344670590 235819893277528938)) (.seq (.w4 132481602758978882 131950295791798066 177264258991066574 466339004325368742) (.w4 125717789476985390 175021427072240262 131946800714158986 171354616192107802))) (.seq (.seq (.w4 171490719110992610 62277938634233854 124213274059021686 375281673119273822) (.w4 645411220554246 372041275097548518 167690832701364218 52994770746016258)) (.seq (.w4 61854136873332594 145458248367155550 299810062335809538 175021427093474458) (.w4 171494034942006154 163052950072432626 139122320885746842 176138311928583046)))) (.seq (.seq (.seq (.w4 173327367557033198 407651308521983654 18086882894089674 351863205724666) (.w4 62140856054000266 232861627409696478 145458248318658894 215686800334328634)) (.seq (.w4 58622487909963770 508555470412776930 178254614344142887 32301360729105850) (.w4 124345464411326230 477733406458066906 176138311928320942 235812866874750470))) (.seq (.seq (.w4 427355978514372838 52992932305638214 216249204831230422 132648086239688822) (.w4 477888764064637338 121109691196094582 494349763082134646 81420676545581714)) (.seq (.w4 127581533319792938 176522996351700430 320961237600903614 434529303914291730) (.seq (.w4 54406577679302658 172203383413081618 232711226011883514 127585132596107738) (.w4 177547559699028330 45674711760711538 171493068426646442 68755453961245494)))))) (.seq (.seq (.seq (.seq (.w4 173601708631462778 463560684357093142 330384825291322785 123499665152745898) (.w4 401174712505405098 170086608785847634 52992962271977154 94790591896033854)) (.seq (.w4 236523971606547918 176841995308307382 215680757267760402 63826467616002086) (.w4 14860820277868662 50043818956892258 50315312149245374 70375187088826))) (.seq (.seq (.w4 69033849079408858 58622431878518770 216249204831097502 216365756876719) (.w4 336447326166786466 68758718136390370 173601708432885678 232857276368487906)) (.seq (.w4 94792069465314822 427354801712477490 215685606285579118 145453587949099238) (.seq (.w4 120979661046649610 470557770271888250 110412590532863766 396251730730879258) (.w4 17803303014970706 61856022520596038 463530289170688650 175014280387694030))))) (.seq (.seq (.seq (.w4 177545746941285258 215968258078349542 45670932081094514 198376595995689478) (.w4 303057143823276034 17394040233726750 51980278929491586 303118599015564714)) (.seq (.w4 400198114328653897 3731134973944230 375289129225355266 215968257961568782) (.w4 58622487909963774 232716508815361298 52994263767789350 104652584135600655))) (.seq (.seq (.w4 277043844082373346 384988801762268058 367965381098409514 176004145942964874) (.w4 169101510525129634 168966915106740454 173612733755364106 18226898619667294)) (.seq (.w4 198382450117513254 345419127393949698 381479113768383402 211842878613266) (.seq (.w4 60589342015815682 457338153071871262 379369107946809994 168969500262215114) (.w4 463560693098550026 0 0 0))))))))
def a20 : List (Nat × Nat) := [(3473,2799289476341551790215121491714065),(3149,190084823480555613207001235846122487884114473446113311),(1769,544485187172469931137998464479854445559824),(1355,25914131947533045915878077532765466039965356613789862026625040),(941,911162559004888582433947361321),(2241,1440705212846904031518147739014917799916828846227772899352),(882,23203959027575781921701931924528775637962636771359),(1622,911162559004888567040583245865),(1033,71029114840861615252414495),(3404,38884584395479949677134542849885577355),(698,169911102085511668870562639753742002604483033409865249196031344698),(491,7484553329768699918265104191823903),(3017,316951037030858795453593657351),(2153,822024831030662228491582939148),(2691,2819571885945203420095674967121936),(3293,856077866939824108924979012287817380865947754023055711031646255923207)]
noncomputable def s21 := ReplayFast.carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s20,ReplayFast.get4 s20 0) p20).1 a20 = true := by
  simp only [s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : ReplayFast.Good4 f s20) : ReplayFast.Good4 f s21 := ReplayFast.splice4 h ok20

def p21 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 58622487909970805 232714554491602402 508561513573980634 339811411093009271) (.w4 32731862349722314 63263096642677338 16114826863118038 70375187088826)) (.seq (.w4 457328317450618566 58623754728182466 231731350691840518 216249205009881558) (.w4 68764408692943374 66078361920931606 51024822861530594 56094955253204550))) (.seq (.seq (.w4 63087291974616586 426505703638107918 271108603985469862 179234987567156686) (.w4 171497561123001634 119853400159262706 180079506999150894 89972331232957626)) (.seq (.w4 82686966011999398 215685434523595946 474255311946977962 187113074571027477) (.w4 508567956041045018 325045674192440655 119852447963482470 427355965629739058)))) (.seq (.seq (.seq (.w4 505650131312650942 505604914178888885 215685434680743278 179231852594378787) (.w4 505605107188307254 215682127375045462 68758717861277554 169103494796219206)) (.seq (.w4 198376595919675922 84661082330208258 181031079611015294 474397471112508586) (.w4 186420051241541145 301781817409344474 474220475476282090 193035941545448410))) (.seq (.seq (.w4 215685434550594238 98345480549904242 301862248474686981 180501316040732729) (.w4 505604883883963558 216249200717400810 171500378885785958 169105303044691310)) (.seq (.w4 245285777896444642 360509661392088425 232716032118952794 71708101118892506) (.seq (.w4 77622546863039822 54676529258759950 24708678756140566 172619853280903858) (.w4 424679810003437186 45956010497350382 232859539716507082 378795935919844714)))))) (.seq (.seq (.seq (.seq (.w4 75224744155878058 457326921581920258 173601639718001110 198371106953562030) (.w4 71425311523837954 190739681383876602 170365081355753642 63545344698165438)) (.seq (.w4 54958004235468818 34552842296165906 8806459142644242 339823149184784378) (.w4 56083891327140758 171067819619451302 242566342268617210 69174423552329634))) (.seq (.seq (.w4 463524048589490006 52994263767789350 172615923201675302 24313142156923742) (.w4 24288282772057945 71354487743930 58623754541139514 198376591700722182)) (.seq (.w4 463524048589494274 69177773428246434 457375609328306006 73966799365547357) (.seq (.w4 352343033484126 362624133949358518 232716508875133634 15412311923130807) (.w4 71354487743930 69174574044097926 173606282575152918 424675927353001602))))) (.seq (.seq (.seq (.w4 378796567164950022 76598490519245482 457366976742889594 173044441068149561) (.w4 68757665460716218 215682178860397702 52992932304852986 125059097885114874)) (.seq (.w4 183457159657360390 215685434505762202 195238831427891058 125330476824206698) (.w4 427355965529197190 163052950172973174 194153110165337002 508569764419409906))) (.seq (.seq (.w4 187546904965193067 264942146877068598 427355965588048230 453503818068080134) (.w4 183034637787401222 407792436809765930 170091521954611898 168123971709506314)) (.seq (.w4 245285777857000966 181344052745286233 182330989053547602 32347479818703626) (.seq (.w4 434249280716082849 465640409780691990 194153109872391082 126031737636070422) (.w4 215685434680743278 453504689551650674 515878986727764906 407800189233206582))))))) (.seq (.seq (.seq (.seq (.seq (.w4 215685434479543190 372044805812989810 61854136910153650 633600334300118) (.w4 33436352812746470 20069104479174670 216254521841221634 187510836954863614)) (.seq (.w4 193002025356954818 24527355043318962 62284037443498098 173325701116138294) (.w4 73260582188297670 168122489761895254 172207167009665910 32582843874480166))) (.seq (.seq (.w4 61572653335119410 339675195979663030 427361076455997702 307874455300020698) (.w4 62135620805268318 215963292989069298 45671206904857526 354212821275390)) (.seq (.w4 69183829619705566 216104202424882694 217517189842319478 307865607653885942) (.seq (.w4 174450712164630950 198376596258237066 77618445026924546 215682097133202430) (.w4 353701350545402 58618781302195934 69183829325321002 384990704834217539))))) (.seq (.seq (.seq (.w4 167695316777243402 187546904965199603 123077826688128310 32301837380164970) (.w4 486612907857613578 458035921152096374 183035028681594166 187511498304198642)) (.seq (.w4 223575701808559858 200768149801343166 201753337990420046 203020009746404974) (.w4 204287501841536662 206116328982255290 207945967872055022 209916352840406822))) (.seq (.seq (.w4 211323779265271646 212871938883262338 213434910312306598 209776560249444282) (.w4 287894005249415106 212737158560814938 156295322716280714 224694373251617210)) (.seq (.w4 479014620960196882 236515708077290834 336438139628100158 232716032118952714) (.seq (.w4 168117529242442202 486606125933729686 346291172482159390 170086565560648362) (.w4 353959153960858 508570438678283998 179231852594365343 215685881176331574)))))) (.seq (.seq (.seq (.seq (.w4 315331208743858034 228489878736549922 236524006201952538 198376596061493822) (.w4 212035502473418754 508566268078405126 194150258307537247 474358288121928030)) (.seq (.w4 170082249085758826 174449414815942554 424675927353004842 17817437908314638) (.w4 486606972409948810 69315521695388446 645411235627018 56512683959060198))) (.seq (.seq (.w4 171353185820935650 45956010685831206 216104202571679866 199501486636074562) (.w4 198938515207042326 69183829477895478 198516289856672414 216249204830181782)) (.seq (.w4 169810342284867702 174304695924467311 209779184747481814 209493968577828498) (.seq (.w4 208650372575336106 207523682393593526 206679287527315154 205834888366200554) (.w4 204849751716730626 230745483932931870 203583174449764154 202738779583616850))))) (.seq (.seq (.seq (.w4 202175846809409386 201612918330300282 200909252362835854 200487052782147490) (.w4 199924111418136490 261989253588001322 207811303472829986 228775773218869594)) (.seq (.w4 81419130451335522 208368309439509770 458037369470269154 346157865058113106) (.w4 199500670469211882 198938515207042326 373881565463119130 168961992845236342))) (.seq (.seq (.w4 198657031656117002 18230828568614410 212456198952917434 232863216508928506) (.w4 20056421584410118 486606125960724482 60870808537600798 352576335319850)) (.seq (.w4 168122489901090526 396251709234033526 215691571888324626 52989775688697414) (.seq (.w4 56370657688098810 185824194707929206 327709988433627438 168117512037532346) (.w4 70874563855092070 66028826 0 0))))))))
def a21 : List (Nat × Nat) := [(3293,356568746209359629686007242783),(398,1272640747728183815294463238170),(1371,21194004077186375886228940601330468034174595170328),(3369,149675398910806009020039298553773085608331342738849816),(851,22838193420544439073356094076604481434351277768732),(3370,4056868181296221139123629239558172),(2144,1053952825535758481),(2906,63140926262687324456495699754268073991),(1210,762607638596635592363048583188),(109,232759931315925080285485694983),(491,344186021233545344866048385055),(3249,519972726879264929338631780561296986202119),(174,188590163946742485307942601158707916441587837449895964),(229,189338635851905914598276003383412010543123311943319580),(3665,495229517101790056483029090344),(400,344186021233545346515315826719),(3516,2654063660012170287611593406953009984739844142),(3254,2654069104530040995382955165572113774424588312),(1506,18270710828855428354234456355737956326491333820440),(2459,1277586765229207050949467897868),(3614,344186021233545339367148052511),(2328,6860842563086693313959075460702995603744853876991066843521408868655203078556415655960),(503,6288304634823919630221217678745622)]
noncomputable def s22 := ReplayFast.carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s21,ReplayFast.get4 s21 0) p21).1 a21 = true := by
  simp only [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : ReplayFast.Good4 f s21) : ReplayFast.Good4 f s22 := ReplayFast.splice4 h ok21

def p22 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 515876753333228781 97746238269599787 494342912589236738 327757946324978094) (.w4 195279095629951705 24559677718205838 486612907857621034 346536171502506814)) (.seq (.w4 169518960012231730 52004561447097150 216107647034403346 232716517524574878) (.w4 4016148957959686 20056979729090002 173460833446199914 97043384030888051))) (.seq (.seq (.w4 384990889526103374 127581425971301382 186130853999219910 215685434495931598) (.w4 179619878225522546 82688769986333662 477735888944695806 215687418678294242)) (.seq (.w4 198376596044847102 172207167008741378 456873958646163790 195278773566508398) (.w4 427355965598799246 179795467993002683 168681140513081674 171077826760083966)))) (.seq (.seq (.seq (.w4 167695312498528710 486604996528379398 494342912570624430 236524005833378134) (.w4 508562127916045086 114071262805133815 486606448451455478 89770853409428254)) (.seq (.w4 174318753635699397 119840864110848702 186130853999219910 473094188938499254) (.w4 70861447853838006 36100886059104378 52426830052787126 351863048713734))) (.seq (.seq (.w4 172194041589596666 383159699743377122 378797061231814990 232863134979396266) (.w4 216249204830312898 427355974219141898 45670932081087274 463569622270149126)) (.seq (.w4 3167137227548293 102259991179375290 132087400756221010 198243323101251866) (.seq (.w4 488013200320043010 215693994298257266 456954960338302466 456917216012219805) (.w4 287012867868268546 45956066495372830 57363486936476682 52992988135096814)))))) (.seq (.seq (.seq (.seq (.w4 284784822467235126 477454418255089366 195277158682269186 427350777288655366) (.w4 145466340143077362 45951333629206431 351354831383499786 183032224015655354)) (.seq (.w4 195278975677570974 168970247990613390 52992988375750642 145467039786665234) (.w4 477454426845286058 508561513573856118 193588209985827515 106441417678329194))) (.seq (.seq (.w4 228636740810902430 125335646776564074 182612803345650290 81984683146547978) (.w4 95077305713002774 485482897643476290 174027219528130462 635249706480330)) (.seq (.w4 172334903531470850 23024587751369678 63826016642869254 381051940503361670) (.w4 32876010153127258 45950813582459358 390488215625863934 427355974219141826)))) (.seq (.seq (.seq (.w4 58622431839851334 123497702272599522 81841351398724078 81420689611885526) (.w4 82547053539035398 172197447785842982 198242696412737842 463533763612448770)) (.seq (.w4 318949665279774758 319020230122081646 405962368386927305 305902201739087218) (.w4 178387667907710414 171492158173680630 166108950231324658 360502781013604234))) (.seq (.seq (.w4 114070257780859966 193730970422026738 169096635679970374 174449414859459614) (.w4 132082689062277930 81841351452592866 132789073788209702 226109345795082506)) (.seq (.w4 456919097617750378 486464362119239170 226145479414723446 166567149408948689) (.seq (.w4 303787540232480774 114352329698255350 186130853999229402 173606274134250678) (.w4 18226898619667294 166989958531583042 132795541997947162 228642620585478410))))))) (.seq (.seq (.seq (.seq (.seq (.w4 198242696412737842 463533763612448770 396640327969738790 57363486926641618) (.w4 427355965638902254 456909510887409282 424675463903746331 77337098118993922)) (.seq (.w4 368420716476836070 493579853833657 370217094968182470 216104292757866042) (.w4 52989453380424518 233708606432969222 60589595474731138 3173158402326530))) (.seq (.seq (.w4 58622431878788510 3208437410235874 186553259696136277 63126078704127190) (.w4 174034388115587766 306880032920514150 492591947253850 54957991507722746)) (.seq (.w4 66087789263521298 368535108747068986 384424546296076762 226099896994699306) (.w4 215685331668505374 172619853241456634 486459684740990434 166988021501333542)))) (.seq (.seq (.seq (.w4 93663588157950234 81278384287452118 216249200751097090 124345262968181387) (.w4 175997570143556454 169096644327183266 60594908593988926 323245417208284710)) (.seq (.w4 232724175178367065 2786156223735874 193306417258247213 195288707822198010) (.w4 2749636369920558 54407552795870490 218225207699111938 173612733755364034))) (.seq (.seq (.w4 45670932081087326 132086572123226630 81841351439748230 216249200751097090) (.w4 432955431803622026 260998224442368506 194153324618659886 215685357467284014)) (.seq (.w4 18230828515667826 81984262143948290 216249200764061974 492102760021866614) (.seq (.w4 174027219638621366 635249706480330 168534991345876994 172334804743564238) (.w4 396682619210499506 270990259471988126 170081299782503530 171067819466752022)))))) (.seq (.seq (.seq (.seq (.w4 367969903803827990 412446128557861850 215685357480116738 174449415056594938) (.w4 112801653164413738 106611145028997614 81278384287458142 82404318568199910)) (.seq (.w4 443117237337273602 45674411421283838 486464362119239170 1528447999619958) (.w4 169096623107281773 45956217007050194 175719625631016966 175444296706886622))) (.seq (.seq (.w4 427355965585691554 81841351377752926 486331913927079170 171495228962846766) (.w4 457435821972862466 140385646944126726 394562696323204794 459016883946986418)) (.seq (.w4 16826400267774986 239049910384263410 488851711257680006 168959154136482306) (.seq (.w4 53000706235111410 477454426845286306 506036480801450670 216249200361935498) (.w4 145466340143076106 174164572853538259 215541312530350082 172340667688096442))))) (.seq (.seq (.seq (.w4 482952797084124594 774316047146518 18099686180853894 215968258075998134) (.w4 81983884131118962 238907141820320022 216249200772323966 145466340143076106)) (.seq (.w4 17388014482266759 177833870828577082 111258372917101850 113936508126172034) (.w4 176842008253500970 215685357128718982 123497702392541042 106611179388602650))) (.seq (.seq (.w4 148000559448918282 384439020195875114 506036481053759850 216249200361935498) (.w4 145466340143076106 167548204376373366 777558739728006 18097354013611218)) (.seq (.w4 82970120415426486 53000706235111410 105344490453404630 384439020195875114) (.seq (.w4 506036481053758238 216249200361935498 145466340143076106 495481464651495542) (.w4 171069696587009174 18097354023179502 193730558114993338 358066862))))))))
def a22 : List (Nat × Nat) := [(851,1459098900141722466255037568929079751191822000408301469724),(1137,11953036274915637471832120767892414226162280032085220583129112),(3293,42014895170110515059466271),(2266,5040545601556984633445313292482052086705750040),(2617,174240690659743696312622642126398375018510),(22,174245675650106051616662215720651165114374),(1186,2941266343567113442639358407802911),(2296,25914622345356372470748491731815395785457084044014751274229788),(3595,318540519821892233523502741119437629669407),(2731,490979139040794941021539864190814827413889197669338207735042380379033508368647816317189292063)]
noncomputable def s23 := ReplayFast.carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s22,ReplayFast.get4 s22 0) p22).1 a22 = true := by
  simp only [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : ReplayFast.Good4 f s22) : ReplayFast.Good4 f s23 := ReplayFast.splice4 h ok22

def p23 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 443118959474322093 168960451220551166 174457158685496074 145467039786665234) (.w4 81841351402130498 477454444025679982 508561513573856118 390488632246964875)) (.seq (.w4 216258464580699010 277007526798634866 173612733918161114 388764044719362858) (.w4 375981499371816790 172338434103257094 95077062239531534 17808633231510990))) (.seq (.seq (.w4 30763057749885422 492093990571804466 486323796392874890 171504072326583070) (.w4 52994259489200114 145467039786665234 81841351377750754 216249200751097090)) (.seq (.w4 506072343773512578 290978169607756373 500260315596426418 191338459126370906) (.w4 171492119399830818 81983029781272562 81559867854883094 508561513573856514)))) (.seq (.seq (.seq (.w4 125342000107917915 193730725623313758 1623658853111214 14988996078670618) (.w4 399635344894530302 172339713890523170 215968258287678322 45670932081094514)) (.seq (.w4 161500707189490182 463533488651045146 17396522568193538 69313275353568066) (.w4 634995939934218 508561509439047398 182616222133026875 215685434502616362))) (.seq (.seq (.w4 303787076597618051 326727334284044354 215968258078356398 98027691569133058) (.w4 81420689391421722 216249200764061958 492094161149072210 171492660556928082)) (.seq (.w4 132132163146029042 132087697255896293 2042594316850562 72484066756622) (.seq (.w4 62137480157397010 215685434666976990 18226898508257278 98027030176806402) (.w4 81420689391421722 198242898267932934 169111534969362434 326727822726496750)))))) (.seq (.seq (.seq (.seq (.w4 2082460150338622 189377557175541693 172207158674928842 171502835469585870) (.w4 173612733755758578 98027030494381538 132788317863088622 198243323100727562)) (.seq (.w4 181315041687705602 326727622042662562 427355965588045882 81982578514540034) (.w4 81278384287451414 326763862990861570 233709337907244437 216254294488324566))) (.seq (.seq (.w4 362445361414215674 218778150129970178 410039129751103626 2324034772338390) (.w4 417922078353195010 171490607422054082 52989453381343230 326727990194320246)) (.seq (.w4 169096622751941482 198243323042006290 145466340143077378 506072266464101250) (.seq (.w4 194153324696379897 481547110098473638 345306284755462534 24151063264176718) (.w4 172903110684508166 382888030175690766 218074686034615038 167000472852174910))))) (.seq (.seq (.seq (.w4 173612733755627506 45670932081087326 112805536218546694 147987966605463810) (.w4 463533488651569450 153243460512585218 29915227085415885 60589522453338098)) (.seq (.w4 413416374255562194 361731443400841210 171495306140265970 458739857374818162) (.w4 189341107127654386 458748513021276002 1633086154289202 172339713891177302))) (.seq (.seq (.w4 336012598158632286 362610609264080286 61724450391524934 215685434323961358) (.w4 45670932081087274 110412998916506118 81841351447481058 477454409664892606)) (.seq (.w4 216258099676263286 18085297839605606 168968396601240538 72475810006714) (.seq (.w4 216103820172537318 390302090112209154 50456754438482346 174457158685492010) (.w4 153194789784716930 177550076271690539 224692655500243834 234272133266612162))))))) (.seq (.seq (.seq (.seq (.seq (.w4 171490478705416658 145467039819044850 81420689414490726 82404318568188166) (.w4 216249200751097090 18085310724507494 168968396601240538 413416374255562194)) (.seq (.w4 46092440318187514 54537565634105602 28550045654908934 480691500777289393) (.w4 177123826539369710 412713597309097390 70899189483434 169941924175883226))) (.seq (.seq (.w4 486461626100027650 18229944022414594 215685357067371794 198241794217940986) (.w4 58667868298876930 370083964177688921 30190225149734298 427355978514372610)) (.seq (.w4 412149736860357470 173601481034237182 334862205306082058 465776260533389754) (.seq (.w4 486465710644595582 81982578495917122 81278384287451414 169102691660805378) (.w4 334852829207658998 187538164460489146 90438682023627646 198243323101251866))))) (.seq (.seq (.seq (.w4 189048791271938050 285887238942831034 500255716909585146 349817155778450690) (.w4 429460538068636894 114077954355565534 44971299466709886 81841351447480842)) (.seq (.w4 477454409664891862 488021910534297090 87614831453736778 508561496662414546) (.w4 34279901543312323 48208325849715442 171212388229916026 462294047074235218))) (.seq (.seq (.w4 174318645906055101 17245876520690998 143486798012682950 238634706697304182) (.w4 232722543263294770 178954792618105274 114077954509837346 462257952374469530)) (.seq (.w4 188242113800779658 81278384616837982 112803856509241618 198243323101251866) (.seq (.w4 48906709295372290 410743732390920194 465774920791954206 58622397479330574) (.w4 263088818116827122 263146592569593418 88608295821587221 263123721851570478)))))) (.seq (.seq (.seq (.seq (.w4 112804466425666590 137716011284107346 187402550945417699 215685881104637234) (.w4 354282028784359418 193589897793306870 262131597520082250 137722831660059066)) (.seq (.w4 170939871595039938 262131584635180014 179550053595679162 179525653762610149) (.w4 114914876150722478 54958008561378946 232861421193463574 216249200520534486))) (.seq (.seq (.w4 228630809452548958 75225680059242858 315745927751073794 215685434483869314) (.w4 179195062697012634 215695188629850414 193564219424183810 262973879108842402)) (.seq (.w4 114927146774633766 228916502185185986 187395434176091495 89022342705681578) (.seq (.w4 3026202070299670 216249200351589790 228916502087144286 44978205341319570) (.w4 171493927457727246 319971935050864626 465072584768850658 262553814137639674))))) (.seq (.seq (.seq (.w4 34556596215160090 58626799701009286 110415141811852102 228916502089370338) (.w4 191861436648992154 194432484698555554 192883921530325970 464791042284007366)) (.seq (.w4 186550214537979182 81982346515649826 81420912752789782 148000559471331590) (.w4 48913263044528426 315745927751073794 215685434483869314 508559116957855130))) (.seq (.seq (.w4 186557305591729111 459159309213043582 81982578864756734 216249200764061974) (.w4 412149736814753118 488012496147121406 173609328079212362 500257984450990858)) (.seq (.w4 266773459776682102 262981837694897622 319972222536977390 465884297249231626) (.seq (.w4 190353017236556638 261674201645653298 194575434020229042 190217038642976155) (.w4 194613504610470894 0 0 0))))))))
def a23 : List (Nat × Nat) := [(812,5062854485286429272776547124074432688265674798),(1376,526790338588126192878220578446648096948252),(14,615301641447679225998717648956147796115484),(212,21270224078382086526561048267543928873),(416,4722938502151238426655),(2918,38690312209619096900591647),(3309,579423643323190137381418532895),(3284,49329248651406706119120650631466853824667748474912),(3554,21376769807230866596542780429866629273197599776784),(1869,1064691002596498631991097630865),(632,15130218803462953838506456324640305949032905707313690865957087749753323560),(3489,2599428236118288274557086062019225203600293683136234323997),(3262,21376769770479207691758538425269486038767607472144),(1868,435976929300363427567264712979684771267255440307823287642727744905902713487528171020996648988),(1382,8318051753386392543842040514519590015112482159827560667431313819070042748327574224940)]
noncomputable def s24 := ReplayFast.carry4 6 s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s23,ReplayFast.get4 s23 0) p23).1 a23 = true := by
  simp only [s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : ReplayFast.Good4 f s23) : ReplayFast.Good4 f s24 := ReplayFast.splice4 h ok23

def p24 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 34270744657335705 350514186158936818 262973148821266138 171222421473133438) (.w4 110411040034207234 81984515533244938 216249200764061974 480695877454869430)) (.seq (.w4 44978205341320558 171493927457727246 488012496147126258 170935980478806134) (.w4 286511493748694990 48207977957107085 171213736781355822 90989751250551678))) (.seq (.seq (.w4 459161216178914530 258751299280901010 175010882936836022 161499259361763278) (.w4 140106667257565266 81278384287458142 171495228962845954 140145936230846446)) (.seq (.w4 113373339493407773 175714033549644666 410757626390188962 172204894814537070) (.w4 488014098000320874 110423405211104606 198243323101251866 173609328079214594)))) (.seq (.seq (.seq (.w4 508561496263955210 247488675395188063 215962597534280074 315745927765235710) (.w4 215685434483869314 17241616078514571 102671676859523951 319135361117656074)) (.seq (.w4 216249200717404146 119426080917796982 170658374917787094 192459789094684002) (.w4 171212663059844566 81702190208320766 82122834993678606 114925128066335210))) (.seq (.seq (.w4 110411040034197182 81841351388369674 215686800306418946 370221874304888690) (.w4 61575007294138518 48906279397819914 114925128066339850 174457158685890554)) (.seq (.w4 173601481034237182 98027030242202378 81420689391421722 216249200764061958) (.seq (.w4 365576924277944111 54396918369429918 427355978514367894 58626799701005150) (.w4 50355418656215878 38250620144006029 50324348703147373 173601481034237182)))))) (.seq (.seq (.seq (.seq (.w4 336549216920343306 375278460536030634 59051937380504278 85500058225419354) (.w4 183032228628336098 187111450729195242 194152783463395118 494495379978394782)) (.seq (.w4 157419397008002942 81700622489947838 82122826349611306 81841329898981646) (.w4 198241794461349378 315745927529699330 215685434483869314 171772201702111350))) (.seq (.seq (.w4 72316952577962 66651735979927978 315745927529705330 215685434483869314) (.w4 216249204830179998 468872171787819451 231730105396825246 455217890801946374)) (.seq (.w4 107889533466643938 177546107724302698 315757596976551310 215685434483869314) (.seq (.w4 315291289119429278 243842058974071142 83824260513991306 97292231403836062) (.w4 143486188226546258 102390725540645594 97042323201495115 266769187269675719))))) (.seq (.seq (.seq (.w4 172337399133705478 84098365423160006 187818656160876826 416520424635962530) (.w4 84656723922723450 215976036279717706 315749780115363330 198376591721435974)) (.seq (.w4 90149579204270082 384994840502667994 97792890100060938 85078704487740041) (.w4 176840122608301119 97745469244519486 384994840502667778 494307995677168394))) (.seq (.seq (.w4 85090833782870554 175995121965272058 171491380664800466 263920727512258546) (.w4 169109078262100782 137715100999955442 90147702252311594 315745927526685114)) (.seq (.w4 215685434483869314 216247954963632798 231774978939492930 107890371048845961) (.seq (.w4 85091726800391650 315750325594690646 508561496369075014 469442878700950931) (.w4 181064313003642698 31469077229548522 135326312927140282 171493927457727246))))))) (.seq (.seq (.seq (.seq (.seq (.w4 135369799436670962 181486538263436637 248162449299542898 113660817530392502) (.w4 248205436499727626 378096526106499514 146872104387936694 486602359377431046)) (.seq (.w4 215965805711930310 58626799701012338 198376072033932102 135369799491457402) (.w4 171503505286042889 191593233180471154 469438377293849594 427364465327023458))) (.seq (.seq (.w4 215685434483876622 146862324773493294 486650570659268882 190071168964433069) (.w4 13299956835100026 215690090233799010 295765056791064434 216249204831099326)) (.seq (.w4 237642445527123310 81701369820809734 337564540767155142 300691384107347874) (.seq (.w4 179103806373834694 215687453132264662 232716513229614962 48906803538368006) (.w4 466336160998824494 487454180257340003 427364233461697382 215685434483876622))))) (.seq (.seq (.seq (.w4 81700867431400814 35260132543935430 360795929600272066 178254571058041750) (.w4 272682167393256398 175853590117950818 486614136181429158 484211836331036086)) (.seq (.w4 232012825668557358 378096525994559254 494520409458318 54535783213499926) (.w4 365567303188284346 72475774102350 232722478679786902 376122954318157318))) (.seq (.seq (.w4 58626799701004038 157421462922531654 508561504961761986 111970985410332187) (.w4 153061474200004634 385271367699074178 84797805278737422 177546107731774458)) (.seq (.w4 198241794199852430 215685434616256514 105630767231964631 151224997917831138) (.seq (.w4 480269163727490106 87194087589885666 113659809131728002 110177789094725994) (.w4 413676938171724781 132652343787981882 477876708091441122 401046129853663514)))))) (.seq (.seq (.seq (.seq (.w4 468165748326609902 167695308162403486 236375211094776278 215694402295110210) (.w4 401010577452501354 114926434002082034 198376591840712698 465351166199273474)) (.seq (.w4 508561496386636138 494345403882714027 41733873403630870 337569562613453562) (.w4 465354185370442542 168815989960283426 72475774092654 198381028423566742))) (.seq (.seq (.w4 315745081459808258 215685434483869314 452837953959344246 189368065241453142) (.w4 185854129338004306 173606274083402582 508555440506869254 102671676836197207)) (.seq (.w4 429470184721290458 508558395371231218 112665283997511599 429466182044693510) (.seq (.w4 108311608562355370 190222583444214994 26107467681040814 54963991477683566) (.w4 390055751067701946 376122954333499250 216249204771718398 171498265336158202))))) (.seq (.seq (.seq (.w4 72475774097394 157419010493711766 26147286466627202 169521764755518429) (.w4 123226324083118782 244826873489328394 176279019622437754 34274794974021378)) (.seq (.w4 350515036348291102 175997625978390434 196681436858495978 168674616439932442) (.w4 59041049606946830 69043156572121238 66078198550562158 168815143766001046))) (.seq (.seq (.w4 167694771348508422 215968275255857530 315745927529705330 215685434483869314) (.w4 175724775297945979 193553362019095458 334892883151237062 197671645826320826)) (.seq (.w4 111794772594340610 87612374635056750 168969375868588274 361208499146953474) (.seq (.w4 429465103689911306 459443275429385470 488585337459511046 349804519970772978) (.w4 70800545612098 455062350 0 0))))))))
def a24 : List (Nat × Nat) := [(2035,3359469699565712734800330673157989208826933627733577818141),(2658,911162559226249494273817042973),(2267,96718788228417419527577629),(885,1337036905024550946210565169321),(357,155351690758981998845616157),(271,686086688452699541670430708553388439052329),(1732,732326537731690299030372046783458226683948),(1042,6021507494125312324991510512302576571847016476),(689,225454815237520141670809139380871259438066518274796595741291446300),(3343,10953006325961121306314905205432348),(1380,318541518020834385432111497177785059082268),(1646,66465476949764093437778383470969716752),(1763,145079400388508197552652445),(3335,554657892653086475091712524332),(782,1471370838734686858301929252328483030038175814753379008556),(3323,163894165998386558356225458025899917206671660646088736),(3326,12053469902682737791431896134672038308924394148191891217547296),(3306,6626465156523860663046756859256599513280838971911656771931822857465888799),(3321,92570027376229271133322706175055344318653486894831107995068506128),(1118,4746400798292112020288225730093072),(961,36225661839146455567924586367536168976),(3471,3721727926614263078903602384847408600434676091178404557414745058101020696835078997426710547365899)]
noncomputable def s25 := ReplayFast.carry4 6 s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s24,ReplayFast.get4 s24 0) p24).1 a24 = true := by
  simp only [s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : ReplayFast.Good4 f s24) : ReplayFast.Good4 f s25 := ReplayFast.splice4 h ok24

def p25 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 373743138510681661 130537462950068714 376135508382386458 216249200480683262) (.w4 172203228603387519 170082214724185326 400050569326697338 3026201821128406)) (.seq (.w4 373742971453901086 168815143766010250 216249200717404154 462111545226494354) (.w4 315745927513838394 215685434483869314 36815954086180982 429048453295576018))) (.seq (.seq (.w4 427355965584769458 112663114869578330 178493759236016402 403577849690927066) (.w4 198241794217546810 91979145077659650 182234094498286186 122657928908703073)) (.seq (.w4 15134839953238926 345302865802629818 217228328310866606 285779506802399282) (.w4 168967378880112706 72475471188738 466336160993325902 91411496286621110)))) (.seq (.seq (.seq (.w4 482955262043556106 283376902208160206 368943332238110822 44976874102527998) (.w4 215685434483876622 181764255235910218 198243653897891226 181486560127948802)) (.seq (.w4 182516858287102510 182471314072352825 427354539662316574 171493927457727246) (.w4 168819421364426738 227365957755968046 187678051627907034 331228288213390570))) (.seq (.seq (.w4 173184444108706570 237501708038380134 81702593872726478 151367728288707526) (.w4 198243323101251866 466584579054704642 176138333401844886 173464114942129754)) (.seq (.w4 247502307584715710 427354539667960790 462111545226498910 16269918467856942) (.seq (.w4 283376902208295766 368943332238110822 44976874102527998 171493927457727246) (.w4 488293971096049650 157420165884089858 90999182739880054 506448471246836630)))))) (.seq (.seq (.seq (.seq (.w4 393999892355416566 266775462348532058 174305348739335038 77489291163017078) (.w4 380920750414168526 172204852208019702 216109004154287670 174450716218306418)) (.seq (.w4 462111545226495342 315745927513838394 215685434483869314 235812862473474750) (.w4 81700974671632990 378349178947580870 166427519718328106 427364323570949854))) (.seq (.seq (.w4 173609327804879710 235812905402569482 81703203810777694 64539684812731334) (.w4 278031987223237458 251013383309955134 300974190967458150 375287918145508038)) (.seq (.w4 166855916958984526 81700867347124302 237360970550162374 174457158686020290) (.w4 58626799701005058 173184061618328390 431259284477514106 84518692618967414)))) (.seq (.seq (.seq (.w4 375279405438798926 188945663845537742 490687178223597114 427355965588058742) (.w4 454552188174276098 84667126346359833 402727235889730362 216249200781630014)) (.seq (.w4 87190999511931222 161365625059129462 108722297578140994 183175405393482794) (.w4 59050786102784310 372043675864607146 174450711894889990 215685499040761086))) (.seq (.seq (.w4 454518932416172858 228212436770043674 51128011645981450 137720976162891054) (.w4 182330950395827242 198235334545577046 189332671626418178 188240215626811470)) (.seq (.w4 325323528423281402 168680608064803902 375287759126342018 462111545232267262) (.seq (.w4 236380901783573306 228212436770043674 58626799675577030 508561496369075014) (.w4 334887574450907523 137720976435385554 188242161130473318 402305663243331930))))))) (.seq (.seq (.seq (.seq (.seq (.w4 174457158685897686 69038320237355790 226663010383888386 236380901952657698) (.w4 90429069898495770 81982514092247778 81278384251013398 91974463420435378)) (.seq (.w4 198243323100989714 372429069041211394 182326337496882042 112804312048011534) (.w4 81419156096092898 81841329898981658 216107569634030850 174450716218306418))) (.seq (.seq (.w4 173191581946415018 168819052259247358 315745094301061498 215685434483869314) (.w4 175995689217725087 175715987790963470 251116038117726194 216279976839014)) (.seq (.w4 362481798739729534 247489409536690794 174739815012174098 167694114165429102) (.w4 216107569635328502 462111545226506098 58626799701005114 226383167265248070)))) (.seq (.seq (.seq (.w4 168828488099245238 228212436770043674 508560147724964218 393994617993606939) (.w4 168966416908355302 482953733160769522 54515323503319042 475211285642676322)) (.seq (.w4 466897539059889338 81994316775627642 373734454528641302 168819052259260186) (.w4 462111545169479594 215966480014709562 315745927568627202 215685434483869314))) (.seq (.seq (.w4 35819995087147387 215976169690966166 183170762583246078 173609327875929046) (.w4 234435260282639114 165160659133600857 183455630631313342 172200058843498534)) (.seq (.w4 178391920229168686 181625931429651758 181064119731557458 466897538973503982) (.seq (.w4 232576252283519870 81839087894857642 373742971004202090 427363868598546526) (.w4 315745927568627202 215685434483869314 51309085288151158 216257889391805086)))))) (.seq (.seq (.seq (.seq (.w4 23610975177610078 82688718720803121 236512023256446734 181345796842000202) (.w4 181064119731557458 427350859026609110 173182704450344450 231876717998835054)) (.seq (.w4 59051911567579574 63825170728421506 315745927428773882 215685434483869314) (.w4 174448921179392058 82698406697351286 178388969197483018 183034646430953278))) (.seq (.seq (.w4 473516805209920598 306886548436755550 38915842025392034 378091277558154590) (.w4 365567427792809370 231872079786346626 383580026724221598 220889504520276026)) (.seq (.w4 427355974460314426 44970951342888450 171493927457727246 377507614138636274) (.seq (.w4 499210549004046 66078198601549730 368532179305956222 82688529301312538) (.w4 491963024317822730 216109004156635578 232714735039092226 215685786729781722))))) (.seq (.seq (.seq (.w4 375256458897076082 495756734498681994 183034637837602634 174457158647616598) (.w4 17667715338405118 173601481034249394 495789530687279882 59050859021666433)) (.seq (.w4 217230238845997918 66091380239959970 72475768850198 54817266805976514) (.w4 232861309537036354 315745927513844222 215685434483869314 63584751208568830))) (.seq (.seq (.w4 81987968713565493 488009738604842934 216249200764074014 215685434616255234) (.w4 41030773310994550 428196585195777382 443116300764783642 85504606372957950)) (.seq (.w4 253797944862116270 401046559350393098 508562127770686218 85511092084578879) (.seq (.w4 171776686749717478 85513037704769419 189201795644070466 147010535307291446) (.w4 81848953465541794 331124444477068102 310575207786291833 0))))))))
def a25 : List (Nat × Nat) := [(3478,2475656330647384502867370201337242729656221703),(1204,272253976662856600312936849165142852993040),(3429,4624901928849142706483749724610566),(1118,316951037621141084568929165328),(167,21270224070957771316468052764894945286),(3372,33233296357523089210296908182878126096),(2673,519972726879294642015194800486753618878471),(451,2609459435391843736706489790216728430082392071),(1679,2609493479248810715547433245581122935775215693),(3042,387068419172002127239453021867319729946963466387593145701963194306303146543864774237358358552),(3591,104501592859812737623654376501633432855917646682806967471212068941),(2352,5874086427623299757375151306184599129869848184111796707418564573029750686974650712071),(2206,3335114393451672393540976078764543510080647210614683074588)]
noncomputable def s26 := ReplayFast.carry4 6 s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s25,ReplayFast.get4 s25 0) p25).1 a25 = true := by
  simp only [s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : ReplayFast.Good4 f s25) : ReplayFast.Good4 f s26 := ReplayFast.splice4 h ok25

def p26 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.w4 83811667619947129 135040517110314306 178957820799027558 198241819868084254) (.seq (.w4 171493927697192962 214453990088710130 292523988421641201 231873385441596142) (.w4 173888273103133122 215685374356001615 232715980598317779 214453990232232762))) (.seq (.w4 188945951590658965 192506741567073782 189086650685265393 40185726392801230) (.seq (.w4 71848667546591626 68755505272008310 171212478631053222 215685434483876622) (.w4 66083357007489154 48906941119137558 412149736866121642 54535783231193102)))) (.seq (.seq (.w4 75265962742065218 236524362320918285 178399199804985162 175012656840250402) (.seq (.w4 169664348714505242 71155335386957582 216369762206714 76633909953757198) (.w4 54818916034479470 368532179241731926 378243135008091586 216109004213656026))) (.seq (.w4 174450716218306418 17667715338405118 173601481034249394 362660843184788234) (.seq (.w4 181062981476230445 183175426865566762 377076361018808306 362481970538678202) (.w4 427355978514377254 173601481034237182 474322413337252618 315745515485201242))))) (.seq (.seq (.seq (.w4 31496595216601926 256504292481897437 185855873013685371 137718214552788090) (.seq (.w4 179239617626938491 215684403768923346 191064130754485371 427355965588051194) (.w4 191204868243363067 178390532722857214 197638446875480842 171494400027602754))) (.seq (.w4 85505799316543474 389221505034132555 215685662131818446 392593061868187506) (.seq (.w4 484776122075523894 137717093486238794 315757596969342206 110415141811852102) (.w4 81984073151613450 81278384287451414 147042090361107714 475063594722735765)))) (.seq (.seq (.w4 147005896657540190 50889905770011770 167970203090094238 61996751316518758) (.seq (.w4 72557728284748122 216116515894790058 169097464663453554 171493927697187318) (.w4 157429618917054450 81982578495917122 81278384287451414 198239818516477186))) (.seq (.seq (.w4 58631648706500610 66078198572419811 173601481034237182 477700980641174282) (.w4 142360868147892398 435798947879915022 61854136941883494 175716095341042242)) (.seq (.w4 98031213504959414 462111545182455722 132795541951023626 81278401419481582) (.w4 362616192948570390 198241794217948338 58626799701006338 157421462922531654)))))) (.seq (.seq (.seq (.seq (.w4 217803299244062838 69043946852784182 85107008668050 17240692410230574) (.seq (.w4 315745927765235714 215685434483869314 383450976034914795 178530544294102082) (.w4 141375967551756994 183738406880747230 247495594638775078 173609327807901554))) (.seq (.w4 146866765517361930 213471046338834 215968270963910902 185996571849433019) (.seq (.w4 179094245801796658 292391742484714710 173609328043428338 237361030659379978) (.w4 81702593872730670 72582820082630 81841351377761158 86665707856672002)))) (.seq (.seq (.w4 176140541063274393 178108636764246986 17667848492222878 400057677338710726) (.seq (.w4 435939685271019450 149392850378623130 368945432470292494 172192319226588570) (.w4 488302878514809110 482943451252471298 427355978514372102 44970951342888450))) (.seq (.seq (.w4 171493927457727246 81702594008258546 157415407300981702 469445188046272630) (.w4 231731849205846982 90290295395652362 508569145622204494 487458617248877067)) (.seq (.w4 235812905361415894 466336161030675038 324053612951484534 235818703544325158) (.w4 466383083487693318 68896337359875121 175162074382140762 90428997105816518))))) (.seq (.seq (.seq (.w4 69044955871515430 10627172923541230 173179495967817978 410753606510379010) (.seq (.w4 378243135008091586 235811715712489946 17254827320482018 427355978514370938) (.w4 315745927526683486 215685434483869314 77347745131509878 501813054632034526))) (.seq (.w4 370221969093400578 61575007328872598 174450711939843594 173601481034237182) (.seq (.w4 390020425884177162 373733685346381230 168962031352229306 247488245677371250) (.w4 31034276187277226 58626800126464378 218818192217543494 50738246456257365)))) (.seq (.seq (.w4 211121265641178 393995094734864862 168955825519274206 427355978514372610) (.seq (.w4 231444906512290654 71861572404082 44980941382026762 173601481034240770) (.w4 174485977916052234 174455702917818873 215968739282065482 247488365815862018))) (.seq (.seq (.w4 31034276187277226 58626800126464378 173641458455483206 140540952925114261) (.w4 161076565906884894 443114883603436018 236372436493734310 177686497312838590)) (.seq (.w4 427355965588050850 508605618609788418 81424215619996153 81702400592513542) (.w4 87189457909387158 141551047591399166 132647838390356473 325219074817722642)))))))
def a26 : List (Nat × Nat) := [(1235,34166169313840939606682198809213517844120043069447),(1204,272251982557151979476299547335640379359248),(1267,66465456657447643339396483155377750040),(223,495210171410677889497626304540),(1822,185963510299490231911311822503707739233680662433660277129516089360),(1343,41292194174893056119073059598621942332008610250796),(1810,990414903208664452205422813329),(642,302207133519338480787768823292029657382928),(1118,38690312209611947860287504),(3565,4685981943815678976017),(386,18963829438352294780959),(1233,4722938502149895880735),(3613,175119868820108536230339595775002356350744759095230480),(1005,102855334976719008206390108717687820750240602409835799789105709064),(2310,122813843907924590099726403603136326996336932686095951330445365688409956515856)]
noncomputable def s27 := ReplayFast.carry4 6 s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s26,ReplayFast.get4 s26 0) p26).1 a26 = true := by
  simp only [s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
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

def outDec (w : Nat) : Nat := (List.range 42).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
def outRef (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 52 then (if page < 26 then (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x2808500ca01140128004ffc9ff13fd27f84fec9fd13f927f04fdc9fb13f527e84fcc9f913f127e04fbc9f713ed27d842808249043207c3fd07f80fef1ed23d6c7738a8e15182a1c5420a7714e829a45200a0f140c27804eb88d410ac211c41b07d20bf817ec2bf05640aba14f029d842b069c062c0480054 else (if page < 2 then 0x2888510ca211441288050fca1f143d287850eca1d1439287050dca1b1435286850cca191431286050bca17142d285850aca1514292850509ca1314252848508ca1114212840507ca0f141d2838506ca0d14192830505ca0b14152828504ca0914112820503ca07140d2818502ca0514092810501ca031405 else 0x290c5214a42148329045200a3f947e28fa51f0a3d947a28f251e0a3b947628ea51d0a39947228e251c0a37946e28da51b0a35946a28d251a0a33946628ca5190a31946228c25180a2f945e28ba5170a2d945a28b25160a2b945628aa5150a29945228a25140a27944e289a5130a2594492890511ca231445)) else (if page < 4 then 0x298c5314a6214c329845304a6014bf297c52f4a5e14bb297452e4a5c14b7296c52d4a5a14b3296452c4a5814af295c52b4a5614ab295452a4a5414a7294c5294a5214a329445284a50149f293c5274a4e149b29345264a4c1497292c5254a4a149329245244a48148f291c5234a46148b29145224a441487 else (if page < 5 then 0x2a0c5414a8215032a045404a8014ff29fc53f4a7e14fb29f453e4a7c14f729ec53d4a7a14f329e453c4a7814ef29dc53b4a7614eb29d453a4a7414e729cc5394a7214e329c45384a7014df29bc5374a6e14db29b45364a6c14d729ac5354a6a14d329a45344a6814cf299c5334a6614cb29945324a6414c7 else 0x2a8c5514aa215432a845504aa0153f2a7c54f4a9e153b2a7454e4a9c15372a6c54d4a9a15332a6454c4a98152f2a5c54b4a96152b2a5454a4a9415272a4c5494a9215232a445484a90151f2a3c5474a8e151b2a345464a8c15172a2c5454a8a15132a245444a88150f2a1c5434a86150b2a145424a841507))) else (if page < 9 then (if page < 7 then 0x2b0c5614ac215832b045604ac0157f2afc55f4abe157b2af455e4abc15772aec55d4aba15732ae455c4ab8156f2adc55b4ab6156b2ad455a4ab415672acc5594ab215632ac45584ab0155f2abc5574aae155b2ab45564aac15572aac5554aaa15532aa45544aa8154f2a9c5534aa6154b2a945524aa41547 else (if page < 8 then 0x2b8c5714ae215c32b845704ae015bf2b7c56f4ade15bb2b7456e4adc15b72b6c56d4ada15b32b6456c4ad815af2b5c56b4ad615ab2b5456a4ad415a72b4c5694ad215a32b445684ad0159f2b3c5674ace159b2b345664acc15972b2c5654aca15932b245644ac8158f2b1c5634ac6158b2b145624ac41587 else 0x2c0c5814b0216032c045804b0015ff2bfc57f4afe15fb2bf457e4afc15f72bec57d4afa15f32be457c4af815ef2bdc57b4af615eb2bd457a4af415e72bcc5794af215e32bc45784af015df2bbc5774aee15db2bb45764aec15d72bac5754aea15d32ba45744ae815cf2b9c5734ae615cb2b945724ae415c7)) else (if page < 11 then (if page < 10 then 0x2c8c5914b2216432c845904b20163f2c7c58f4b1e163b2c7458e4b1c16372c6c58d4b1a16332c6458c4b18162f2c5c58b4b16162b2c5458a4b1416272c4c5894b1216232c445884b10161f2c3c5874b0e161b2c345864b0c16172c2c5854b0a16132c245844b08160f2c1c5834b06160b2c145824b041607 else 0x2d0c5a14b4216832d045a04b40167f2cfc59f4b3e167b2cf459e4b3c16772cec59d4b3a16732ce459c4b38166f2cdc59b4b36166b2cd459a4b3416672ccc5994b3216632cc45984b30165f2cbc5974b2e165b2cb45964b2c16572cac5954b2a16532ca45944b28164f2c9c5934b26164b2c945924b241647) else (if page < 12 then 0x2d8c5b14b6216c32d845b04b6016bf2d7c5af4b5e16bb2d745ae4b5c16b72d6c5ad4b5a16b32d645ac4b5816af2d5c5ab4b5616ab2d545aa4b5416a72d4c5a94b5216a32d445a84b50169f2d3c5a74b4e169b2d345a64b4c16972d2c5a54b4a16932d245a44b48168f2d1c5a34b46168b2d145a24b441687 else 0x2e0c5c14b8217032e045c04b8016ff2dfc5bf4b7e16fb2df45be4b7c16f72dec5bd4b7a16f32de45bc4b7816ef2ddc5bb4b7616eb2dd45ba4b7416e72dcc5b94b7216e32dc45b84b7016df2dbc5b74b6e16db2db45b64b6c16d72dac5b54b6a16d32da45b44b6816cf2d9c5b34b6616cb2d945b24b6416c7)))) else (if page < 19 then (if page < 16 then (if page < 14 then 0x2e8c5d14ba217432e845d04ba0173f2e7c5cf4b9e173b2e745ce4b9c17372e6c5cd4b9a17332e645cc4b98172f2e5c5cb4b96172b2e545ca4b9417272e4c5c94b9217232e445c84b90171f2e3c5c74b8e171b2e345c64b8c17172e2c5c54b8a17132e245c44b88170f2e1c5c34b86170b2e145c24b841707 else (if page < 15 then 0x2f0c5e14bc217832f045e04bc0177f2efc5df4bbe177b2ef45de4bbc17772eec5dd4bba17732ee45dc4bb8176f2edc5db4bb6176b2ed45da4bb417672ecc5d94bb217632ec45d84bb0175f2ebc5d74bae175b2eb45d64bac17572eac5d54baa17532ea45d44ba8174f2e9c5d34ba6174b2e945d24ba41747 else 0x2f8c5f14be217c32f845f04be017bf2f7c5ef4bde17bb2f745ee4bdc17b72f6c5ed4bda17b32f645ec4bd817af2f5c5eb4bd617ab2f545ea4bd417a72f4c5e94bd217a32f445e84bd0179f2f3c5e74bce179b2f345e64bcc17972f2c5e54bca17932f245e44bc8178f2f1c5e34bc6178b2f145e24bc41787)) else (if page < 17 then 0x300e6018c02980430066008c0098002ffe5ff8bfe97fc2ff65fe8bfc97f82fee5fd8bfa97f42fe65fc8bf897f02fde5fb8bf697ec2fd65fa8bf497e82fce5f98bf297e42fc65f88bf097e02fbe5f78bee97db2fb45f64bec17d72fac5f54bea17d32fa45f44be817cf2f9c5f34be617cb2f945f24be417c7 else (if page < 18 then 0x3090611cc2318453088610cc211841308060fcc1e983c307660e8c1c9838306e60d8c1a9834306660c8c189830305e60b8c16982c305660a8c149828304e6098c12982430466088c109820303e6078c0e981c30366068c0c9818302e6058c0a981430266048c089810301e6038c06980c30166028c049808 else 0x3110621cc4318853108620cc411881310061fcc3f187d30f861ecc3d187930f061dcc3b187530e861ccc39187130e061bcc37186d30d861acc35186930d0619cc33186530c8618cc31186130c0617cc2f185d30b8616cc2d185930b0615cc2b185530a8614cc29185130a0613cc27184d3098612cc251849))) else (if page < 22 then (if page < 20 then 0x3190631cc6318c53188630cc6118c1318062fcc5f18bd317862ecc5d18b9317062dcc5b18b5316862ccc5918b1316062bcc5718ad315862acc5518a93150629cc5318a53148628cc5118a13140627cc4f189d3138626cc4d18993130625cc4b18953128624cc4918913120623cc47188d3118622cc451889 else (if page < 21 then 0x3210641cc8319053208640cc811901320063fcc7f18fd31f863ecc7d18f931f063dcc7b18f531e863ccc7918f131e063bcc7718ed31d863acc7518e931d0639cc7318e531c8638cc7118e131c0637cc6f18dd31b8636cc6d18d931b0635cc6b18d531a8634cc6918d131a0633cc6718cd3198632cc6518c9 else 0x3290651cca319453288650cca11941328064fcc9f193d327864ecc9d1939327064dcc9b1935326864ccc991931326064bcc97192d325864acc9519293250649cc9319253248648cc9119213240647cc8f191d3238646cc8d19193230645cc8b19153228644cc8919113220643cc87190d3218642cc851909)) else (if page < 24 then (if page < 23 then 0x3310661ccc319853308660ccc11981330065fccbf197d32f865eccbd197932f065dccbb197532e865cccb9197132e065bccb7196d32d865accb5196932d0659ccb3196532c8658ccb1196132c0657ccaf195d32b8656ccad195932b0655ccab195532a8654cca9195132a0653cca7194d3298652cca51949 else 0x3390671cce319c53388670cce119c1338066fccdf19bd337866eccdd19b9337066dccdb19b5336866cccd919b1336066bccd719ad335866accd519a93350669ccd319a53348668ccd119a13340667cccf199d3338666cccd19993330665cccb19953328664ccc919913320663ccc7198d3318662ccc51989) else (if page < 25 then 0x34126820d039a06340a6810d019a0234026800cff99fe33fa67f0cfd99fa33f267e0cfb99f633ea67d0cf999f233e267c0cf799ee33da67b0cf599ea33d267a0cf399e633ca678ccf119e133c0677ccef19dd33b8676cced19d933b0675cceb19d533a8674cce919d133a0673cce719cd3398672cce519c9 else 0x34926920d239a46348a6910d219a4234826900d1f9a3e347a68f0d1d9a3a347268e0d1b9a36346a68d0d199a32346268c0d179a2e345a68b0d159a2a345268a0d139a26344a6890d119a2234426880d0f9a1e343a6870d0d9a1a34326860d0b9a16342a6850d099a1234226840d079a0e341a6830d059a0a))))) else (if page < 39 then (if page < 32 then (if page < 29 then (if page < 27 then 0x35126a20d439a86350a6a10d419a8235026a00d3f9a7e34fa69f0d3d9a7a34f269e0d3b9a7634ea69d0d399a7234e269c0d379a6e34da69b0d359a6a34d269a0d339a6634ca6990d319a6234c26980d2f9a5e34ba6970d2d9a5a34b26960d2b9a5634aa6950d299a5234a26940d279a4e349a6930d259a4a else (if page < 28 then 0x35946b24d641ac7358c6b14d621ac335846b04d601abf357c6af4d5e1abb35746ae4d5c1ab7356c6ad4d5a1ab335646ac4d581aaf355c6ab4d561aab35546aa4d541aa7354c6a94d521aa335446a84d501a9f353c6a74d4d9a9a35326a60d4b9a96352a6a50d499a9235226a40d479a8e351a6a30d459a8a else 0x36146c24d841b07360c6c14d821b0336046c04d801aff35fc6bf4d7e1afb35f46be4d7c1af735ec6bd4d7a1af335e46bc4d781aef35dc6bb4d761aeb35d46ba4d741ae735cc6b94d721ae335c46b84d701adf35bc6b74d6e1adb35b46b64d6c1ad735ac6b54d6a1ad335a46b44d681acf359c6b34d661acb)) else (if page < 30 then 0x36946d24da41b47368c6d14da21b4336846d04da01b3f367c6cf4d9e1b3b36746ce4d9c1b37366c6cd4d9a1b3336646cc4d981b2f365c6cb4d961b2b36546ca4d941b27364c6c94d921b2336446c84d901b1f363c6c74d8e1b1b36346c64d8c1b17362c6c54d8a1b1336246c44d881b0f361c6c34d861b0b else (if page < 31 then 0x37146e24dc41b87370c6e14dc21b8337046e04dc01b7f36fc6df4dbe1b7b36f46de4dbc1b7736ec6dd4dba1b7336e46dc4db81b6f36dc6db4db61b6b36d46da4db41b6736cc6d94db21b6336c46d84db01b5f36bc6d74dae1b5b36b46d64dac1b5736ac6d54daa1b5336a46d44da81b4f369c6d34da61b4b else 0x37946f24de41bc7378c6f14de21bc337846f04de01bbf377c6ef4dde1bbb37746ee4ddc1bb7376c6ed4dda1bb337646ec4dd81baf375c6eb4dd61bab37546ea4dd41ba7374c6e94dd21ba337446e84dd01b9f373c6e74dce1b9b37346e64dcc1b97372c6e54dca1b9337246e44dc81b8f371c6e34dc61b8b))) else (if page < 35 then (if page < 33 then 0x38147024e041c07380c7014e021c0338047004e001bff37fc6ff4dfe1bfb37f46fe4dfc1bf737ec6fd4dfa1bf337e46fc4df81bef37dc6fb4df61beb37d46fa4df41be737cc6f94df21be337c46f84df01bdf37bc6f74dee1bdb37b46f64dec1bd737ac6f54dea1bd337a46f44de81bcf379c6f34de61bcb else (if page < 34 then 0x38967128e249c48388e7118e229c4438867108e209c40387e70f8e1e9c3c387670e8e1c9c38386c70d4e1a1c33386470c4e181c2f385c70b4e161c2b385470a4e141c27384c7094e121c2338447084e101c1f383c7074e0e1c1b38347064e0c1c17382c7054e0a1c1338247044e081c0f381c7034e061c0b else 0x39167228e449c88390e7218e429c8439067208e409c8038fe71f8e3e9c7c38f671e8e3c9c7838ee71d8e3a9c7438e671c8e389c7038de71b8e369c6c38d671a8e349c6838ce7198e329c6438c67188e309c6038be7178e2e9c5c38b67168e2c9c5838ae7158e2a9c5438a67148e289c50389e7138e269c4c)) else (if page < 37 then (if page < 36 then 0x39967328e649cc8398e7318e629cc439867308e609cc0397e72f8e5e9cbc397672e8e5c9cb8396e72d8e5a9cb4396672c8e589cb0395e72b8e569cac395672a8e549ca8394e7298e529ca439467288e509ca0393e7278e4e9c9c39367268e4c9c98392e7258e4a9c9439267248e489c90391e7238e469c8c else 0x3a167428e849d083a0e7418e829d043a067408e809d0039fe73f8e7e9cfc39f673e8e7c9cf839ee73d8e7a9cf439e673c8e789cf039de73b8e769cec39d673a8e749ce839ce7398e729ce439c67388e709ce039be7378e6e9cdc39b67368e6c9cd839ae7358e6a9cd439a67348e689cd0399e7338e669ccc) else (if page < 38 then 0x3a967528ea49d483a8e7518ea29d443a867508ea09d403a7e74f8e9e9d3c3a7674e8e9c9d383a6e74d8e9a9d343a6674c8e989d303a5e74b8e969d2c3a5674a8e949d283a4e7498e929d243a467488e909d203a3e7478e8e9d1c3a367468e8c9d183a2e7458e8a9d143a267448e889d103a1e7438e869d0c else 0x3b167628ec49d883b0e7618ec29d843b067608ec09d803afe75f8ebe9d7c3af675e8ebc9d783aee75d8eba9d743ae675c8eb89d703ade75b8eb69d6c3ad675a8eb49d683ace7598eb29d643ac67588eb09d603abe7578eae9d5c3ab67568eac9d583aae7558eaa9d543aa67548ea89d503a9e7538ea69d4c)))) else (if page < 45 then (if page < 42 then (if page < 40 then 0x3b98772cee51dc93b90771cee31dc53b88770cee11dc13b8076fcedf1dbd3b7876ecedd1db93b7076dcedb1db53b6876cced91db13b6076bced71dad3b5876aced51da93b50769ced31da53b487688ed09da03b3e7678ece9d9c3b367668ecc9d983b2e7658eca9d943b267648ec89d903b1e7638ec69d8c else (if page < 41 then 0x3c18782cf051e093c10781cf031e053c08780cf011e013c0077fceff1dfd3bf877ecefd1df93bf077dcefb1df53be877ccef91df13be077bcef71ded3bd877acef51de93bd0779cef31de53bc8778cef11de13bc0777ceef1ddd3bb8776ceed1dd93bb0775ceeb1dd53ba8774cee91dd13ba0773cee71dcd else 0x3c98792cf251e493c90791cf231e453c88790cf211e413c8078fcf1f1e3d3c7878ecf1d1e393c7078dcf1b1e353c6878ccf191e313c6078bcf171e2d3c5878acf151e293c50789cf131e253c48788cf111e213c40787cf0f1e1d3c38786cf0d1e193c30785cf0b1e153c28784cf091e113c20783cf071e0d)) else (if page < 43 then 0x3d1a7a30f459e8a3d127a20f439e863d0a7a10f419e823d027a00f3f9e7e3cfa79f0f3d9e7a3cf279e0f3b9e763cea79d0f391e713ce079bcf371e6d3cd879acf351e693cd0799cf331e653cc8798cf311e613cc0797cf2f1e5d3cb8796cf2d1e593cb0795cf2b1e553ca8794cf291e513ca0793cf271e4d else (if page < 44 then 0x3d9c7b34f661ecb3d947b24f641ec73d8c7b14f621ec33d847b04f601ebf3d7c7af4f5e1ebb3d747ae4f5c1eb73d6c7ad4f5a1eb33d647ac4f581eaf3d5c7ab4f561eab3d547aa4f541ea73d4c7a94f521ea33d447a84f501e9f3d3c7a74f4e1e9b3d347a64f4c1e973d2c7a54f4a1e933d247a44f481e8e else 0x3e1e7c38f869f0c3e167c28f849f083e0e7c18f829f043e067c08f809f003dfe7bf8f7e9efc3df67be8f7c9ef83dee7bd8f7a9ef43de67bc8f789ef03dde7bb8f769eec3dd67ba8f749ee83dce7b98f729ee43dc67b88f709ee03dbe7b78f6e9edc3db67b68f6c9ed83dae7b58f6a9ed43da67b44f681ecf))) else (if page < 48 then (if page < 46 then 0x3ea07d3cfa71f4d3e987d2cfa51f493e907d1cfa31f453e887d0cfa11f413e807cfcf9f1f3d3e787cecf9d1f393e707cdcf9b1f353e687cccf991f313e607cbcf971f2d3e587cacf951f293e507c9cf931f253e487c8cf911f213e407c7cf8f1f1d3e387c68f8c9f183e2e7c58f8a9f143e267c48f889f10 else (if page < 47 then 0x3f207e3cfc71f8d3f187e2cfc51f893f107e1cfc31f853f087e0cfc11f813f007dfcfbf1f7d3ef87decfbd1f793ef07ddcfbb1f753ee87dccfb91f713ee07dbcfb71f6d3ed87dacfb51f693ed07d9cfb31f653ec87d8cfb11f613ec07d7cfaf1f5d3eb87d6cfad1f593eb07d5cfab1f553ea87d4cfa91f51 else 0x3fa07f3cfe71fcd3f987f2cfe51fc93f907f1cfe31fc53f887f0cfe11fc13f807efcfdf1fbd3f787eecfdd1fb93f707edcfdb1fb53f687eccfd91fb13f607ebcfd71fad3f587eacfd51fa93f507e9cfd31fa53f487e8cfd11fa13f407e7cfcf1f9d3f387e6cfcd1f993f307e5cfcb1f953f287e4cfc91f91)) else (if page < 50 then (if page < 49 then 0x40228041007a00e401a8031005a00a40128021003a006400a8011001a00240028000fff9ffe3ffa7ff0ffd9ffa3ff27fe0ffb9ff63fea7fd0ff99ff23fe27fc0ff79fee3fda7fb0ff59fea3fd27fa0ff39fe63fca7f90ff19fe23fc27f7cfef1fdd3fb87f6cfed1fd93fb07f5cfeb1fd53fa87f4cfe91fd1 else 0x40a28141027a04e409a8131025a04a40928121023a046408a8111021a0424082810101fa03e407a80f101da03a407280e101ba036406a80d1019a032406280c1017a02e405a80b1015a02a405280a1013a026404a8091011a0224042808100fa01e403a807100da01a4032806100ba016402a8051009a012) else (if page < 51 then 0x41228241047a08e411a8231045a08a41128221043a086410a8211041a0824102820103fa07e40fa81f103da07a40f281e103ba07640ea81d1039a07240e281c1037a06e40da81b1035a06a40d281a1033a06640ca8191031a06240c2818102fa05e40ba817102da05a40b2816102ba05640aa8151029a052 else 0x41a28341067a0ce419a8331065a0ca41928321063a0c6418a8311061a0c24182830105fa0be417a82f105da0ba417282e105ba0b6416a82d1059a0b2416282c1057a0ae415a82b1055a0aa415282a1053a0a6414a8291051a0a24142828104fa09e413a827104da09a4132826104ba096412a8251049a092)))))) else (if page < 78 then (if page < 65 then (if page < 58 then (if page < 55 then (if page < 53 then 0x42268449088a110421e8439086a10c42168429084a108420e8419082a10442068409080a0ff41fc83f507e20fb41f483e507c20f741ec83d507a20f341e483c507820ef41dc83b507620eb41d483a507420e741cc839507220e341c4838507020df41bc837506e20db41b4836506c20d741ac8355069a0d2 else (if page < 54 then 0x42a8854d0a9215142a0853d0a7214d4298852d0a521494290851d0a321454288850d0a12141428084fd09f213d427884ed09d2139427084dd09b2135426884cd0992130425e84b9096a12c425684a9094a128424e8499092a12442468489090a120423e847908ea11c4236846908ca118422e845908aa114 else 0x432a86510c9a192432286410c7a18e431a86310c5a18a431286210c3a186430a86110c1a182430286010bfa17e42fa85f10bda17a42f285e10bba17642ea85cd0b9217142e085bd0b7216d42d885ad0b5216942d0859d0b3216542c8858d0b1216142c0857d0af215d42b8856d0ad215942b0855d0ab2155)) else (if page < 56 then 0x43b087590eaa1d443a687490e8a1d0439e87390e6a1cc439687290e4a1c8438e87190e2a1c4438687090e0a1c0437e86f90dea1bc437686e90dca1b7436c86d50da21b3436486c50d821af435c86b50d621ab435486a50d421a7434c86950d221a3434486850d0219f433c86710cda19a433286610cba196 else (if page < 57 then 0x4430885d10b22154428884d10922114420883d107220d4418882d10522094410881d10322054408880d1012201440087fd0ff21fd43f887ed0fd21f943f087dd0fb21f543e887cd0f921f143e087bd0f721ed43d887ad0f521e943d0879d0f321e543c8878d0f121e143c0877d0ef21dd43b8876d0ed21d9 else 0x44b0895d12b225544a8894d129225144a0893d127224d4498892d12522494490891d12322454488890d1212241448088fd11f223d447888ed11d2239447088dd11b2235446888cd1192231446088bd117222d445888ad11522294450889d11322254448888d11122214440887d10f221d4438886d10d2219))) else (if page < 61 then (if page < 59 then 0x45348a6514c2297452c8a5514a229345248a45148228f451c8a35146228b45148a251442287450c8a15142228245028a0113fa27e44fa89f113da27a44f289e113ba27644ea89d1139a27244e289c1137a26e44da89b1135a26a44d289a1133a26644ca8991131a26244c2898112fa25d44b8896d12d2259 else (if page < 60 then 0x45b48b6516c22d745ac8b5516a22d345a48b4516822cf459c8b3516622cb45948b2516422c7458c8b1516222c345848b0516022bf457c8af515e22bb45748ae515c22b7456c8ad515a22b345648ac515822af455c8ab515622ab45548aa515422a7454c8a9515222a345448a85150229f453c8a7514e229b else 0x46388c6d18d231946308c5d18b231546288c4d189231146208c3d187230d46168c29184a308460e8c19182a30446068c09180a30045fe8bf917ea2fc45f68be917ca2f845ee8bd917aa2f445e68bc9178a2f045de8bb9176a2eb45d48ba517422e745cc8b9517222e345c48b8517022df45bc8b7516e22db)) else (if page < 63 then (if page < 62 then 0x46ba8d711ada35a46b28d611aba35646aa8d511a9a35246a28d411a7a34e469a8d311a5a34a46928d211a3a346468a8d111a1a34246828d0119fa33e467a8cf119da33a46728ce119ba33646688ccd199233146608cbd197232d46588cad195232946508c9d193232546488c8d191232146408c7d18f231d else 0x473a8e711cda39a47328e611cba396472a8e511c9a39247228e411c7a38e471a8e311c5a38a47128e211c3a386470a8e111c1a38247028e011bfa37e46fa8df11bda37a46f28de11bba37646ea8dd11b9a37246e28dc11b7a36e46da8db11b5a36a46d28da11b3a36646ca8d911b1a36246c28d811afa35e) else (if page < 64 then 0x47ba8f711eda3da47b28f611eba3d647aa8f511e9a3d247a28f411e7a3ce479a8f311e5a3ca47928f211e3a3c6478a8f111e1a3c247828f011dfa3be477a8ef11dda3ba47728ee11dba3b6476a8ed11d9a3b247628ec11d7a3ae475a8eb11d5a3aa47528ea11d3a3a6474a8e911d1a3a247428e811cfa39e else 0x483c907520e241b4834906520c2417482c905520a241348249045208240f481c9035206240b481490252042406480a9011201a402480290011ffa3fe47fa8ff11fda3fa47f28fe11fba3f647ea8fd11f9a3f247e28fc11f7a3ee47da8fb11f5a3ea47d28fa11f3a3e647ca8f911f1a3e247c28f811efa3de)))) else (if page < 71 then (if page < 68 then (if page < 66 then 0x48c0917d22f245d48b8916d22d245948b0915d22b245548a89149228a450489e9139226a44c48969129224a448488e9119222a44448869109220a440487e90f921ea43c487690e921ca438486e90d921aa434486690c9218a430485e90b9216a42c485690a92142427484c9095212242348449085210241f else (if page < 67 then 0x4940927d24f249d4938926d24d24994930925d24b24954928924d24924914920923d247248d4918922d24524894910921d24324854908920d2412481490091fd23f247d48f891ed23d247948f091dd23b247548e891cd239247148e091bd237246d48d891ad235246948d0919d233246548c8918d2312461 else 0x49c0937d26f24dd49b8936d26d24d949b0935d26b24d549a8934d26924d149a0933d26724cd4998932d26524c94990931d26324c54988930d26124c1498092fd25f24bd497892ed25d24b9497092dd25b24b5496892cd25924b1496092bd25724ad495892ad25524a94950929d25324a54948928d25124a1)) else (if page < 69 then 0x4a449485290251f4a3c947528e251b4a34946528c25174a2c945528a25134a249445288250f4a1c9435286250b4a14942528425064a0a9411281a5024a02940127fa4fe49fa93f127da4fa49f293e127ba4f649ea93d1279a4f249e293c1277a4ee49da93b1275a4ea49d293a1273a4e649ca938d27124e1 else (if page < 70 then 0x4ac8958d2b0a5604abe95792aea55c4ab695692aca5584aae95592aaa5544aa695452a8254f4a9c95352a6254b4a9495252a425474a8c95152a225434a8495052a0253f4a7c94f529e253b4a7494e529c25374a6c94d529a25334a6494c5298252f4a5c94b5296252b4a5494a529425274a4c94952922523 else 0x4b5296a12d3a5a64b4a96912d1a5a24b42967d2cf259d4b38966d2cd25994b30965d2cb25954b28964d2c925914b1e96392c6a58c4b1696292c4a5884b0e96192c225834b0296012bfa57e4af895ed2bd25794af095dd2bb25754ae895cd2b925714ae095bd2b7256d4ad895ad2b525694ad0959d2b32565))) else (if page < 74 then (if page < 72 then 0x4bd497a52f425e74bcc97952f225e34bc497852f025df4bbc97752ee25db4bb497652ec25d74bac97552ea25d34ba497452e825cf4b9c97352e625cb4b9497252e425c74b8c97152e225c34b8297012dfa5be4b7a96f12dda5ba4b7296e12dba5b64b6a96d12d9a5b24b6296c12d7a5ae4b5a96b12d5a5aa else (if page < 73 then 0x4c5a98b1315a62a4c5298a1313a6264c4a9891311a6224c42988130f261d4c38986d30d26194c30985d30b26154c28984d30926114c20983d307260d4c18982d30526094c10981d30326034c04980530025ff4bfc97f52fe25fb4bf497e52fc25f74bec97d52fa25f34be497c52f825ef4bdc97b52f625eb else 0x4cf499e533c26774cec99d533a26734ce499c1337a66e4cd0999d33326654cc89989330a6604cbe997932da65a4cb2996132ba6564caa9951329a6524ca29941327a64e4c9a9931325a64a4c929921323a6464c88990d32126414c8098f931ea63c4c7698e931ca6384c6c98d531a26334c6498c1317a62e)) else (if page < 76 then (if page < 75 then 0x4d989b2d36526c94d909b1d36326c54d889b0536026bf4d7c9af535e26bb4d749ae535c26b74d6c9ad1359a6b24d629ab935426a74d4a9a91351a6a24d429a8134fa69e4d3a9a6d34d26994d309a5d34b26944d269a49348268f4d1a9a31345a68a4d129a21343a6864d0a9a11341a6824d029a0133fa67b else 0x4e209c3d387270d4e189c2d38527094e109c1d38327054e089c0d38127014e009bfd37f26fd4df89bed37d26f94df09bdd37b26f54de89bcd37926f14de09bbd37726ec4dd49ba537426e74dcc9b9537226e34dc49b8537026df4dbc9b7536e26db4db49b5d36b26d54da89b4d36926d14da09b3d36726cd) else (if page < 77 then 0x4eac9d553aa27534ea49d453a8274f4e9c9d313a5a74a4e909d1d3a327454e889d093a0a7404e7e9cf939ea73c4e749ce539c27374e6a9ccd39927314e609cbd397272d4e589cad39527294e509c9d39327254e489c8d39127214e409c7d38f271d4e389c6d38d27194e309c5d38b27154e289c4d3892711 else 0x4f3e9e793cea79c4f369e693cca7984f2e9e593caa7944f269e493c8a7904f1e9e393c6278b4f149e253c427874f0c9e153c227834f049e013bfa77e4efa9df13bda7754ee89dcd3b927704ede9db93b6276b4ed49da53b427674ecc9d953b227634ec49d853b0275f4ebc9d753ae275b4eb49d653ac2757))))) else (if page < 91 then (if page < 84 then (if page < 81 then (if page < 79 then 0x4fc09f7d3ef27dd4fb89f6d3ed27d94fb09f5d3eb27d54fa89f4d3e8a7d04f9e9f393e6a7cc4f969f293e4a7c84f8e9f193e2a7c44f869f093e0a7c04f7e9ef93dea7bc4f769ee93dca7b84f6e9ed93daa7b44f669ec93d8a7b04f5e9eb93d6a7ac4f569ea93d4a7a84f4e9e993d2a7a44f469e893d0a7a0 else (if page < 80 then 0x5046a089410281f503aa07140da81a5032a05d40b28155028a04d40928115020a03d407280d5018a02d40528095010a01d40328055008a00d401280150009ffd3ff27fd4ff89fed3fd27f94ff09fdd3fb27f54fe89fcd3f927f14fe09fbd3f727ed4fd89fad3f527e94fd09f9d3f327e54fc89f8d3f127e1 else 0x50dea1b9436a86c50d6a1a9434a86850cea199432a86450c6a189430a86050bea17942e285b50b4a16542c285750aca15542a285350a4a145428284f509ca135425a84a5092a121423a8445084a105420283e507aa0e541c2837506ca0d541a28325062a0c1417a82e505aa0b1414a828504ea099412a824)) else (if page < 82 then 0x5166a2c9458a8af515ca2b545628ab5154a2a545428a7514ca29545228a35144a285450289f513ca27544e289b5134a26544c2897512ca25544a28935122a241447a88e511aa231445a88a5112a221443a886510aa211441a8825102a20143fa87e50faa1f143da87a50f2a1e143ba87650eaa1d14392871 else (if page < 83 then 0x51eca3d547a28f351e4a3c547828ef51dca3b547628eb51d4a3a547428e751cca39547228e351c4a38547028df51bca37546e28db51b4a36546c28d751aca35546a28d351a4a34546828cf519ca33546628cb5194a32546428c7518ca31546228c35184a30546028bf517ca2f545e28ba5172a2e145b28b4 else 0x526ca4d549a29335264a4c5498292f525ca4b5496292b5254a4a54942927524ca49549229235244a485490291f523ca47548e291b5234a46548c2917522ca45548a29135224a445488290f521ca435486290b5214a4254842907520ca41548229035204a40548028ff51fca3f547e28fb51f4a3e547c28f7))) else (if page < 87 then (if page < 85 then 0x52eca5d54ba297352e4a5c54b8296f52dca5b54b6296b52d4a5a54b4296752cca5954b2296352c4a5854b0295f52bca5754ae295b52b4a5654ac295752aca5554aa295352a4a5454a8294f529ca5354a6294b5294a5254a42947528ca5154a229435284a5054a0293f527ca4f549e293b5274a4e549c2937 else (if page < 86 then 0x536ea6d94daa9b45366a6c94d8a9b0535ea6b94d6a9ac5356a6a94d4a9a8534ea6994d2a9a45346a6894d0a9a0533ea6794cea99c5336a6694cca998532ea6594caa9945326a6494c8a990531ea6394c6a98c5316a6294c4a988530ea6194c2a9845306a6094c0a98052fea5f94bea97c52f6a5e94bca977 else 0x53eea7d94faa9f453e6a7c94f8a9f053dea7b94f6a9ec53d6a7a94f4a9e853cea7994f2a9e453c6a7894f0a9e053bea7794eea9dc53b6a7694eca9d853aea7594eaa9d453a6a7494e8a9d0539ea7394e6a9cc5396a7294e4a9c8538ea7194e2a9c45386a7094e0a9c0537ea6f94dea9bc5376a6e94dca9b8)) else (if page < 89 then (if page < 88 then 0x546ea8d951aaa345466a8c9518aa30545ea8b9516aa2c5456a8a9514aa28544ea899512aa245446a889510aa20543ea87950eaa1c5436a86950caa18542ea85950aaa145426a849508aa10541ea839506aa0c5416a829504aa08540ea819502aa045406a809500aa0053fea7f94fea9fc53f6a7e94fca9f8 else 0x54eea9d953aaa7454e6a9c9538aa7054dea9b9536aa6c54d6a9a9534aa6854cea999532aa6454c6a989530aa6054bea97952eaa5c54b6a96952caa5854aea95952aaa5454a6a949528aa50549ea939526aa4c5496a929524aa48548ea919522aa445486a909520aa40547ea8f951eaa3c5476a8e951caa38) else (if page < 90 then 0x556eaad955aaab45566aac9558aab0555eaab9556aaac5556aaa9554aaa8554eaa99552aaa45546aa89550aaa0553eaa7954eaa9c5536aa6954caa98552eaa5954aaa945526aa49548aa90551eaa39546aa8c5516aa29544aa88550eaa19542aa845506aa09540aa8054fea9f953eaa7c54f6a9e953caa78 else 0x55eeabd957aaaf455e6abc9578aaf055deabb9576aaec55d6aba9574aae855ceab99572aae455c6ab89570aae055beab7956eaadc55b6ab6956caad855aeab5956aaad455a6ab49568aad0559eab39566aacc5596ab29564aac8558eab19562aac45586ab09560aac0557eaaf955eaabc5576aae955caab8)))) else (if page < 97 then (if page < 94 then (if page < 92 then 0x5670acdd59b2b355668accd5992b315660acb9596ab2c5656aca9594ab28564eac99592ab245646ac89590ab20563eac7958eab1c5636ac6958cab18562eac5958aab145626ac49588ab10561eac39586ab0c5616ac29584ab08560eac19582ab045606ac09580ab0055feabf957eaafc55f6abe957caaf8 else (if page < 93 then 0x56f4ade55bc2b7756ecadd55ba2b7356e4adc55b82b6f56dcadb55b62b6b56d4ada55b42b6756ccad955b22b6356c4ad855b02b5f56bcad755ae2b5b56b4ad655ac2b5756acad555aa2b5356a4ad455a82b4f569cad355a62b4b5694ad255a42b47568cad155a22b435684ad0559fab3d5678aced59d2b39 else 0x577caef55de2bbb5774aee55dc2bb7576caed55da2bb35764aec55d82baf575caeb55d62bab5754aea55d42ba7574cae955d22ba35744ae855d02b9f573cae755ce2b9b5734ae655cc2b97572cae515c9ab915720ae3d5c72b8d5718ae2d5c4ab88570eae155c22b835704ae055c02b7f56fcadf55be2b7b)) else (if page < 95 then 0x5806b009600ac0057feaff95feabfb57f4afe55fc2bf757ecafd55fa2bf357e4afbd5f72bed57d8afad5f52be857ceaf995f2abe457c6af895f0abe057beaf795eeabdc57b6af695ecabd857aeaf595eaabd457a6af495e8abd0579eaf395e6abcc5796af295e4abc8578eaf195e2abc45784af055e02bbf else (if page < 96 then 0x589ab12d624ac48588eb119622ac445886b109620ac40587eb0f961eac3c5876b0e961cac38586cb0d16192c315860b0bd6172c2d5858b0ad6152c295850b0956122c235844b07d60f2c1d5838b06d60cac18582eb05960aac145826b049608ac10581eb039606ac0c5816b029604ac08580eb019602ac04 else 0x59e0d361c4dba895a5eeaeda81b93d71fad1e9789331b7130d849c69bb00734ce309bb8b3796b28b535c00b1166d74ec91db82cd659a0b305646ac8158ecb1d5639ac7158deb1b9636ac6c58d6b1a9634ac6858ceb199632ac6458c6b189630ac5f58bcb17562e2c5a58acb15562a2c5358a2b141627ac4e))) else (if page < 100 then (if page < 98 then 0x6b90de81d4bb97a607ce601d1f39f373dcc5ada13b2fb7654d345d4137fb6b7ad06d9c92e147294cf99adab3c76f9aed35c8db57b60e0d545ad13aab59e8dfdd9edb68d7254e479a6aba5274dceccdca034af748ad91daec35ce6660e559ca7b5d77484eda9ca0b6ff6c06cd55db6af1761a8e969c8abb42 else (if page < 99 then 0x6920b8f1bd43a0360a4bddd86c3a6673a0d1ada71b6946088cc29a1937375fe8d1e1bcf380061c4b43dc813a68622ebebd70bb7966f7ee191c46ad806c0cdf01c44b22861b4ec59c7cafba60c6e1d19a2b486730ec2b5cb4b8d06d32cd39729b34d712adb29a00b1116262c1e5cb0af145f06b8c5bc7b6e5 else 0x6b74c4b99e22f13663ad7657c6346e745ec1b5d65b65a6d6aea19784389a70fad4e5c4636245a94e065878ae3071c6b8bd73c38c16186ce51ae03686728eba11a6d34ad5c04d015cd03a3c6e80dbe96ca360865e2cbc16d538ed5b46e091c33b8ef6f34ecb9799383f6c26b859d172e3b6da0d0619b535fe)) else (if page < 102 then (if page < 101 then 0x60b4c4d9ac5af4b5b4aec99984ad115f34ce0d8b9b4026194be0198931595e72b591bb1376162e0b749885300d5b74ea39ad53370611cce05c15bab05e30b8d9b0e3b0e6a7ec379a00381b675ce9b1b803ac66cceed416ea2f0f5c06e98181aafd67336d101d742fae5bc6cbc9d68310b5d20be7d9fbae1d else 0x609cd675844b3c55abab91dcd6af5375d4b8819253a246bdcddddc22b7646146c26998bb34f63fcc809d6ab0906140c4ed70caf956792b605cf7af106c62bc3182cb859732aeb45786b4a76008bfad73d36f26ee8de31c2b2d245feabf4dd73366c62becd7dbbcb7c565bcdce5d912ffa6708c425a263448) else (if page < 103 then 0x6274bd799f7321b67f4b6ed8e7b190635ecdadba6ad837482e9c984eb9d5738ce769cebafea677ecd2992039eb5f1ace816f5b0516b6ed33dd3eaf546852e6c1ce4b8425cf8b6c1675323c6010d751b8ab5b67372c535817aed36ceecaf9d4c3b2d731ab5258cb38366a78e819d02b2376a8ae295d143332 else 0x1af130c975f2c6b572f3ac9)))))))
  (v >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := outDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet) i)
noncomputable def outRhs (i : Nat) : Nat :=
  let r := outRef i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r)
  else if r<11484 then prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet) (r-5054)) else get4 s27 (r-11484)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg1 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg2 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg3 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg4 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg5 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg6 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg7 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg8 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg9 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg10 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg11 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg12 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg13 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg14 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg15 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg16 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg17 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg18 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg19 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg20 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg21 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg22 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg23 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg24 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg25 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg26 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg27 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg28 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg29 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg30 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg31 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg32 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg33 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg34 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg35 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg36 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg37 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg38 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg39 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg40 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg41 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg42 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg43 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg44 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg45 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg46 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg47 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg48 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg49 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg50 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg51 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg52 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg53 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg54 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg55 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg56 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg57 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg58 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg59 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg60 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg61 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg62 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg63 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg65 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg66 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg67 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg68 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg69 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg70 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg71 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg72 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg73 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg74 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg75 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg76 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg77 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg78 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg79 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg80 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg81 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg82 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg83 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg84 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg85 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg86 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg87 : ∀ i : Fin 64, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg88 : ∀ i : Fin 64, wantedMask (5632+i.val)=outRhs (5632+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg89 : ∀ i : Fin 64, wantedMask (5696+i.val)=outRhs (5696+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg90 : ∀ i : Fin 64, wantedMask (5760+i.val)=outRhs (5760+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg91 : ∀ i : Fin 64, wantedMask (5824+i.val)=outRhs (5824+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg92 : ∀ i : Fin 64, wantedMask (5888+i.val)=outRhs (5888+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg93 : ∀ i : Fin 64, wantedMask (5952+i.val)=outRhs (5952+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg94 : ∀ i : Fin 64, wantedMask (6016+i.val)=outRhs (6016+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg95 : ∀ i : Fin 64, wantedMask (6080+i.val)=outRhs (6080+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg96 : ∀ i : Fin 64, wantedMask (6144+i.val)=outRhs (6144+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg97 : ∀ i : Fin 64, wantedMask (6208+i.val)=outRhs (6208+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg98 : ∀ i : Fin 64, wantedMask (6272+i.val)=outRhs (6272+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg99 : ∀ i : Fin 64, wantedMask (6336+i.val)=outRhs (6336+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg100 : ∀ i : Fin 64, wantedMask (6400+i.val)=outRhs (6400+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg101 : ∀ i : Fin 64, wantedMask (6464+i.val)=outRhs (6464+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg102 : ∀ i : Fin 64, wantedMask (6528+i.val)=outRhs (6528+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg103 : ∀ i : Fin 6, wantedMask (6592+i.val)=outRhs (6592+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outEq (i : Nat) (hi : i<6598) : wantedMask i=outRhs i := by
  by_cases he0_52 : i<3328
  · by_cases he0_26 : i<1664
    · by_cases he0_13 : i<832
      · by_cases he0_6 : i<384
        · by_cases he0_3 : i<192
          · by_cases he0_1 : i<64
            · have h := outPg0 ⟨i-0,by omega⟩
              rw [show 0+(i-0)=i by omega] at h
              exact h
            · by_cases he1_2 : i<128
              · have h := outPg1 ⟨i-64,by omega⟩
                rw [show 64+(i-64)=i by omega] at h
                exact h
              · have h := outPg2 ⟨i-128,by omega⟩
                rw [show 128+(i-128)=i by omega] at h
                exact h
          · by_cases he3_4 : i<256
            · have h := outPg3 ⟨i-192,by omega⟩
              rw [show 192+(i-192)=i by omega] at h
              exact h
            · by_cases he4_5 : i<320
              · have h := outPg4 ⟨i-256,by omega⟩
                rw [show 256+(i-256)=i by omega] at h
                exact h
              · have h := outPg5 ⟨i-320,by omega⟩
                rw [show 320+(i-320)=i by omega] at h
                exact h
        · by_cases he6_9 : i<576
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
      · by_cases he13_19 : i<1216
        · by_cases he13_16 : i<1024
          · by_cases he13_14 : i<896
            · have h := outPg13 ⟨i-832,by omega⟩
              rw [show 832+(i-832)=i by omega] at h
              exact h
            · by_cases he14_15 : i<960
              · have h := outPg14 ⟨i-896,by omega⟩
                rw [show 896+(i-896)=i by omega] at h
                exact h
              · have h := outPg15 ⟨i-960,by omega⟩
                rw [show 960+(i-960)=i by omega] at h
                exact h
          · by_cases he16_17 : i<1088
            · have h := outPg16 ⟨i-1024,by omega⟩
              rw [show 1024+(i-1024)=i by omega] at h
              exact h
            · by_cases he17_18 : i<1152
              · have h := outPg17 ⟨i-1088,by omega⟩
                rw [show 1088+(i-1088)=i by omega] at h
                exact h
              · have h := outPg18 ⟨i-1152,by omega⟩
                rw [show 1152+(i-1152)=i by omega] at h
                exact h
        · by_cases he19_22 : i<1408
          · by_cases he19_20 : i<1280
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
              · have h := outPg25 ⟨i-1600,by omega⟩
                rw [show 1600+(i-1600)=i by omega] at h
                exact h
    · by_cases he26_39 : i<2496
      · by_cases he26_32 : i<2048
        · by_cases he26_29 : i<1856
          · by_cases he26_27 : i<1728
            · have h := outPg26 ⟨i-1664,by omega⟩
              rw [show 1664+(i-1664)=i by omega] at h
              exact h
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
            · by_cases he30_31 : i<1984
              · have h := outPg30 ⟨i-1920,by omega⟩
                rw [show 1920+(i-1920)=i by omega] at h
                exact h
              · have h := outPg31 ⟨i-1984,by omega⟩
                rw [show 1984+(i-1984)=i by omega] at h
                exact h
        · by_cases he32_35 : i<2240
          · by_cases he32_33 : i<2112
            · have h := outPg32 ⟨i-2048,by omega⟩
              rw [show 2048+(i-2048)=i by omega] at h
              exact h
            · by_cases he33_34 : i<2176
              · have h := outPg33 ⟨i-2112,by omega⟩
                rw [show 2112+(i-2112)=i by omega] at h
                exact h
              · have h := outPg34 ⟨i-2176,by omega⟩
                rw [show 2176+(i-2176)=i by omega] at h
                exact h
          · by_cases he35_37 : i<2368
            · by_cases he35_36 : i<2304
              · have h := outPg35 ⟨i-2240,by omega⟩
                rw [show 2240+(i-2240)=i by omega] at h
                exact h
              · have h := outPg36 ⟨i-2304,by omega⟩
                rw [show 2304+(i-2304)=i by omega] at h
                exact h
            · by_cases he37_38 : i<2432
              · have h := outPg37 ⟨i-2368,by omega⟩
                rw [show 2368+(i-2368)=i by omega] at h
                exact h
              · have h := outPg38 ⟨i-2432,by omega⟩
                rw [show 2432+(i-2432)=i by omega] at h
                exact h
      · by_cases he39_45 : i<2880
        · by_cases he39_42 : i<2688
          · by_cases he39_40 : i<2560
            · have h := outPg39 ⟨i-2496,by omega⟩
              rw [show 2496+(i-2496)=i by omega] at h
              exact h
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
        · by_cases he45_48 : i<3072
          · by_cases he45_46 : i<2944
            · have h := outPg45 ⟨i-2880,by omega⟩
              rw [show 2880+(i-2880)=i by omega] at h
              exact h
            · by_cases he46_47 : i<3008
              · have h := outPg46 ⟨i-2944,by omega⟩
                rw [show 2944+(i-2944)=i by omega] at h
                exact h
              · have h := outPg47 ⟨i-3008,by omega⟩
                rw [show 3008+(i-3008)=i by omega] at h
                exact h
          · by_cases he48_50 : i<3200
            · by_cases he48_49 : i<3136
              · have h := outPg48 ⟨i-3072,by omega⟩
                rw [show 3072+(i-3072)=i by omega] at h
                exact h
              · have h := outPg49 ⟨i-3136,by omega⟩
                rw [show 3136+(i-3136)=i by omega] at h
                exact h
            · by_cases he50_51 : i<3264
              · have h := outPg50 ⟨i-3200,by omega⟩
                rw [show 3200+(i-3200)=i by omega] at h
                exact h
              · have h := outPg51 ⟨i-3264,by omega⟩
                rw [show 3264+(i-3264)=i by omega] at h
                exact h
  · by_cases he52_78 : i<4992
    · by_cases he52_65 : i<4160
      · by_cases he52_58 : i<3712
        · by_cases he52_55 : i<3520
          · by_cases he52_53 : i<3392
            · have h := outPg52 ⟨i-3328,by omega⟩
              rw [show 3328+(i-3328)=i by omega] at h
              exact h
            · by_cases he53_54 : i<3456
              · have h := outPg53 ⟨i-3392,by omega⟩
                rw [show 3392+(i-3392)=i by omega] at h
                exact h
              · have h := outPg54 ⟨i-3456,by omega⟩
                rw [show 3456+(i-3456)=i by omega] at h
                exact h
          · by_cases he55_56 : i<3584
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
        · by_cases he58_61 : i<3904
          · by_cases he58_59 : i<3776
            · have h := outPg58 ⟨i-3712,by omega⟩
              rw [show 3712+(i-3712)=i by omega] at h
              exact h
            · by_cases he59_60 : i<3840
              · have h := outPg59 ⟨i-3776,by omega⟩
                rw [show 3776+(i-3776)=i by omega] at h
                exact h
              · have h := outPg60 ⟨i-3840,by omega⟩
                rw [show 3840+(i-3840)=i by omega] at h
                exact h
          · by_cases he61_63 : i<4032
            · by_cases he61_62 : i<3968
              · have h := outPg61 ⟨i-3904,by omega⟩
                rw [show 3904+(i-3904)=i by omega] at h
                exact h
              · have h := outPg62 ⟨i-3968,by omega⟩
                rw [show 3968+(i-3968)=i by omega] at h
                exact h
            · by_cases he63_64 : i<4096
              · have h := outPg63 ⟨i-4032,by omega⟩
                rw [show 4032+(i-4032)=i by omega] at h
                exact h
              · have h := outPg64 ⟨i-4096,by omega⟩
                rw [show 4096+(i-4096)=i by omega] at h
                exact h
      · by_cases he65_71 : i<4544
        · by_cases he65_68 : i<4352
          · by_cases he65_66 : i<4224
            · have h := outPg65 ⟨i-4160,by omega⟩
              rw [show 4160+(i-4160)=i by omega] at h
              exact h
            · by_cases he66_67 : i<4288
              · have h := outPg66 ⟨i-4224,by omega⟩
                rw [show 4224+(i-4224)=i by omega] at h
                exact h
              · have h := outPg67 ⟨i-4288,by omega⟩
                rw [show 4288+(i-4288)=i by omega] at h
                exact h
          · by_cases he68_69 : i<4416
            · have h := outPg68 ⟨i-4352,by omega⟩
              rw [show 4352+(i-4352)=i by omega] at h
              exact h
            · by_cases he69_70 : i<4480
              · have h := outPg69 ⟨i-4416,by omega⟩
                rw [show 4416+(i-4416)=i by omega] at h
                exact h
              · have h := outPg70 ⟨i-4480,by omega⟩
                rw [show 4480+(i-4480)=i by omega] at h
                exact h
        · by_cases he71_74 : i<4736
          · by_cases he71_72 : i<4608
            · have h := outPg71 ⟨i-4544,by omega⟩
              rw [show 4544+(i-4544)=i by omega] at h
              exact h
            · by_cases he72_73 : i<4672
              · have h := outPg72 ⟨i-4608,by omega⟩
                rw [show 4608+(i-4608)=i by omega] at h
                exact h
              · have h := outPg73 ⟨i-4672,by omega⟩
                rw [show 4672+(i-4672)=i by omega] at h
                exact h
          · by_cases he74_76 : i<4864
            · by_cases he74_75 : i<4800
              · have h := outPg74 ⟨i-4736,by omega⟩
                rw [show 4736+(i-4736)=i by omega] at h
                exact h
              · have h := outPg75 ⟨i-4800,by omega⟩
                rw [show 4800+(i-4800)=i by omega] at h
                exact h
            · by_cases he76_77 : i<4928
              · have h := outPg76 ⟨i-4864,by omega⟩
                rw [show 4864+(i-4864)=i by omega] at h
                exact h
              · have h := outPg77 ⟨i-4928,by omega⟩
                rw [show 4928+(i-4928)=i by omega] at h
                exact h
    · by_cases he78_91 : i<5824
      · by_cases he78_84 : i<5376
        · by_cases he78_81 : i<5184
          · by_cases he78_79 : i<5056
            · have h := outPg78 ⟨i-4992,by omega⟩
              rw [show 4992+(i-4992)=i by omega] at h
              exact h
            · by_cases he79_80 : i<5120
              · have h := outPg79 ⟨i-5056,by omega⟩
                rw [show 5056+(i-5056)=i by omega] at h
                exact h
              · have h := outPg80 ⟨i-5120,by omega⟩
                rw [show 5120+(i-5120)=i by omega] at h
                exact h
          · by_cases he81_82 : i<5248
            · have h := outPg81 ⟨i-5184,by omega⟩
              rw [show 5184+(i-5184)=i by omega] at h
              exact h
            · by_cases he82_83 : i<5312
              · have h := outPg82 ⟨i-5248,by omega⟩
                rw [show 5248+(i-5248)=i by omega] at h
                exact h
              · have h := outPg83 ⟨i-5312,by omega⟩
                rw [show 5312+(i-5312)=i by omega] at h
                exact h
        · by_cases he84_87 : i<5568
          · by_cases he84_85 : i<5440
            · have h := outPg84 ⟨i-5376,by omega⟩
              rw [show 5376+(i-5376)=i by omega] at h
              exact h
            · by_cases he85_86 : i<5504
              · have h := outPg85 ⟨i-5440,by omega⟩
                rw [show 5440+(i-5440)=i by omega] at h
                exact h
              · have h := outPg86 ⟨i-5504,by omega⟩
                rw [show 5504+(i-5504)=i by omega] at h
                exact h
          · by_cases he87_89 : i<5696
            · by_cases he87_88 : i<5632
              · have h := outPg87 ⟨i-5568,by omega⟩
                rw [show 5568+(i-5568)=i by omega] at h
                exact h
              · have h := outPg88 ⟨i-5632,by omega⟩
                rw [show 5632+(i-5632)=i by omega] at h
                exact h
            · by_cases he89_90 : i<5760
              · have h := outPg89 ⟨i-5696,by omega⟩
                rw [show 5696+(i-5696)=i by omega] at h
                exact h
              · have h := outPg90 ⟨i-5760,by omega⟩
                rw [show 5760+(i-5760)=i by omega] at h
                exact h
      · by_cases he91_97 : i<6208
        · by_cases he91_94 : i<6016
          · by_cases he91_92 : i<5888
            · have h := outPg91 ⟨i-5824,by omega⟩
              rw [show 5824+(i-5824)=i by omega] at h
              exact h
            · by_cases he92_93 : i<5952
              · have h := outPg92 ⟨i-5888,by omega⟩
                rw [show 5888+(i-5888)=i by omega] at h
                exact h
              · have h := outPg93 ⟨i-5952,by omega⟩
                rw [show 5952+(i-5952)=i by omega] at h
                exact h
          · by_cases he94_95 : i<6080
            · have h := outPg94 ⟨i-6016,by omega⟩
              rw [show 6016+(i-6016)=i by omega] at h
              exact h
            · by_cases he95_96 : i<6144
              · have h := outPg95 ⟨i-6080,by omega⟩
                rw [show 6080+(i-6080)=i by omega] at h
                exact h
              · have h := outPg96 ⟨i-6144,by omega⟩
                rw [show 6144+(i-6144)=i by omega] at h
                exact h
        · by_cases he97_100 : i<6400
          · by_cases he97_98 : i<6272
            · have h := outPg97 ⟨i-6208,by omega⟩
              rw [show 6208+(i-6208)=i by omega] at h
              exact h
            · by_cases he98_99 : i<6336
              · have h := outPg98 ⟨i-6272,by omega⟩
                rw [show 6272+(i-6272)=i by omega] at h
                exact h
              · have h := outPg99 ⟨i-6336,by omega⟩
                rw [show 6336+(i-6336)=i by omega] at h
                exact h
          · by_cases he100_102 : i<6528
            · by_cases he100_101 : i<6464
              · have h := outPg100 ⟨i-6400,by omega⟩
                rw [show 6400+(i-6400)=i by omega] at h
                exact h
              · have h := outPg101 ⟨i-6464,by omega⟩
                rw [show 6464+(i-6464)=i by omega] at h
                exact h
            · by_cases he102_103 : i<6592
              · have h := outPg102 ⟨i-6528,by omega⟩
                rw [show 6528+(i-6528)=i by omega] at h
                exact h
              · have h := outPg103 ⟨i-6592,by omega⟩
                rw [show 6592+(i-6592)=i by omega] at h
                exact h

end CollectiveLeaf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  unfold OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1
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
