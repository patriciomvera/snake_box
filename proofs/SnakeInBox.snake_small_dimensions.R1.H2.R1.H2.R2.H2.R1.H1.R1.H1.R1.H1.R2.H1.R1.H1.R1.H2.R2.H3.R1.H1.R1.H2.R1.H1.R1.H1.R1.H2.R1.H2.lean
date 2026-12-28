import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
  let v : Nat := (if page < 20 then (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x3680d903600d703540d403440d0033c0ce032c0c5030c0b902cc0b202c40af02b80a702880a1026809502500930248091024008b0224088021c086020006c019c0630188060017c05d015004d01300480114044010c04200fc03e00f403c00ec02e00ac024006c01a00640180058014 else 0x7081c106fc1a4068c1990660197064c192064418e063418c062c184060417805d816e05b416c05ac164058815e055c14e0534145050813f04f413904dc13404c413004bc12e04b412c049c124048c122046810b042810904201050410103040810104000ff03f00f303a00dd03700db) else (if page < 3 then 0xac02af0ab82ad0a982a50a902a30a882a10a8029f0a7829d0a602970a5429309e027009bc26e09a826909a0264098c262097825b094c24d091c243090824108f023908d4229086c21a086421807e01f707d01f107bc1ee07b41ec07ac1ea079c1e507901e207601ca07241c8071c1c6 else (if page < 4 then 0xeb03ab0ea839a0e643950e243880e1c3860de03770dd83750dcc3720da83690d9c3630d883600d7c35e0cf43370cd83350cd03300ca03240c5c3150c503130c183050c103030c083010c002fe0bf42fc0bec2fa0be02f70bd02f10bbc2ee0b9c2cc0b2c2c80b142be0af42b80ac82b1 else 0x1224488121c48311f847c11ec47a11e447811d847511d047311c846b119445f116c4581144450113c44d113044a110843910d843410c842f10b442c10ac41b105840c102c40a10244080fe83f60fd03f10f8c3d80f583d30f3c3ce0f343cc0f2c3ca0f203c10f003ba0ee03b50ec43ad))) else (if page < 7 then (if page < 6 then 0x14dc52f14b452a14a4522148451f147851c14645181458513143c50d143050b1428509141c5061414504140c4fc13d84f013b04ea13a44e813984e4138c4e0137c4d813284c913084c012fc4be12f44bc12ec4ba12e44b812d84b512d04b312c84b012b84ac12ac4981258493123848b else 0x17a85e917945e4178c5de17645d817545d117405ce17205c317085c116fc5bb16d85b516d05b316c85b116b05aa16a45a816645961650591164058f1638587160057915dc57615d056d15b056b15a8569159c5601574550153c54e153454b151854014fc53e14f453c14ec53a14e4538) else (if page < 8 then 0x1aa86a71a986951a0c68019f067419c066c19a0665198c65f197465a1958655194c652194464f193064a1924645191064118f863218c463018bc62e18b062918a0627189862518906231888618185c6161854613183460c182c60a18005fd17ec5fa17e45f717d85f517c85f017b85eb else (if page < 9 then 0x1f0c7c21ef87ba1ee47971e4c7911e3478c1e1c7861e147831e087801dfc77e1df477c1de47781dd87741d8c7611d8075f1d5c74c1d2c7431ce07351cd07331cc872f1cb47291c987231c886f11bc06ef1bb86ed1ba46e81b9c6e51b8c6bc1aec6b61ad46b41acc6b21ac46b01ab06ab else 0x22d88ad22b08ab22a88a922a0896223888d222c88a221c884220c882220487421cc87221c487021bc8622184860217c84f2120847211884520dc83620d483420ac809201c805200c80220007ff1ff07f91fd87f51f947e21f847dc1f687d91f487d11f407cf1f387cd1f1c7c61f147c4)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x262098325f497c25ec97a25dc96d25a89672594964257495c256c95a25589552540942250093f24f893d24e092e247891d247091b246891924609172458914244c91224348fa23dc8f223b48ec23ac8ea23a48e8236c8da23648d823588d4234c8d223408ce23348cb23008bc22ec8ba else 0x28b0a2b28a4a282898a212880a1d286ca10283ca0e2834a0c2828a08281ca0228049ff27ec9f927e09f527c89f127b49ec27ac9e927949e327809dd27709d927609d727509d227409cd271c9c126f49b926d89b526c09ae26ac9aa26949a0267899d267099b266899826589952650993) else (if page < 13 then 0x32a4ca12a3ca8e2a34a8c2a2ca8a2a1ca862a14a842a0ca8029fca7e29f4a7c29eca7929e0a7729d8a7529d0a7329c8a7129c0a6f29b8a6c29aca6a29a4a68299ca64298ca622984a60297ca5e2970a5b2968a592960a4f2914a422900a3f28f0a3a28e4a3728d8a3328c8a3128c0a2f else (if page < 14 then 0x3714dbd36f0dbb36d8db336c4da8369cda63684da03678d9c3660d923640d8c3628d883610d8235d0d7335c8d6e3594d64357cd5e3550d4f34dcd3534ccd2f34acd29349cd233484d1f346cd193454d14344cd123410cff33d8cf533c0ce63338ccc3318cc23300cbe32e8cb332b4cab else 0x3ad8eb43ac8eae3aa8ea83a98ea23a78e9c3a68e983a50e903a38e7a39e0e7239b8e6c39a8e663990e623978e5a3960e563948e483910e423900e1f3874e1b385ce133844e0f382ce09381ce033804dff37ecdf737d4df337bcded37a0ddc376cdda3758dd53750dce3734dcc372cdc6))) else (if page < 17 then (if page < 16 then 0x43fd0f443a10d143210c142f10b642c10ae42a90a842990a14281087421507941e105f4161057415904a41250484111043410903e40110033ffcff63fd4ff03fbcfca3f24fb23eb4fa53e8cf9e3e48f433cf8f353cd0f333cbcf2e3c94f233be8ef93be0ef33b50ed23b40ec83b18ec4 else 0x4fb53ec4fad3ea4fa53e84f9d3a84e9139c4e4d38a4df53724dc536a4d913624d5d3544d393464ce53304ca93224c793144c192f84b9d2d64b192b94ad12a74a8d26a494124248e5221484920847f91ee477d1d147151b7469d199462d17d45b91604549149450913544a111b443d106) else (if page < 18 then 0x516145751594555151450513d44e511d4465115444510d442510544050fd43450cd42e50b542c50ad42a50a5428509d4265095424508d422508541d507141b5065417505941550514135049411504140250054004ffd3fe4ff53fc4fed3fa4fe53f84fdd3f64fd53f24fc53f04fbd3ee else (if page < 19 then 0x53814df53694d953614d753594d0533d4cd53314cb53254bd52f14b952e14b752d54b452c94b052bd4ae52b54ac52ad4aa52a54a8529d4a652954a4528d4a252854a0527d49e527549c526d499525548f5231483520948151d147351c546f51b946a51a14675195460517d45e517545a else 0x584d60657f95fd57e95f657c15e6578d5e257815df57795cf572d5c957055c056ed5b956d95b556d15ad56b15a7569959c566d5955641581560157955e157755d956b55a9562558155454f953354a951a544550c541950354014f753d94f253b14e953a14e753994e553914e353894e1))))) else (if page < 30 then (if page < 25 then (if page < 22 then (if page < 21 then 0x5b756d85b4d6d25b456d05b396cd5b2d6c75b0d6c25b056ba5ae56b65ad16b25ac56ae5aa96a75a916a15a8169f5a7569b5a656955a516935a4568f5a256875a0567f59e567359c567059bd6675991663598165c5941646591163c58ed63858d563358c962d58ad625587d6185859614 else 0x608581f607981a6065817605980d6021807601180360017fc5fe57f55fc17ef5fa17e75f917e25f617cb5ef17b75ed97b35eb17a55e797975e4178d5e2d7865e017705db576c5d9d7605d5d7405cb972d5ca97285c9d7245c7570c5c297095c016fd5bed6f75bd56f35bc56ee5ba56de) else (if page < 23 then 0x62ed8b962d58b362c18af62b98ad62a18a3628989d624188f623588b621d885620d88061fd87e61f587961dd87461cd87061ad86961a18646189861617d85e617585b61698556151852613d84e61358496115844610984060fd83e60e983860d983460cd82e60a9828609d8256091823 else (if page < 24 then 0x67e19f467a59e767999e567799db67659c767159c166d19a966a19a7668599e665d988660597a6599958651193d64ed93964e193764c593064ad92964a1923648591b644990e6429906640d8f863dd8f663d18f363b98ed63a98e963898e163698d263398cc632d8c963098bf62f58bc else 0x6e25b876e15b506d19b436cfdb3e6ce1b326cc1b2d6ca9b266c89b1f6c51b136c39b086c11af36bbdaee6b85ad66b55ad36b49ad16b35aca6b0dac06afdabc6aedaa56a8da9d6a59a946a45a906a19a8569e1a776969a556945a4b6919a3c68d9a3468c9a306889a206875a1c686da17))) else (if page < 27 then (if page < 26 then 0x73c5ce97395ce1736dcd8735dcd67341cce7335ccc732dcc77319cc37309cbf72f9cbc72edcb872d9cb072b1caa72a5c927211c7b71e5c7871d5c6f7189c5a7161c577155c4e7125c267095c217075c1c704dc127035c0b7009bfc6fe9bf46fc1be36f81bdb6f5dbd46ee9bb66eb1b8d else 0x78c5e3078b5e25788de12783de097821e04780ddf877dddf677adde77791de27785dde7771dd97751dce7721dc77719dc276f9db776b9dac7699d9a762dd867611d7e75f1d7b75e9d7875d5d7075b1d66758dd627585d607571d5974e9d3974b5d287479d197455cfb73e9cf873d1cf2) else (if page < 28 then 0x7d21f427cd1f2f7ca5f227c85f1f7c79f1b7c59f157c51f0c7c29f047c0df007be1ee87b85ed97b55ed47b25ec87b19ec47b0dec17ae9eb97ad9eb57ad1eb27aa5ea77a99ea57a8dea27a7de997a61e967a51e927a3de8c79f5e7a79e5e7479b5e51793de4e7931e49790de4078fde34 else (if page < 29 then 0x81fa07a81e607881da07581d207381c206f81ba062817e055814e04d80f203680d203380c2028806a0198062015804a00f803a009801a0027ff5ffc7fe9ff77fc5fef7fb9fe87f7dfde7f65fd87f4dfcd7f29fc87f19fc27ed5fa27e85f8f7e39f8d7e1df727dc1f6e7db1f6a7d29f49 else 0x865e196864a191864218e863218b861e184860a181860217c85e616e85b6167859a1658592163857a15d854e14d852a147850212c84ae124848a11c8466115844e10d842a10484060fd83e60f583b60ec838e0d9835a0c9830e0be82c60af82ba0a4824e091824208e823208b822a088)))) else (if page < 35 then (if page < 32 then (if page < 31 then 0x8a262878a162848a0e2828a0628089ee27889ae266898a25b895a251892224388fe23a88e223388b6229889a21b8866214884a20c882e205880a20087f61fc87ea1f987e21f787aa1e487661d8875e1d587361c887121be86f21b986e21b786be1ad86ae1a3868a1a1868219d8672198 else 0x8f223c28ea23a18e7639c8e663988e5e3968e5638b8e263828e0237c8dde3758dd236f8d8e3608d763598d5e3568d563548d1a33f8cee3328cbe3288c9631f8c7631c8c5a3158c323078c163018c022fe8bca2eb8baa2e98b962dd8b6e2d58b4e2d28b222b58ac62a98a722958a3e28d) else (if page < 33 then 0x93aa4e2936e4c192fa4bc92ee4b592c64af92ba4a8928e4a292864a0927a49b9252493924248f922a489921648391fa47c91e247691ce47091be469919e4659192461918245d916a44f911243e90f643a908e422907a41d906e417905a414901a4048ff23fa8fe63de8f6a3d98f323cb else (if page < 34 then 0x97d65e8976a5d6974a5d1973e5c6970e5c297065c096fe5b596ce5a6968e5a0967a59d965e5969656594964e5929646590963e58d9632584960e57d95f257b95e257295c656d95ae563956e55a9566558954654d953253f94fa53594b2529949e524948e5219462515943e50994024ff else 0x9b566cf9b3a6c39b0a6c09afa6bd9af26b09ab66a69a9269e9a6a6969a566929a2a6899a2268799ea67499ae66a999e666998a65f9972654994a64e993664b991e645991264098f663a98e263398be62b98aa628989e620987e61a984260f983a60a9826608981260298025fa97e65f7))) else (if page < 37 then (if page < 36 then 0x9ffe7fd9ff27f49fce7f19fb27e79f967d89f567d39f427cf9f3a7cc9f267c59f127c39f0a7c09efe7b89ede7b69ece7b29e927a29e8679f9e7a7779dba7639d8a7589d5e7559cce7309cb672b9ca271e9c6e71a9c667189c4e7119c2a7069bee6fa9bb66ec9ba66e79b966e49b6e6d7 else 0xa4c292fa4ba92ca48a91fa47691ca466911a442906a40a8efa35e8d6a32e8c9a2fe8b2a2ae8aaa2a68a8a2968a3a28a89fa27a89da266893a24a88ea22e88aa222880a1ee878a1de874a1ce864a18685ca16684fa13a844a0ee833a0ca825a07a819a062817a05280fa03a80da026801) else (if page < 38 then 0xa88ea22a886a19a862a16a83ea09a81ea06a80ea01a8029ffa7f69efa78a9e1a7769d1a7429bea6e29b1a6c29afa6b6998a606980a5fa97da5f297ba5ea979a5e2977a5d2973a5ca970a5be96ea5b696ba59a965a592956a556954a546950a53e94ea52a948a50a941a4f2936a4d2931 else (if page < 39 then 0xaa06a80a9faa7ca9eea7aa9e6a78a9dea76a9d6a74a9cea72a9c6a70a9baa6ca9aea69a9a2a67a99aa65a992a63a986a60a97ea5ea976a5ca96ea5aa966a58a95ea56a956a52a946a4fa93aa4ca926a48a916a40a8fea39a8e2a37a8daa35a8cea31a8baa2da8b2a2ba8aaa28a896a24 else 0xac0eaf9ab62ab0aa72a9aaa66a98aa5aa95aa4ea92aa42a8faa3aa8daa32a8baa2aa89aa22a87aa1aa85aa12a82))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def rhs (i : Nat) : Nat :=
  let r := refAt i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r) else prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet) (r-5054))

noncomputable def seedValue (i : Nat) : Nat := rhs (if i<2522 then i else 0)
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
theorem inPg0 : ∀ i : Fin 64, refAt (0+i.val)<11012 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg1 : ∀ i : Fin 64, refAt (64+i.val)<11012 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg2 : ∀ i : Fin 64, refAt (128+i.val)<11012 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg3 : ∀ i : Fin 64, refAt (192+i.val)<11012 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg4 : ∀ i : Fin 64, refAt (256+i.val)<11012 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg5 : ∀ i : Fin 64, refAt (320+i.val)<11012 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg6 : ∀ i : Fin 64, refAt (384+i.val)<11012 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg7 : ∀ i : Fin 64, refAt (448+i.val)<11012 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg8 : ∀ i : Fin 64, refAt (512+i.val)<11012 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg9 : ∀ i : Fin 64, refAt (576+i.val)<11012 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg10 : ∀ i : Fin 64, refAt (640+i.val)<11012 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg11 : ∀ i : Fin 64, refAt (704+i.val)<11012 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg12 : ∀ i : Fin 64, refAt (768+i.val)<11012 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg13 : ∀ i : Fin 64, refAt (832+i.val)<11012 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg14 : ∀ i : Fin 64, refAt (896+i.val)<11012 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg15 : ∀ i : Fin 64, refAt (960+i.val)<11012 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg16 : ∀ i : Fin 64, refAt (1024+i.val)<11012 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg17 : ∀ i : Fin 64, refAt (1088+i.val)<11012 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg18 : ∀ i : Fin 64, refAt (1152+i.val)<11012 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg19 : ∀ i : Fin 64, refAt (1216+i.val)<11012 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg20 : ∀ i : Fin 64, refAt (1280+i.val)<11012 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg21 : ∀ i : Fin 64, refAt (1344+i.val)<11012 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg22 : ∀ i : Fin 64, refAt (1408+i.val)<11012 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg23 : ∀ i : Fin 64, refAt (1472+i.val)<11012 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg24 : ∀ i : Fin 64, refAt (1536+i.val)<11012 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg25 : ∀ i : Fin 64, refAt (1600+i.val)<11012 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg26 : ∀ i : Fin 64, refAt (1664+i.val)<11012 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg27 : ∀ i : Fin 64, refAt (1728+i.val)<11012 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg28 : ∀ i : Fin 64, refAt (1792+i.val)<11012 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg29 : ∀ i : Fin 64, refAt (1856+i.val)<11012 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg30 : ∀ i : Fin 64, refAt (1920+i.val)<11012 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg31 : ∀ i : Fin 64, refAt (1984+i.val)<11012 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg32 : ∀ i : Fin 64, refAt (2048+i.val)<11012 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg33 : ∀ i : Fin 64, refAt (2112+i.val)<11012 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg34 : ∀ i : Fin 64, refAt (2176+i.val)<11012 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg35 : ∀ i : Fin 64, refAt (2240+i.val)<11012 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg36 : ∀ i : Fin 64, refAt (2304+i.val)<11012 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg37 : ∀ i : Fin 64, refAt (2368+i.val)<11012 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg38 : ∀ i : Fin 64, refAt (2432+i.val)<11012 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg39 : ∀ i : Fin 26, refAt (2496+i.val)<11012 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inEq (i : Nat) (hi : i<2522) : refAt i<11012 := by
  by_cases he0_20 : i<1280
  · by_cases he0_10 : i<640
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
      · by_cases he5_7 : i<448
        · by_cases he5_6 : i<384
          · have h := inPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
          · have h := inPg6 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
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
    · by_cases he10_15 : i<960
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
          · by_cases he13_14 : i<896
            · have h := inPg13 ⟨i-832,by omega⟩
              rw [show 832+(i-832)=i by omega] at h
              exact h
            · have h := inPg14 ⟨i-896,by omega⟩
              rw [show 896+(i-896)=i by omega] at h
              exact h
      · by_cases he15_17 : i<1088
        · by_cases he15_16 : i<1024
          · have h := inPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
          · have h := inPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
        · by_cases he17_18 : i<1152
          · have h := inPg17 ⟨i-1088,by omega⟩
            rw [show 1088+(i-1088)=i by omega] at h
            exact h
          · by_cases he18_19 : i<1216
            · have h := inPg18 ⟨i-1152,by omega⟩
              rw [show 1152+(i-1152)=i by omega] at h
              exact h
            · have h := inPg19 ⟨i-1216,by omega⟩
              rw [show 1216+(i-1216)=i by omega] at h
              exact h
  · by_cases he20_30 : i<1920
    · by_cases he20_25 : i<1600
      · by_cases he20_22 : i<1408
        · by_cases he20_21 : i<1344
          · have h := inPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
          · have h := inPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
        · by_cases he22_23 : i<1472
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
          · by_cases he28_29 : i<1856
            · have h := inPg28 ⟨i-1792,by omega⟩
              rw [show 1792+(i-1792)=i by omega] at h
              exact h
            · have h := inPg29 ⟨i-1856,by omega⟩
              rw [show 1856+(i-1856)=i by omega] at h
              exact h
    · by_cases he30_35 : i<2240
      · by_cases he30_32 : i<2048
        · by_cases he30_31 : i<1984
          · have h := inPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
          · have h := inPg31 ⟨i-1984,by omega⟩
            rw [show 1984+(i-1984)=i by omega] at h
            exact h
        · by_cases he32_33 : i<2112
          · have h := inPg32 ⟨i-2048,by omega⟩
            rw [show 2048+(i-2048)=i by omega] at h
            exact h
          · by_cases he33_34 : i<2176
            · have h := inPg33 ⟨i-2112,by omega⟩
              rw [show 2112+(i-2112)=i by omega] at h
              exact h
            · have h := inPg34 ⟨i-2176,by omega⟩
              rw [show 2176+(i-2176)=i by omega] at h
              exact h
      · by_cases he35_37 : i<2368
        · by_cases he35_36 : i<2304
          · have h := inPg35 ⟨i-2240,by omega⟩
            rw [show 2240+(i-2240)=i by omega] at h
            exact h
          · have h := inPg36 ⟨i-2304,by omega⟩
            rw [show 2304+(i-2304)=i by omega] at h
            exact h
        · by_cases he37_38 : i<2432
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedOk (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 5958, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet) j))) (i : Nat) (iok : i<2522) : Sat f (rhs i) := by
  have e := inEq i iok
  unfold rhs
  split
  · exact hr _ (by assumption)
  · exact hi _ (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem seedInit (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 5958, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet) j))) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  split
  · exact seedOk f hr hi _ (by assumption)
  · exact seedOk f hr hi 0 (by decide)

def p0 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 70019015785654117 354731706355619730 170506308351496938 58340561880684222) (.w4 169804678324618762 130650404548186838 129692097608483490 54678994872899026)) (.seq (.w4 103378022713068014 70161235264612198 113656347399489478 170367624078234166) (.w4 204846255734723310 229474134856377802 331905008610906578 354598927481242182))) (.seq (.seq (.w4 112526624934922258 354628184851687258 70159864979200293 134061775899135014) (.w4 112660992955318854 160380755550086354 220465338113894243 70166955879769878)) (.seq (.w4 166432467549359210 353187454350756962 116745837585966898 134344762482697002) (.w4 94794822616026302 54678165692156394 72833864347485706 331652897246349330)))) (.seq (.seq (.seq (.w4 170508666349758298 204846255734723194 196575888202081738 166432201399539833) (.w4 114781392804685623 353189285078836914 109427496867398818 204853535500340250)) (.seq (.w4 166145499448813002 26250945670227270 11330718584839971 111825252615787842) (.w4 160373870807426118 340379866998973766 11369214513843298 110690135737704933))) (.seq (.seq (.w4 60167039374529330 17100676480696334 273812954981532842 159671424341059430) (.w4 335734348829894090 2051449577639010 290587838707204482 352761802456239849)) (.seq (.w4 249459498189657862 159670114693745734 283378890724414166 60168680314175590) (.seq (.w4 226518664784578178 93945174779038738 204846255580718950 290561862799926730) (.w4 26256099625212026 132374433418258266 335734172895749982 211877394032491)))))) (.seq (.seq (.seq (.seq (.w4 205831864535420138 248052123300730630 331652764054526898 170367624086361790) (.w4 335729388101898966 199330307591307746 205829283446067518 278881462856516002)) (.seq (.w4 131389283832628874 13444027467105998 290561862855632746 98729214345807642) (.w4 84936910374766210 95351325596124706 93949186315192974 170367602399324006))) (.seq (.seq (.w4 340379866998969070 16959127375383650 220465385294204518 26256099625210490) (.w4 354458185716279138 196585208100103494 114912161399774413 94505285902868214)) (.seq (.w4 326723730735964646 196543405281976694 220465385038217698 111535260794169010) (.w4 354452370359914938 204846255734723194 331658712602715594 198058829813977550)))) (.seq (.seq (.seq (.w4 207096002350088214 340377118177829322 331652785549673198 25870759284775034) (.w4 212379708630301 116745086240100066 160380755550086354 335734357475787502)) (.seq (.w4 211538046785023 331651359807709246 107041585813628362 52710280539213542) (.w4 212305883783038430 54123780062774914 94508017366664730 198093540528429350))) (.seq (.seq (.w4 159530815795954398 170508644875052890 93101256916275954 26394530456610658) (.w4 196543590002790122 331658712602715594 173187372015129038 353049376315214886)) (.seq (.w4 169804991796284542 354733909757989610 155450807300072522 306178505735212646) (.seq (.w4 331652785737246154 32019022243472459 30196946543247846 299000241051599694) (.w4 79025373362460602 98589795412151114 54678200125558502 89723711603805218))))))) (.seq (.seq (.seq (.seq (.seq (.w4 47930677722548718 26395174941035710 196543590002790122 93108669840435042) (.w4 164034544273394814 354457751992083666 335734353133507022 14714980266904818)) (.seq (.w4 25690920259757358 17106410379350210 150804812380177578 151508525592547530) (.w4 172619166026371286 291961382171119206 112523721685402350 169663936576824530))) (.seq (.seq (.w4 113223423353492082 72550456880202798 98591612330247682 313354747325778838) (.w4 150382604222926014 175295463370690739 204848287045714298 32690880656123338)) (.seq (.w4 251427538167464878 17100581951964106 286476562763678890 340377152633249670) (.w4 152775201505224538 160374149734666562 57493087519450322 163896929170819710)))) (.seq (.seq (.seq (.w4 89440342499072238 169664048103629514 120792548321989050 279582367443788866) (.w4 150663572260069098 149678895293337778 148975182080970902 148271477458800774)) (.seq (.w4 147567764304105582 147145538912063582 146441829978804302 145878862844989502) (.w4 145315895711174702 144612186793906206 143908477876768778 143486252679237622))) (.seq (.seq (.w4 224552918425079786 65233610492286690 9227868315256338 204848420190358718) (.w4 147849909259019722 149820238387023994 354451850668741238 160381189266407530)) (.seq (.w4 153056444655674578 160515849398587838 143205383150964890 152634159203684322) (.seq (.w4 166426424472310518 152352692832511302 84937983122182586 120825283575227606) (.w4 172903471529528450 5419001049980242 35115070644486154 267754353659677254)))))) (.seq (.seq (.seq (.seq (.w4 155448917682758182 204848420234267774 170367911862281674 166145808514355666) (.w4 160381189266407530 261389063173645522 1759822231311022 17672796397699082)) (.seq (.w4 129689597691232770 112663733178146550 60167065434790678 94930345787197806) (.w4 170367941745642622 3734618100011734 123919631243093318 204845564241187278))) (.seq (.seq (.w4 115763500455929290 246089911803121378 56788128639159910 260434724453944390) (.w4 54395844875723990 134336906993011054 92114337627179498 215826794828735178)) (.seq (.w4 159670114431083842 340379867065029170 166286412858730330 166428808054768098) (.seq (.w4 331652785539982662 256635495317415235 19632881784265342 218478555365802) (.w4 282679103150297438 166144038976685226 113223423353492086 256608253171532522))))) (.seq (.seq (.seq (.w4 24986043333673598 19774074751091030 351850174939858 332500942940872290) (.w4 335592228237148530 166151421983400422 16962322651484790 335734357475787006)) (.seq (.w4 335633846595161538 19779185695855409 22483442980946274 207379276917709789) (.w4 115618808115299446 54960242001644278 320113776040416282 134337443872448806))) (.seq (.seq (.w4 40462416765195330 211125680669390 19633491761365054 42011126214236486) (.w4 120823818800668402 112529863308812354 159812419665595550 340379867065029062)) (.seq (.w4 166286412858730330 8937348159570026 123929604296349818 105739280859075022) (.seq (.w4 109003712405244614 348399752078233314 35818298807753682 36806540555125454) (.w4 233406478 0 0 0))))))))
def a0 : List (Nat × Nat) := [(2520,77076437325724395925545007),(2521,27086286275755985067955436193115922461),(2509,14890475348160741386981012638909451126629283897348),(1992,42706621876740518979253985359797018653),(80,5172512150096562304749191693574149),(2476,23386869815921368595639554499840661646147018006533),(2064,221879058649893100183050970863403752628235),(183,41875185059858023544807921663330344964),(1407,2865992879425604167293692278032461558578536452),(2382,121982774052105570852794787889113889176320317715513348),(2322,42373219533591040835610713420103802885),(2519,631410175568476497479480123439),(1015,5172512158256959075534884896628741),(2008,65002803765030646136737568149656120217973383254736763692190400516),(159,10628178246487014568926932120059921),(2384,42373219533590736132211039092437540868),(1780,36162311105955607907176811339516396060962634504881121498788467492749392433842542773594283623361650699)]
noncomputable def s1 := ReplayFast.carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s0,ReplayFast.get4 s0 0) p0).1 a0 = true := by
  simp only [s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : ReplayFast.Good4 f s0) : ReplayFast.Good4 f s1 := ReplayFast.splice4 h ok0

def p1 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 2040760153349073 250724211326386178 159667086583472006 160380755550086354) (.w4 8937348159570026 335730427405341010 114779545734810570 269837615872283186)) (.seq (.w4 29907478906602134 70583288555965718 260442335143595114 155730130514420798) (.w4 31174270929666086 21744712899035734 12314901745958914 204848287047421054))) (.seq (.seq (.w4 113223423356511690 32163277068763618 163896929170818722 54678298868123146) (.w4 164033045515799022 220475517122585062 160374150012277370 316413701696333010)) (.seq (.w4 191903513319245654 240734886195563882 283947200708025314 94507815494026974) (.w4 54116306692409102 335592043777041098 163893677963286650 340379867065029046)))) (.seq (.seq (.seq (.w4 169664224249456474 123929604296348398 142964225036724062 260438319298192161) (.w4 111816336190281038 159530815925066426 169804991960520382 123929604300149462)) (.seq (.w4 94507162917212622 54400040986674690 89863478385248746 66116441046196938) (.w4 114915846537155917 212199605605746 340379866973798750 9087813678465938))) (.seq (.seq (.w4 94515344670395842 163892307983533570 107177916657275446 353325555574315306) (.w4 134343895096164938 65238150300371834 97463758016284934 266214522019187182)) (.seq (.w4 204848420238199998 132374429298402762 220470169932730334 207069993305838202) (.seq (.w4 204846753849347046 99856222402323914 164034544415475202 129693055184309223) (.w4 345026858645785670 134058644597704158 116322688904268774 54678994630416130)))))) (.seq (.seq (.seq (.seq (.w4 89443413415496402 266214522255246850 164034428352270898 166145503571814234) (.w4 220469637171183722 20628004533375610 160381189266407802 86770916438549714)) (.seq (.w4 113366531719366170 352197534041836074 160099658388933994 335734456371713726) (.w4 13304587073687218 167829457190557979 287878843820212534 114912990325964858))) (.seq (.seq (.w4 331653429864893802 160381185173034686 110841017727783542 343435419401912906) (.w4 301254471609679874 287878672142242466 120833881910609370 108725939710135390)) (.seq (.w4 55241940526765562 24983792637117962 164036442667944998 166286241060169562) (.w4 335734357475786858 13300321965515838 204846238572416450 132374137007056330)))) (.seq (.seq (.seq (.w4 226134853839032286 113368004698121453 120825610100348550 207661052718548490) (.w4 164040072001031914 160516287664297662 142922959171816898 166428808195810514)) (.seq (.w4 16687542772933958 320677670915083878 120826146723272454 54961277088375646) (.w4 320113754573577442 164032976606011686 160516287496660178 92538457286709974))) (.seq (.seq (.w4 318597652824790718 10882123219936493 226130283944674742 112662659711962849) (.w4 25026334349010130 209604070961784617 54960465339816182 160090720568804874)) (.seq (.w4 204185298800677322 81138046316779333 58337464942921218 340379867061490118) (.seq (.w4 117868378817337591 59324225104322874 204146588278791090 109433376861913670) (.w4 129690358204665570 113648955685414126 170367941927047610 92544860773749462))))))) (.seq (.seq (.seq (.seq (.seq (.w4 318563404755572414 166428808367776230 123923720159438150 327048859805493086) (.w4 340379866972365913 27242682584502734 318563404743511402 340379866998442882)) (.seq (.w4 142922959171816898 166428808195810514 318605018661070150 30054830602915177) (.w4 270998939442941542 107175688358266018 224550212557672170 81277890297009922))) (.seq (.seq (.w4 89443413401863698 266214522255246850 326451133636879198 163893677934975098) (.w4 354457751992078902 166145782736032474 123919472468497014 142922959154259806)) (.seq (.w4 277720212296901842 66364792313184626 70444969352303658 103375785001946474) (.w4 65233610604615918 94506892076058886 54116293807507106 159674804761600550)))) (.seq (.seq (.seq (.w4 164034432647500338 160516287664297662 123929604296086230 155449450312568498) (.w4 114920952435280974 134340188280392210 55245801484519966 81419126035252762)) (.seq (.w4 111399762979653130 70766037507858 34974324678262794 92538062086415450) (.w4 160234516339166398 160516287664297662 123929604296086230 155449450312568498))) (.seq (.seq (.w4 82122805014603343 89442361182979602 129699158586103138 167829968219209730) (.w4 279441956356030606 262686928077791118 155455085285147210 132373570116980982)) (.seq (.w4 354591883633430494 164034432647498878 169663936657695954 354633532082819702) (.seq (.w4 129695121094939653 251431613918809126 262686928150011790 340379867221131850) (.w4 94515469233099214 279614867319098134 134341000275758769 260437533426779998)))))) (.seq (.seq (.seq (.seq (.w4 241718786002195790 111682049890656742 160234516166544510 160380755550086354) (.w4 94507046956896982 54400040986674690 54678298860653034 279615211066165742)) (.seq (.w4 32018300477316753 29766900324827142 26389552649405082 134338023700237346) (.w4 323913649617440406 83670994810642942 307590312868514390 204853535497457986))) (.seq (.seq (.w4 160516287496660426 54116448655839858 279615210926972302 132367707368527357) (.w4 83679262577465086 340379867221133910 354458185853374926 283939899528353535)) (.seq (.w4 220476092696298070 160374150012277370 107458596780614866 353325555574315306) (.seq (.w4 204853535544249582 94515469224453578 326267962754009810 134342095306294290) (.w4 48629554754948078 212053307098106 182472031326896130 340379866931462522))))) (.seq (.seq (.seq (.w4 111538018056873818 331651930801373286 32163277390680526 37652357139202306) (.w4 107457171080979782 305335820237212802 354457751992081842 331651930781722462)) (.seq (.w4 66364792303620558 70444969352303658 160234516166549990 59748241706915518) (.w4 163896929170819710 54678994652825098 181661919170857454 221028734735156049))) (.seq (.seq (.w4 82124312453251726 331651359601002774 335734357425328590 319548063591662154) (.w4 7918510020175058 23292434626838538 65796801102807218 134344401833626718)) (.seq (.w4 160234516080429626 54678994886661822 13309938297407982 67247456301551042) (.seq (.w4 73879891280205 214135651215152154 117867837645331458 13301743675181006) (.w4 156715963013988938 83531708939969062 123926211136786098 207137126556571390))))))))
def a1 : List (Nat × Nat) := [(2363,3306228381684307943232929890803723),(1606,1739645974479272470020516929757527075310370827),(177,2241465841115969450811065710694304663185104900),(2506,170159960408408241005908520326153038438404),(2326,619037123106257979993920610449),(1973,539779639417951998539636908037),(2519,77076437447323785357697071),(1986,42373564428647417527916408508856524805),(149,5172512150096525325695400871845892),(471,141149505765300298182721560),(1471,2477247306561849885944120474906211413884802939539506765014479892049368229466725740129421392291990470983204868)]
noncomputable def s2 := ReplayFast.carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s1,ReplayFast.get4 s1 0) p1).1 a1 = true := by
  simp only [s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : ReplayFast.Good4 f s1) : ReplayFast.Good4 f s2 := ReplayFast.splice4 h ok1

def p2 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 159670114625853181 354457751992083666 169663940780691918 354598347710730866) (.w4 163896929170819710 313354747325777534 20487433422737974 265226523991051394)) (.seq (.w4 11055239663915330 30188193399898458 160516287500059478 13028463472349810) (.w4 267511675415498090 253823150499368597 116747731752652350 29907616176472758))) (.seq (.seq (.w4 159812299363655090 102673205561856758 266206610706601726 120823531190293042) (.w4 132336587234550994 267475056239909302 160093765760000622 54678505019085258)) (.seq (.w4 120828139829266926 278844312612447442 2041211152696758 11330078835016530) (.w4 26247642619773178 305333393403619174 326731277012635286 267474437818091854)))) (.seq (.seq (.seq (.w4 72558707312236286 159670148973135362 204853535544382002 166426974425523658) (.w4 351605963640218950 75368840001815714 352480413477832790 290561862644475738)) (.seq (.w4 335734172895743338 13450066006812451 63972109860939554 84944392274773706) (.w4 283376768955778570 94648870762651714 226522259785582106 131387003432543922))) (.seq (.seq (.w4 83670994810638002 354457751992078778 335734357429261034 120831665812481886) (.w4 335561915556635858 335734348997533470 123919756041718974 348576468708167018)) (.seq (.w4 191905781052934781 305333578129016790 10915215086780698 111393724185379034) (.seq (.w4 152916025150086910 166145782728691958 340379866998443198 120823531350196330) (.w4 95322984279385298 134062583248652654 260298084587995846 169669859236187262)))))) (.seq (.seq (.seq (.seq (.w4 279577844871533294 123919756098344638 331658527919115626 265227967149609422) (.w4 260266895290991582 260339556654450646 305330610201493633 11895914957446374)) (.seq (.w4 211263010314834 8243294344781170 80857696672094330 13028854282651974) (.w4 120831691590795370 166145499448812754 114782243236549242 116752493933862666))) (.seq (.seq (.w4 94511560850083562 305331632421011834 80855656607589674 331651299385478834) (.w4 354593279643690842 280422239510400190 3597338222597822 21085684680693882)) (.seq (.w4 334328876513952301 226661815991469534 97752397055855594 198089692095521522) (.seq (.w4 132367707535903362 306176538428118966 21044036305758050 331652897246353530) (.w4 335734357428474318 91552560223037278 279585408187047714 83678412012028503))))) (.seq (.seq (.seq (.w4 132338399710749906 204990472138594522 54960628544768026 205127777731806730) (.w4 123919472559464934 492746584040522 273812954809697254 280422239443816770)) (.seq (.w4 169664241419625682 354598347710468846 204851946339896510 223847013833352650) (.w4 72978643524985938 54396716514609686 305336240989866634 492746584038738))) (.seq (.seq (.w4 42013922025472106 155452912051756474 169664241419625682 114781667552989934) (.w4 340379866997525062 81419701553505355 64537967659259586 160234516141115642)) (.seq (.w4 92540076326069458 322123314042440234 335589346574798569 340383736982217666) (.seq (.w4 279578523493929422 216077205393968278 101689164255270498 54396725114375118) (.w4 94648862261322718 207660953727338010 109004339662758794 134337890570800770))))))) (.seq (.seq (.seq (.seq (.seq (.w4 27233526507438838 280422905448566122 112523180650733322 340379867221135926) (.w4 354628464024555982 12605031082033717 279863279753959546 80582075579567554)) (.seq (.w4 340378505556724862 132367295182606962 279901801182332370 30047456167534829) (.w4 70583447467924746 69035519760475742 100702945185828582 77197396738640814))) (.seq (.seq (.w4 279858967398647494 97042589226182462 170364956895549182 166145808514355666) (.w4 114781667523495086 26955186842438806 132366766771474050 120823964954331686)) (.seq (.w4 340379867221135822 134053091426732975 94929894916298442 103515633224583434) (.w4 113364877956419306 340379867061490118 120833379556332266 160380489194605758)))) (.seq (.seq (.seq (.w4 279856892994421043 331651930838606818 92679416987615822 331651303672973942) (.w4 170367624086361790 275079277657428718 30048375034413062 54116448441144466)) (.seq (.w4 52435501483362558 42155948077154894 114775109295869678 331651930822476082) (.w4 340379866997395918 340665241924577087 207102947293859430 80996076030987210))) (.seq (.seq (.w4 69036713873311986 160234516209014758 170508666517395134 103515925543850618) (.w4 205305705562443442 129699746991905901 253404167943555782 81138406952608738)) (.seq (.w4 94648857925060122 103523209620559562 335734357587465918 331651930832964970) (.seq (.w4 354458185603027406 117869731998246719 13018628053470658 63971508684786794) (.w4 61152197535533082 95351308416780654 120828006481595018 205310129219249362)))))) (.seq (.seq (.seq (.seq (.w4 23153531072745021 83389433726567938 105204723667244706 113651515501511026) (.w4 170649416722485698 163084459055845042 204703405114986113 99291202227736294)) (.seq (.w4 98592832098077614 77337725993945886 72833310279665354 20765099701635090) (.w4 183739055409532034 353466301599260730 204848415896439934 169663940781221322))) (.seq (.seq (.w4 120827237906977522 10771312283291314 99541565762774878 98594223667480622) (.w4 54678346084059934 134061775710783510 20759408764065534 163893677934972034)) (.seq (.w4 169664241419625682 73679112959529714 163893678062509250 115906639751090922) (.seq (.w4 273671555982334899 123919365242159622 332633562683736622 129699991693104162) (.w4 354457752033626206 160374471861408378 97607669747229906 58478258282890762))))) (.seq (.seq (.seq (.w4 54679523095677726 163892239174141974 286164423078520670 181340762717750666) (.w4 166427154801301626 113084489706148899 196400073489580414 81702211831013434)) (.seq (.w4 52430248598505762 160516317742173342 335733382352147182 203863146306801002) (.w4 72692572797347678 259064758681798418 191481262365672273 211263017124698))) (.seq (.seq (.w4 352061555189030258 113648904136753538 166427154638776154 335740099766977710) (.w4 73716153950211434 196121677922242109 29910815927109914 159812299363657418)) (.seq (.w4 155452369582793938 212165188984250 80573129087057922 29733254666456426) (.seq (.w4 290275165106537114 134337495412967746 13024787017436610 113655445443906666) (.w4 279896892226475710 0 0 0))))))))
def a2 : List (Nat × Nat) := [(1471,15643744287645361381423),(1884,1282553032127420211156475944971),(2519,9408744790732002828335),(76,42207431211575443956067804322363555887),(747,1188488936714623085932213182493),(2511,42041277712109885516991669968021438511),(1458,5363764815077001404718487776486761009277952016),(1158,36391693621892326541375253413324341295),(1448,76774205987916527966756911),(1772,5531254551403167731024038501126061060139540496),(2310,4739236420290156375361876593076831816616484880),(1288,1817664559588804604741741926634231620650246173),(1840,4739181973117566466731090129212336263307690031),(523,33400159813125902273591144294985883665),(572,174435134627526523168049067207653048260004150369889961942446243846),(1988,268785843729318860926793873541733580564322990113417464860948769434418682762284708642131483668088472338438)]
noncomputable def s3 := ReplayFast.carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s2,ReplayFast.get4 s2 0) p2).1 a2 = true := by
  simp only [s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : ReplayFast.Good4 f s2) : ReplayFast.Good4 f s3 := ReplayFast.splice4 h ok2

def p3 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 170649408142384913 134484915922997874 160380489194605930 10771393768654894) (.w4 279895182842603358 134337920782640613 259031305206958354 170795759043154978)) (.seq (.w4 335733382352147186 203863146306801002 68334971103848286 57633837639607054) (.w4 84938856050919114 13018627892905498 94648857963203690 134062381441026290))) (.seq (.seq (.w4 203860500582440130 159670719965893146 166145812810377050 354592206065177210) (.w4 114776316177878378 315746640542994971 61152197535532826 95351308416780654)) (.seq (.w4 315784633700649610 253548968667450981 116745842112407350 215264282896305898) (.w4 123922955618296590 159670092902760830 170373546846262974 354592205791761134)))) (.seq (.seq (.seq (.w4 26249790278018374 160380489183859226 290281730979105982 215264282839158006) (.w4 160380755550086354 279901925769941738 129696396864067705 263112112704391262)) (.seq (.w4 58620176912947502 54959748082763438 279859384048485898 354452366061014142) (.w4 134475956621218518 203860500582442310 331651578563209054 239297456299250126))) (.seq (.seq (.w4 54117663939693334 8376460005941034 84091806789476126 68336591469481410) (.w4 159670148830012442 166151422195603134 305333436413322566 26258362938230830)) (.seq (.w4 160380489183859226 333483033188076734 228321568522444274 105204062251984690) (.seq (.w4 31034130341238474 52434891337433942 203860500361711330 335740095663773374) (.w4 26251044454338286 160380489183859226 19070387323438999 275634377641893870)))))) (.seq (.seq (.seq (.seq (.w4 276909557678936486 47500407887171906 114914948948498778 196400073576614830) (.w4 30048400845899138 113648955983855618 354457751992078786 42155956716114546)) (.seq (.w4 73686321128738542 331651578690601706 117838727515935182 13443640741405454) (.w4 120828006497583474 315789057578181842 265229999500624429 286724417834521202))) (.seq (.seq (.w4 256076522391933250 134336722510485850 204845662907729354 42155956715988426) (.w4 114781667728494318 331651578690601706 51447782416159182 110691540216513922)) (.seq (.w4 59324358196527662 112943975637778438 84233953131306778 84660104022263110) (.w4 54678191535883946 129691818232980522 20342887236575718 205269064906900042)))) (.seq (.seq (.seq (.w4 163047835585283990 159812290773716094 354457751992078790 166286412859380470) (.w4 354592205791761018 160380489183864134 13444026251185342 198795153365336906)) (.seq (.w4 190074849401178282 280141327088422630 132371637283785478 101402191484756026) (.w4 320673423178664122 54396707894529770 72693135448679466 207101435499843174))) (.seq (.seq (.w4 112660992955056710 159953157111090302 204848420238070218 170367911862281674) (.w4 166145812809322962 354592205791761014 203903682208141774 216249503915369)) (.seq (.w4 276909557728222522 353182176723931462 354450798374356426 354592205791761010) (.seq (.w4 280183400896729550 128284091115703957 72974339957524222 117870556389116270) (.w4 13443640731309778 196400073500855402 333477480833424126 331652768393661598))))))) (.seq (.seq (.seq (.seq (.seq (.w4 160375580240713406 275679801119412974 152775210236452821 340383736890465390) (.w4 220437060949709426 226808858556047222 217660195914190438 226526593317668378)) (.seq (.w4 134059426347024754 91417410488960466 164034415579434222 166432897172313790) (.w4 335740099766977710 163050601588400614 114776316177878378 123921332210540187))) (.seq (.seq (.w4 80575624447072578 259031438376641562 204848304270550846 170649416903763402) (.w4 134484915922997874 163050601588402014 275638410467544426 186663881964725458)) (.seq (.w4 206252466563255030 340378612934449446 331652785549415126 71997149000931099) (.w4 23436706796210274 208083733175278630 159812299362602722 305333483691643638)))) (.seq (.seq (.seq (.w4 134335524233224250 92686457377335130 123921332351342270 208120455329550002) (.w4 54960963656426461 80717985496761858 115902855967215206 123922955592210202)) (.seq (.w4 29769391150793086 134335524190885326 73684486970746686 164034432647498910) (.w4 354592205791766362 114776397663249734 163084459055844714 354452340166951217))) (.seq (.seq (.w4 160380489183864670 323066102411727387 129693635057886306 26952030056287978) (.w4 160093765750162182 331651578688246218 54115920119009742 89581088675536270)) (.seq (.w4 89440342505359622 93213403721179850 93807933449766826 340379867009977246) (.seq (.w4 170508644884222682 163896929170819710 313354747325778530 99716600480109110) (.w4 104824365651789266 301392928411813629 13443881355386090 196400073669807210)))))) (.seq (.seq (.seq (.seq (.w4 292382134233666662 323066862501825442 159670149014162342 340379867061490118) (.w4 170649408142381814 120833379522774190 99855187219383970 89299596449744410)) (.seq (.w4 266206610706601726 98594640095021318 164039105506117138 327712243229594326) (.w4 104959876365094578 13443881434418453 30053447418449002 42154346220814338))) (.seq (.seq (.w4 160380489183864134 134196418729648795 311666730686942114 104922308053634662) (.w4 170508666358534702 63544837985997554 72556495387167510 55242567541261826)) (.seq (.w4 54679523095677430 169664048288565742 132373608782171262 62948044788147410) (.seq (.w4 243970255092385690 113091889994867062 130677251270574462 310261786733909094) (.w4 213852205111649766 113649561361387242 204848304270545338 170367941927052746))))) (.seq (.seq (.seq (.w4 335734486278279894 331651578868993774 63544730542215630 266206610706601726) (.w4 58478417204679218 313354747325778838 104959957965804086 353182176782524093)) (.seq (.w4 354451464230077898 335740099766977710 207100108538973546 163896929170819086) (.w4 104924773593715254 62982115751796507 113091890105748758 183736572870721918))) (.seq (.seq (.w4 30054873502778190 159670149035786242 170508679402297022 160380489183864134) (.w4 207097153346143906 163896929170819086 93205157536404022 93807933449766826)) (.seq (.w4 104783155541773238 280139725174146510 98589713951820710 102669666401454690) (.seq (.w4 89441411979479830 163052504482121218 164034540025220222 169810596892841662) (.w4 170649408141726442 151883502 0 0))))))))
def a3 : List (Nat × Nat) := [(2369,1272641050697427403911498956847),(2328,8043685729283133153341),(744,82416963536528277132598434033719828545),(1158,5152237179618089499641234156167215)]
noncomputable def s4 := ReplayFast.carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s3,ReplayFast.get4 s3 0) p3).1 a3 = true := by
  simp only [s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : ReplayFast.Good4 f s3) : ReplayFast.Good4 f s4 := ReplayFast.splice4 h ok3

def p4 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 331652785754804761 115059251221402139 116743338044755690 170367911849170622) (.w4 160374471980946134 266206610727052498 89440342531707442 305300323316736714)) (.seq (.w4 33710543632926806 115623090186556830 160374459249922610 56789828497155282) (.w4 182610350761512550 160093770045399526 93277174486082770 175572544414489845))) (.seq (.seq (.w4 268181939257675366 3317963199291014 43709119901535310 333477480818475862) (.w4 166145490634607742 335730564969337462 72556495382317122 97506016297946850)) (.seq (.w4 249606828505497733 166425462270002110 271560961888650175 33715946445540966) (.w4 30053013626363306 1196434025809126 211121264985182 23434365964977586)))) (.seq (.seq (.seq (.w4 110552847015937446 64112881946401302 134196169534933286 208226463505649378) (.w4 160234516123683386 166286546003371866 160374471861408378 94507278885135570)) (.seq (.w4 266206610706601726 89440342520304178 354593627539448522 204848390085872742) (.w4 323207680436839882 208266419589808878 130678355029460729 29776396243111054))) (.seq (.seq (.w4 30053808400045518 134340459098734594 170795759100168762 166286412859642606) (.w4 331652785549804718 207097153396483398 163896929170819086 89440342541797638)) (.seq (.w4 354593627539448522 204848390085872742 60589405451953610 13725356242570518) (.seq (.w4 335313059661161958 213855357541228606 37512809437925098 111677329547005126) (.w4 354457751992077470 170508365710824182 134484915922735858 63546380062888398)))))) (.seq (.seq (.seq (.seq (.w4 54115778521139838 104359328111730062 164039105506117138 92158691822605338) (.w4 130680244863959873 352195566781662038 109990446886625046 13310239066623026)) (.seq (.w4 160234507533749326 166286413017716414 204747982400586806 340241178354718841) (.w4 241722904875831018 181487238548490194 224552372865269866 58481951972855234))) (.seq (.seq (.w4 100840079194262114 59745277934373502 266214522019187182 164034544316255358) (.w4 169810596892841662 166286412858724818 354592205791761018 163054626213007822)) (.seq (.w4 155445619142204815 17241916667527174 271976637225829798 112520779437252306) (.w4 42155956716114546 317857350590564923 331652897199293186 187156062709680082)))) (.seq (.seq (.seq (.w4 249185955892764297 213572026995381446 92116467907103306 169810596892841662) (.w4 354592206065177202 163047784330105294 187154993319972030 74326580861865)) (.seq (.w4 132365268113630262 92682153936882306 204853535544380518 335734460499043786) (.w4 51973836546182242 263251024618128238 255333932172510554 39935595948737646))) (.seq (.seq (.w4 16819377671439798 129693686577963126 110551030322893614 30895918329307634) (.w4 37928867186938242 187114590513597890 354450798533609426 134475956625019626)) (.seq (.w4 335739399711434590 204851538317085886 348929129389565386 213605609448742538) (.seq (.w4 64248761823070553 115054054339577794 84796464919156626 84936725760640642) (.w4 94514554298238498 112522518984067734 164034411172269214 169663940939552446))))))) (.seq (.seq (.seq (.seq (.seq (.w4 331652785549804718 13310238110098758 94227839496555970 340379867221137382) (.w4 100707346570644558 130678849019251762 113364706469544626 196400060615953686)) (.seq (.w4 335310478423164878 164033010972695770 91554939686032106 30050836367611582) (.w4 3312143686107138 335739399711428334 82552439262977243 130681236961035998))) (.seq (.seq (.w4 95355538962975086 205549977535448602 69878123707310582 191758785811910370) (.w4 259875871976786490 36804186838473326 157702873315083094 169804648194837630)) (.seq (.w4 134479873634407146 114774825824227790 110841159649004074 128254968307318878) (.w4 14709109847823814 69737313182360378 84941553302964094 58619670232237578)))) (.seq (.seq (.seq (.w4 54962028707646102 181207425560545910 92681982181054162 19783824168781602) (.w4 277604706723630530 3315261893057982 159670114539736142 160093770088124866)) (.seq (.w4 169804991973626314 170649408141726442 42155956716114546 331652785754803950) (.w4 91553238824854854 163054767828835726 180497497466377415 305333938867079122))) (.seq (.seq (.w4 112660988660094718 160380755550086354 18086337082332927 128288948922164510) (.w4 210201834948725974 16537451691969442 98731306115734838 54965292846091954)) (.seq (.w4 226526593290805746 163892239081740206 340379867065029166 170508644884222682) (.seq (.w4 335730564969337586 52147339090663166 52288072224149218 305797499063832302) (.w4 66504448359605021 100704263759137722 238486234813893538 55247493677778814)))))) (.seq (.seq (.seq (.seq (.w4 72974717823944202 54960877656802922 113652434788885234 159812299410444730) (.w4 169804991796285998 170508644875047658 204846208281285362 52147339090666954)) (.seq (.w4 52288072224149218 169704347824230126 6264362380631457 52010295176401310) (.w4 774058636543250 20196424578826266 16685121475255274 166286412821502090))) (.seq (.seq (.w4 37928854082753146 334507946664201666 78720454959369 3307930142441478) (.w4 273102665968689419 18934773509855862 130675477345804554 317021382424071742)) (.seq (.w4 334466070684961478 70309119403956346 3312508663564226 134056553194529254) (.seq (.w4 52144839359663850 91556056393780470 42155853729959102 335734357600702190) (.w4 331652897198510542 335775280035862206 350084504704067269 3170078893221586))))) (.seq (.seq (.seq (.w4 129551815164759762 52428783976523366 52147317824100030 349707720144260806) (.w4 299701518964824185 70383781217226 349672578657494542 133351478515666530)) (.seq (.w4 204845005635391190 331651952531023306 335733056179732570 298017492313745107) (.w4 16677420525199639 221034953532843658 33989411579306302 354452237183951126))) (.seq (.seq (.w4 305337993251327250 335733339487275470 5006568405804242 333202473015673802) (.w4 348257906470489658 52711551779933906 229896433257096862 70521247302850)) (.seq (.w4 354451429923424718 340379866997918966 305330077932523206 117737579980066238) (.seq (.w4 113933942899451206 65376598570637038 54683508793481638 85926964791806926) (.w4 170232736232310282 114774572232943210 1859 0))))))))
def a4 : List (Nat × Nat) := [(1286,76774833231258235794628673),(1479,1094414560119007833566566948925),(654,42205585329074898609629438124516302879),(219,2832368885888978422557851196708226068147200014),(283,47136104127480981330835411398236639761627768766476),(1517,85405495192077108286739156134892265486),(2382,359201754838463091165298105400939499870525081975791633),(2114,27678882309606661104742812473498904649362831515665),(2385,905313140131504175),(2484,1817725818225160222832885925275782684092923929),(2117,45196672721760118620590180814341390340),(304,1817725818225322519248521001502853251486572576),(464,354944879808188491902145350256088874494499726604362391616057227245119739781370311501283339059680668650310162969743436340220752150534)]
noncomputable def s5 := ReplayFast.carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s4,ReplayFast.get4 s4 0) p4).1 a4 = true := by
  simp only [s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : ReplayFast.Good4 f s4) : ReplayFast.Good4 f s5 := ReplayFast.splice4 h ok4

def p5 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 345865334869264193 133352848370771730 114219117205198586 349666372225143418) (.w4 123787939049701466 91974081157072846 159530815797005438 133077682809147950)) (.seq (.w4 111819497482560838 335030717316769491 290130334597317162 354457485538435346) (.w4 273076137027900026 5006920402406590 42152159814422234 133348871254774438))) (.seq (.seq (.w4 351880214436062906 157700438322908350 3310816618555078 223528312291266254) (.w4 290554204837579726 162203457960350922 159536704419073750 204846122384428278)) (.seq (.w4 331651952291423690 335738596728049358 23714986372407363 85219794270228094) (.w4 350095061488829962 52288055119776306 191482219991991754 70400961086294)))) (.seq (.seq (.seq (.w4 220465337825560386 116752563618122910 204846122384429690 335029544637769162) (.w4 133070707917131110 305340626187527378 349103116486026566 37513887429627606)) (.seq (.w4 45389405782214090 74451121930794 114771574516164370 155455299932462378) (.w4 3311400769888322 164034411129939642 111826055712679770 305340226957020518))) (.seq (.seq (.w4 264808225169121347 188241486903317194 492918393209062 152207750427639814) (.w4 155590037310607602 264808225169114379 188241486903317194 492918393209062)) (.seq (.w4 33989149294526470 117735123176456314 31596624881714610 264519886787643334) (.seq (.w4 152916025034349862 354452009572176118 88322091986914410 204853535515545290) (.w4 45433270135760330 156153399635805597 259172897493815998 48485630530233966)))))) (.seq (.seq (.seq (.seq (.w4 220431636269171586 33994788558667834 340383736682447818 320539509385437670) (.w4 54397631382755762 18228556409936290 128141489679046454 4856480583713742)) (.seq (.w4 160093769941450882 133210728104661558 340379867221135046 199467269831724750) (.w4 215089834951330 348115223280552238 110550334444606758 180081787646581838))) (.seq (.seq (.w4 166712396314122322 354454427735102370 32584798126017074 35678012025668078) (.w4 305336739275538434 335733339487275470 158410430713111762 32620652570022290)) (.seq (.w4 114775332619753269 170086260725324530 204853535515544014 288413705772148170) (.seq (.w4 304073653711080318 230883884889344290 130541427325999518 352507310317750) (.w4 32580885325479942 158404868686810386 50174192438020038 123782153665977826))))) (.seq (.seq (.seq (.w4 25122838134588830 45394598283247618 133352844078680770 52144839359663830) (.w4 163753069339545306 120685808724944730 133210728104666834 331658137077751874)) (.seq (.w4 42257817396385470 221455954970215862 169105410335379842 34411353141711891) (.w4 336152446567252118 169236892024374146 340383736884041850 33988233392660966))) (.seq (.seq (.w4 8092420617864150 70022803998971110 262553857033175042 34414973937193210) (.w4 354452881572434354 133210728104660074 204853535704288966 33988233400001994)) (.seq (.w4 8092420617864150 31599159051097318 123778623221203498 152775210336197982) (.seq (.w4 354450798281298162 133210728104660074 204853535704288966 101967352256112074) (.w4 108443923696259558 54687219514018710 320249806250776358 198235240165220910))))))) (.seq (.seq (.seq (.seq (.seq (.w4 279020267712613566 264519886787643334 163893677934976294 116746653920989750) (.w4 88317964695309418 204846247140986566 45391909567407562 212629406447898314)) (.seq (.w4 221459489618596553 305333393668511642 331651952324970958 116602300057065150) (.w4 120691263256724746 131209012453779154 244961177071593226 27236009024493366))) (.seq (.seq (.w4 54403842083064522 229481771340730070 132223379407054466 337991641775017406) (.w4 169236831896142378 212588724453316730 163893677934970034 160803397473866286)) (.seq (.w4 349665972857408758 133069990490350054 204846246940714194 45391909567407562) (.w4 42337045537951434 165164605945615049 133351761700786406 349665972857415514)))) (.seq (.seq (.seq (.w4 133076162324007374 340379867221140806 117693016390831346 94646684708833034) (.w4 320391415584853630 256078751440508506 132223671644789350 297874847944608462)) (.seq (.w4 164033010868880214 88322091986914410 133070097830185550 300309003347371218) (.w4 106195426654883453 288441488877093482 97326658421194898 155307771957288378))) (.seq (.seq (.w4 166711674862378182 133213034366440030 133070097755606738 117727967736833234) (.w4 80683223418822 133639563331182934 116743131757086174 120691263328823130)) (.seq (.w4 335739666040825554 276202180929035659 220475877958690434 337991169426267530) (.seq (.w4 300263433554952746 354457485618124950 349665972857408758 133631630590943718) (.w4 300308861462054366 129549680786348645 113649557291345542 133633928436715206)))))) (.seq (.seq (.seq (.seq (.w4 222154325319654795 7812015104660710 210058468818885222 70020493444711146) (.w4 152634472847838654 133633047939191014 133209417894659550 204846882771640386)) (.seq (.w4 331651952531023306 335739949430279274 201327500507127875 237777728276202146) (.w4 26256610665500258 91833923753807006 204853535704288966 108159999322465738))) (.seq (.seq (.w4 81982136195949766 23296038027201326 103381806411350690 237743305220886190) (.w4 206643253738413938 178104114120558166 354448749672991002 340379866995035494)) (.seq (.w4 133634022925995718 57075357656130886 331271250785536478 265370685449248909) (.seq (.w4 299567000516887382 81989695293162238 133078112220941998 221173041134249170) (.w4 335733056005014794 294498964817086747 70701620986738 159667185459209606))))) (.seq (.seq (.seq (.w4 8374681774531794 75198758289647 23721523163110538 97326117225434750) (.w4 26247797249476182 91832596484786458 53132484345007826 113648955722106334)) (.seq (.w4 120685808724944730 331651952283690706 70583443215683006 335739666040823874) (.w4 350271112496841995 184551101779869933 55245565449144762 74382049789937154))) (.seq (.seq (.w4 57072017373996770 160093770092188090 331651952517912254 283234197777323135) (.w4 84937308687008598 95633427681052674 23999815660411322 8374793343009462)) (.seq (.w4 159812299363657442 331651952283684086 70583443215683006 129549680834320062) (.seq (.w4 290553929960723582 349665973083376746 233698508930786630 98024573425353386) (.w4 100595588112122094 0 0 0))))))))
def a5 : List (Nat × Nat) := [(2484,403617117864132101524907491375),(2380,27084622902759361865141182995389194257),(304,272252979478151293438192674328766251794444),(464,46952970395660648574752111460251877021676942270468),(359,5731637264011171545100336027028828053869543428),(1202,5753875403236120349740549102927781593824215044),(1284,19001338992058999141732834192216312472457470803997),(244,1817729899452918689352471269001807777363107846),(2064,403617117384516755608459149359),(1265,2292073236158309922876546900762629),(2353,9334975842036592435345),(322,403617116831042375803134672943),(2488,328071417994545866808405479456851987136544),(2111,27084480908559162364723469572280410141),(1311,40047050283317843675339633709449347104),(59,3579491481428830919439394349579523601786445849),(173,584356968210281381564443394095),(714,474342074279193118292495159913947378463742761047516369785047143375330723823329305)]
noncomputable def s6 := ReplayFast.carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s5,ReplayFast.get4 s5 0) p5).1 a5 = true := by
  simp only [s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : ReplayFast.Good4 f s5) : ReplayFast.Good4 f s6 := ReplayFast.splice4 h ok5

def p6 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 354452241507224361 133077682809145822 351881975397164358 133492576565536558) (.w4 133631836527857370 129549680540060354 117728294260380798 290554685816507838)) (.seq (.w4 204846826978348390 335733339693327818 351889577289131218 27515770383443758) (.w4 354458052539256534 114218593203457734 102389595949147875 265086315769833198))) (.seq (.seq (.w4 171777738965189350 212871402007760482 108725810919838438 86063987144853702) (.w4 54959675027818926 94930337234093578 206957279180294786 41732747788226258)) (.seq (.w4 133350370141210086 113648955779655394 116752563618386358 340379866995042002) (.w4 350270545547431622 105905662308322941 251008400951414418 113652658136353782)))) (.seq (.seq (.seq (.w4 133070097792567774 103241335277823186 131209119639736026 83106189341696370) (.w4 235530283562503806 171635133193586258 83249606754768894 76351923630311958)) (.seq (.w4 84797233740712394 176417342955260946 199920490624911790 94506875114163062) (.w4 91833923510143602 159671682345539262 133634327868673734 268606131763189759))) (.seq (.seq (.w4 19493106669786338 265360536441913354 237776903580222302 354450832713783294) (.w4 163897607832145614 87192257898287546 54119665361815050 133773815300295294)) (.seq (.w4 88879802053365450 331651952517912254 26961649885750598 129555453058950906) (.seq (.w4 87192975305806742 94506883485861958 92819176124123778 53132484345007826) (.w4 159670750069458398 88886394851365426 331651952517912254 216147843712356042)))))) (.seq (.seq (.seq (.seq (.w4 133631875241682677 116751867805115850 60594203091766494 132227854896139622) (.w4 291540797434825726 23154909696167570 210195349448753822 27515787466575570)) (.seq (.w4 108720626779889014 72428270586658 337138313411233314 123781509462428302) (.w4 91271639244147314 98026493487945682 349665852600028890 133077682809145822))) (.seq (.seq (.w4 129559546181264594 335740095548036222 171208952205188471 291583279069340882) (.w4 56929226745384293 343191958289449642 231731793036648542 159529411318319906)) (.seq (.w4 204846216875280862 331651952291161546 307866075510907135 204848420168993418) (.w4 188772045196174794 120685769986610222 297172427505472798 115897873591895190)))) (.seq (.seq (.seq (.w4 54960658615176802 88879802053369010 133072202557101758 16537412039058642) (.w4 257769637120642734 23574235943214582 340379866997794650 331658137077746370)) (.seq (.w4 297031509473526467 288863709928826038 106327930542031714 94649643904074494) (.w4 171353112832713986 129552326321966298 231728185226235122 91839098910477090))) (.seq (.seq (.w4 88879802058084826 331651952517912254 31596332806898218 335733343827460098) (.w4 26960043389855578 56932091575870854 343194913226951250 24849235747610718)) (.seq (.w4 87471409346314242 91834168477550106 52144835140456146 115902954630880630) (.seq (.w4 88886412046571518 354457751992078774 331658137077748186 53385381884267766) (.w4 53694884509451678 76353147597427598 340797505443407374 113648955779652786))))))) (.seq (.seq (.seq (.seq (.seq (.w4 349665852643944282 91834765563470310 340379866994904286 331658137077746370) (.w4 221029532525104250 133213111797352258 305340226961483278 33997197276587746)) (.seq (.w4 258043815045834446 70521247303154 305333543766926862 88738523422074594) (.w4 204853535704288966 221455601870808522 264560611984481630 106327892082757245))) (.seq (.seq (.w4 231162984747829622 264519595049948398 159529411264840530 115900124456882726) (.w4 88745541402561218 331651952517912254 42152871858644294 5420036309976558)) (.seq (.w4 30470604679741462 239750295017423698 54398949896424398 3317821609548202) (.w4 163471461175987374 91834765521659738 340379866994904286 80489958542018)))) (.seq (.seq (.seq (.w4 116189257150829258 116752417763173702 256071922343773691 156155151957432470) (.w4 294353494333788810 11049020269855702 30610410160193554 340383736705909602)) (.seq (.w4 106471153925726694 130539769437948546 29907448589389074 100282515056302370) (.w4 53836154723173914 120687560962933634 113655982360438374 349665852643944282))) (.seq (.seq (.w4 116181599211955938 340379866994904286 331658137077746370 54116805028390415) (.w4 92399862942993238 319688067482456838 74805035552018094 350089692992570906)) (.seq (.w4 88737943812246678 159530944688884958 116470942569009626 331658137077746226) (.seq (.w4 129524135442585278 199787286549168894 91834765342877434 340379867221135046) (.w4 337982648373257951 123782304139247706 170086161891269138 92819876300393566)))))) (.seq (.seq (.seq (.seq (.w4 133218420297501234 133070265330502870 220437258675889362 111534539174782378) (.w4 3170126414255975 120689098676445598 234824534766196582 112523150346358370)) (.seq (.w4 90848743975102298 197809939446175282 94506875114163390 94647621072523826) (.w4 340379866997787214 348821930384101062 237747969743593958 30618218605782410))) (.seq (.seq (.w4 643921034674798 229757985155524210 120686380170027926 110551309389075150) (.w4 234830276999973830 103236984388921054 79030200981195966 55241115655015374)) (.seq (.w4 94648862257382922 54960860458059370 133773678014433870 133359415341944522) (.seq (.w4 163893677936027150 116746653920989750 116470959924520658 331658137077746226) (.w4 350341254672094910 94647621017865166 91834035188992626 96908148301826522))))) (.seq (.seq (.seq (.w4 340974741675083371 133775052217067282 342770226714576358 116751867993853638) (.w4 19492727645775570 180785728519208962 351633063726224070 209067284975390054)) (.seq (.w4 113648955837319590 331651952283559770 133211024490043070 351678044796948174) (.w4 31460345716216137 633896515862686 70937845506234 112519701643334510))) (.seq (.seq (.w4 133351478477924186 340379867221135046 2649073671799254 216667409931634997) (.w4 97179315278645026 131248438974812662 83249542347561874 54396725307705214)) (.seq (.w4 302799036297710370 94084688238414478 91270891968994482 98026493487945682) (.seq (.w4 352620485175218914 52710271879679698 133631084908053982 113648955999462926) (.w4 133072202557101758 349665852803065158 9955 0))))))))
def a6 : List (Nat × Nat) := [(2484,49269667581891812056760367),(2071,9330534886673908030079712940400783),(1836,1366763182741037429672121753760),(1879,702377368559096722380438122915989970747421),(1608,16372649214805481001339171183531834348020354859526114387427357),(1668,5363676350302516924158081118973436961967431712),(410,5192928284428571933644470598525088),(2422,77077913312974669870293152),(2488,49268486733562066453782560)]
noncomputable def s7 := ReplayFast.carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s6,ReplayFast.get4 s6 0) p6).1 a6 = true := by
  simp only [s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : ReplayFast.Good4 f s6) : ReplayFast.Good4 f s7 := ReplayFast.splice4 h ok6

def p7 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 216667409931634997 60871494842418978 251010295087306862 108729693725204874) (.w4 67486166224144746 94648862220027426 92826778216238270 164033011022629602)) (.seq (.w4 161506655456922074 97184172924406466 317894485065928390 133218772622714661) (.w4 123784236962588427 54958386499881418 98034065438483274 161218871309962414))) (.seq (.seq (.w4 354450798399654594 28932224811995610 335733339445864162 351678186597065938) (.w4 352903317291472465 133070003366595106 352944823992263890 331651952518440721)) (.seq (.w4 13582913642866451 99432833251218318 170224644623370978 86063665019688498) (.w4 54959640698882170 94648857962415626 162202740701989490 115900029964986130)))) (.seq (.seq (.seq (.w4 163752936152697982 335733339680216766 350235910727214290 288444633055536907) (.w4 133214906911491586 348820706121944338 305339200146833798 133070097858761146)) (.seq (.w4 225295922053981394 258613941843205085 103234330048403982 84797109223884314) (.w4 213431302392712210 331650779725498798 94085895086478898 204846216850115142))) (.seq (.seq (.w4 100700208263570890 188945015401289262 13021995150546086 213433596094647654) (.w4 60167606371817010 83248885179026382 94506883486647810 103233818982419082)) (.seq (.w4 159529411387918918 88879106268664366 204847483907152130 235569492349101514) (.seq (.w4 288444353620281981 204848415939299918 271420811717879242 309270899313151050) (.w4 13023752027311550 354457485662030946 16541909813105270 66753038083362478)))))) (.seq (.seq (.seq (.seq (.w4 288585426274813842 271415929280734466 250164169174752046 69741526679885574) (.w4 87188662981954578 84936725700216634 94506883486647842 94648857962941078)) (.seq (.w4 206965289496158898 88882911710219978 133492310380973134 133350383026376406) (.w4 113648955781883658 164034540021158330 160803397638100670 116751867993853638))) (.seq (.seq (.w4 351678487080937170 96899498369029005 225295922053974490 123788059254006245) (.w4 225254033059283330 199923299680061862 87189204147832766 54960581265917754)) (.seq (.w4 94930345824028170 314483670998782750 159670149045363330 164034540021158450) (.seq (.w4 88737943578546650 204853535515545294 13162731831403978 94510972411907346) (.w4 159677171265373698 133351478279082546 340379867221135046 13024443340330883))))) (.seq (.seq (.seq (.w4 331651952316195210 68760006273309223 164036416833131278 94506874938919034) (.w4 258466074630752678 84797294127944154 84937202467276322 90851776176261782)) (.seq (.w4 92397032379057674 340379866997787098 319265562008062354 340379867065034578) (.w4 83081111914613862 354170873969187998 120682811013403746 69742613282625794))) (.seq (.seq (.w4 83248996862593386 54396725103101442 95352532500941238 94084688238414478) (.w4 113648341733673362 91836118301086142 133071364804120278 235569758703920338)) (.seq (.w4 92679228834385341 54679406974145770 162207143115819402 133492310253836162) (.seq (.w4 52426310117166798 28932284957394378 159529377202775778 354457751992078894) (.w4 116751867993853638 91832819741533907 87616158245785298 54396725210188570))))))) (.seq (.seq (.seq (.seq (.seq (.w4 74382036850771458 88736728107783266 133358088268877370 20759408764060230) (.w4 160093770048284370 335733339680216766 289435399345513682 288442313584481766)) (.seq (.w4 91833996450664150 86909082103516882 87615045999336334 55245565236284186) (.w4 74522787204630026 57072017373988930 305333934623623642 20618662685904590))) (.seq (.seq (.w4 159812419665592910 354457751992078790 349672411221921478 158970099235984871) (.w4 49331902032186462 11048195640466534 155586575442707846 215768561946946)) (.seq (.w4 30197054184423426 195002182033277782 288450903519077042 159668791588751746) (.w4 164034540021158450 197254260925998938 120683227425868994 133077682809145910)))) (.seq (.seq (.seq (.w4 152956711239099602 253542495910173501 305333320448548922 13440844790304018) (.w4 88745657584389226 91975631600030194 164034449967746762 204846199736046126)) (.seq (.w4 335739399686006218 290416551275954459 133213102946457038 27238723719079770) (.w4 340379866997919078 9967423254499014 339958766990990469 30188197704963210))) (.seq (.seq (.w4 195947414996325838 59611764601325290 216386725226157570 89440789172127550) (.w4 170091032457184778 54115387574255898 160797586379051258 91273189823941082)) (.seq (.w4 117727306408987754 184999843191783806 349668309339933890 204846221174712154) (.seq (.w4 335739399686006218 195978604037701915 204848415939305478 266631124315383242) (.w4 30056316599861250 166283002740279366 195981017896920794 9926066807966206)))))) (.seq (.seq (.seq (.seq (.w4 13584945159676390 185002840806719870 91271068071953158 159812286479929838) (.w4 197254261106348486 133070003324784342 340379867221140806 290411809616986395)) (.seq (.w4 131210661563401046 159951606543616166 266628080166998474 351492704037703226) (.w4 183598004434964066 55241738444802246 94930337196738074 113648268804295298))) (.seq (.seq (.w4 163752953375560118 331651952350668634 116182874892478162 133218420297501750) (.w4 352339984274924870 256954937794429774 196402130700013153 133075135709783770)) (.seq (.w4 340379867014702290 232886185885471143 183602612835780677 158970099241388746) (.seq (.w4 160093770256157970 133636264915707738 331651952283552990 340379867014693146) (.w4 120657587772526282 185819422853628678 212873197169609374 86064120252405158))))) (.seq (.seq (.seq (.w4 54959675056522810 93804433032809110 111816164388702718 290278910223125646) (.w4 133218407550226138 354452361765915806 133070003400550098 133640997653259474)) (.seq (.w4 340379867014702406 131238410240042431 335876898862995918 176696322616919842) (.w4 111820940567060874 113646421649591570 133072168033001478 16546925432382674))) (.seq (.seq (.w4 64532173850346822 193025448917932142 88736723939298874 340379867221135046) (.w4 29484733700836458 197251430498641694 114781667728369362 16546925427264754)) (.seq (.w4 83390997289960774 128142189791880362 13021995150549190 183596007281855846) (.seq (.w4 160093770048149770 9932380498233818 7533048525556910 256919753506882374) (.w4 6883942534870 0 0 0))))))))
def a7 : List (Nat × Nat) := [(2435,2722020398600307910484579993383198706611744578965755887644),(2258,1569466269516951446033733153153509309724823320370518171676),(2507,2843673081406039505374200834246969798154387503),(1837,1569466270613111141484425453268845755548655710680641945648),(1419,5192928274453826968553972561109152),(2442,191585146768069763448376551869633806374977048932646945),(1600,12857061558880534351337313061222663558519897883641858260189232),(2516,27019380150963961629193317699924581196782467479338773673812030),(1673,12857061533435607945799623254861112651012665950699229435789345),(2484,734157662593753135),(1401,734126326042468399),(1086,1332099652751899931273633210415),(1314,212357467142127164251046725507008054951965),(1392,633891194541209495714646974609),(70,76171218961750298689282095),(1894,6510970433204090054271407783010349),(703,8884304533351065347663165368246313),(1825,435601476709059781697170081440894066032688),(1654,6510970433204090054271408118554669),(2503,72845160063566355167191101),(2415,623997044324361143881556303919),(1602,548025596643098724681981135317418519884357521132607369654952777149060246920436313197082296367)]
noncomputable def s8 := ReplayFast.carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s7,ReplayFast.get4 s7 0) p7).1 a7 = true := by
  simp only [s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : ReplayFast.Good4 f s7) : ReplayFast.Good4 f s8 := ReplayFast.splice4 h ok7

def p8 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 114782238954559753 133072168033001478 215511163111810374 123779018405389130) (.w4 111826055712676402 317864909776263279 305339200298749286 225535907547125870)) (.seq (.w4 79026228054007814 54115623806503754 94506883486910830 93804424442874518) (.w4 76352756837059362 54960735904007854 111816164519775506 113648955912553286))) (.seq (.seq (.w4 354452370359914938 115903341382930906 9932114143414746 109996592918636318) (.w4 225577384272008894 228493718434422393 116323539390109078 132226188484877202)) (.seq (.w4 304627979370175086 340939466879208638 293511809453855738 160803397425892710) (.w4 331651952283559634 335733356871221530 170084740145810662 44966755004777066)))) (.seq (.seq (.seq (.w4 98030543352692742 339961790691478094 4574030853872531 219068288312350166) (.w4 34418511955337702 194432218360911442 13587852915180554 354456682585721954)) (.seq (.w4 133636264915702234 5419310277263642 30469681293493190 339954888596199690) (.w4 204853660069595610 342879285858084298 70590323791038062 283240287835858490))) (.seq (.seq (.w4 331651952350666922 30610423203040430 71534857224538 30188197704958806) (.w4 204847496754039522 352903028675028426 133070707603613146 344355469338944838)) (.seq (.w4 204845555671049689 343233670940927434 87471040014787949 201045179380599882) (.seq (.w4 354450798489970138 331651952283554266 123782106691475134 220088493243835930) (.w4 337140336563656845 123785336294016978 354451447020594714 133640997653255654)))))) (.seq (.seq (.seq (.seq (.w4 340379867014702406 30047456227953838 8377472454859018 70159791983627710) (.w4 340379867016398802 268430554552280390 221174875212419394 268495501807260246)) (.seq (.w4 293375500027371257 117728646540496442 337137050651921766 354450798364532174) (.w4 133070003400550098 352346689666753746 268502189175013894 339393806952498233))) (.seq (.seq (.w4 214555952520437766 187394802624957054 60170879306763366 294219607165438030) (.w4 160093770092188090 197254260925998938 204853535515544026 114218717772981706)) (.seq (.w4 51299980617252870 493081600917506 38042500060480354 51299980905223034) (.seq (.w4 275781019654262002 156008951273561594 31596161093538134 194402072961549274) (.w4 184865449307472258 197253977617273158 3175107506315750 175430720303596602))))) (.seq (.seq (.seq (.w4 270716773156857262 268466077226182162 34552090857114866 51300332810862746) (.w4 211121300505690 30048375062724610 109996721749563658 197254261106347134)) (.seq (.w4 331651952283552990 352336605209761470 330637920398675670 175439361970475330) (.w4 116611130297621986 39196449245823530 57923854472807858 29489896461241450))) (.seq (.seq (.w4 5419447744398278 492592067317182 46937376363190938 50461654708721786) (.w4 184866931157179970 155590118917215634 49751258366288830 354452250097028254)) (.seq (.w4 88738523497309906 340379867221135046 114218717569165086 267723529769517402) (.seq (.w4 278985204714903394 115054058663909518 339393807153300798 272546407820367234) (.w4 112525263379825962 197254261106353610 116604494781026002 51300010689496026))))))) (.seq (.seq (.seq (.seq (.seq (.w4 61291573578470535 179796146540580198 130537471477613234 256917184965322190) (.w4 211320441952998450 77197589758411610 49752353632092166 114779838029701678)) (.seq (.w4 159530815797007494 164034540021813694 331651952350668634 133640997827716818) (.w4 114218717761441490 123749079258305250 340518036067254642 101685247128311066))) (.seq (.seq (.w4 77197589758416758 308717075998771702 160234507576480186 133072202392867374) (.w4 131241159019144402 133490248696529562 60308919373694251 75507352746395654)) (.seq (.w4 159812299542169198 110552675099252099 63263547791313982 61293124009658298) (.w4 211322824571980878 63826136837982366 176699599624406714 160234507543188866)))) (.seq (.seq (.seq (.w4 331651952283554358 113088123260309050 113656274325015658 24280809503264402) (.w4 92398235006213254 73083854241732286 245378016469387922 120684700566226514)) (.seq (.w4 193728560789791114 113083312885007658 256917184819957306 30048495529563186) (.w4 116606650541998222 354452241507224734 88738523497309906 340379867221135046))) (.seq (.seq (.w4 133493586104615194 170084740356056510 56938482569352327 13027436932571978) (.w4 253539485187116138 349673106799791230 335733339445859814 204846753729553618)) (.seq (.w4 302059255047071178 109433642944895086 305301513186907838 110690131415474346) (.seq (.w4 30047456116286830 160803397425104170 335733339445859814 114218859369538770) (.w4 283240953627182379 70019033017683302 5427711550232254 283270309548065750)))))) (.seq (.seq (.seq (.seq (.w4 196689154793740637 304629671790710446 283244600060611774 5419447759995846) (.w4 211121265640410 30189121141276674 354450798432158550 88738523639255514)) (.seq (.w4 170084740352249542 204846246934022882 123789094570632650 197254342504940842) (.w4 100280834794825030 317857294918813818 111816349203369318 123789094570631026))) (.seq (.seq (.w4 133773974228370730 164033010969023622 115903341207037786 204853535515544026) (.w4 133640997653259722 184904121287904978 340518306841428813 172194591261529186)) (.seq (.w4 310828280058283554 94093780684180110 113648861376751398 163752953375560118) (.seq (.w4 349667197149057590 331651952283555302 133218785495946942 253121566824965446) (.w4 54678165729249666 55382407201359886 159812286521870434 340559925016990254))))) (.seq (.seq (.seq (.w4 220465281969364229 343896006630514702 340523671019916646 128144934176361746) (.w4 290278807285865606 113656291602007214 349672411033184090 166286413028857318)) (.seq (.w4 111826180266857082 60308919373702959 75507352789256198 253546425854266510) (.w4 349673106842784194 340379866994906598 335733339416241950 82124358559573202))) (.seq (.seq (.w4 19495107999636794 286893372280472746 56930154461207002 13159352555343206) (.w4 352903029756067946 88741006130351230 340379867221135046 352944682191628062)) (.seq (.w4 346008717957072965 133773948458575654 196406271293591138 133495149268641582) (.seq (.w4 88735289531377086 204848299975314654 331651952531023306 335733356726789842) (.w4 339995334440681755 0 0 0))))))))
def a8 : List (Nat × Nat) := [(2446,347128061451592653558233723438678692601885),(2090,6511057099889607386647242545266735),(2084,46953215656217968735718432641404500261615918506014),(1959,46954977415088652959170374990678996218453111996463),(2287,387660570804136982966695058398594522137604165577605167),(1936,113651498159732054532333658),(70,9298244470274840338479),(2415,61151668373355731940310383450764214319)]
noncomputable def s9 := ReplayFast.carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s8,ReplayFast.get4 s8 0) p8).1 a8 = true := by
  simp only [s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : ReplayFast.Good4 f s8) : ReplayFast.Good4 f s9 := ReplayFast.splice4 h ok8

def p9 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 71565073393085 30469681302405974 36391260158862783 132226781122857234) (.w4 194718486553103998 129553602102631738 286898500520452050 166284828074647614)) (.seq (.w4 339952436218368626 49752074407838950 19493200883155562 30469668376608782) (.w4 349665723673150298 9926062535022054 340379866995035214 255835690861006534))) (.seq (.seq (.w4 85643428359115493 72551843892365958 204848411644200982 170194847211398602) (.w4 94789312037329250 96056258578679298 159956193729778486 204848411644465590)) (.seq (.w4 116179099745199562 120688007754718527 92401726857615114 79173639877760886) (.w4 84936725709392694 96337733555127826 163893677919505066 204848420234793406)))) (.seq (.seq (.seq (.w4 133358891431044554 181907187389628698 113083471793295062 24280809503264402) (.w4 349668309545583438 123746377927953566 179798474415608938 152917730077514630)) (.seq (.w4 77338331563499526 72551835302954498 173042727037503510 117728599324166834) (.w4 113083287028174482 29769889476447338 255798122638803782 163893677936020710))) (.seq (.seq (.w4 164034432647238082 133636264915707738 204846126582271694 331658137077753290) (.w4 111824913310325863 294252923501225818 204846285588601733 293762361762981322)) (.seq (.w4 129552541239181682 185706893361743442 60032576974555730 88879106307329182) (.seq (.w4 331651952517912254 55382406149541038 129552450841151722 293795118328643822) (.w4 354452241507224734 88879106366842578 335733339680216766 94892508252284114)))))) (.seq (.seq (.seq (.seq (.w4 212730677406010150 110835679228528214 72314272211732958 159950605846255045) (.w4 55523139327988158 112102286559352262 493635655206443 340383736706180542)) (.seq (.w4 96337596334114819 72833864330446338 204848415939298858 152956586684523978) (.w4 204846199673527613 60596930222597578 123784232495679058 117731781894933074))) (.seq (.seq (.w4 72128862605476054 354451442618534990 79166827980199398 255794458968662186) (.w4 9932380498233822 331658137077753554 61300613467835550 183877306046547566)) (.seq (.w4 79170478725074278 133494380406179766 7533048641166438 114210672998548302) (.seq (.w4 133077682809145822 9926062513792210 113656339047714518 98134856581715430) (.w4 163894421052787930 173430104135242286 183877211790973270 88175049567440318))))) (.seq (.seq (.seq (.w4 54396716515265238 86204587186391690 89448069175773762 131243349381810370) (.w4 128147373716737662 7533048450978042 72128862605479054 112523107464454314)) (.seq (.w4 164034531435285662 197254260925998938 110831074999209686 133077682809145822) (.w4 335737084699026642 99010517541884155 133779841079512206 212870693472635938))) (.seq (.seq (.w4 78885984482300646 163752936152696854 133072202557101758 133212106629260498) (.w4 117728599137494799 290271969632649430 254247514823266010 63686855430968038)) (.seq (.w4 72974039178348930 159529411288565774 340379867221135918 353288224795725514) (.seq (.w4 129554392413316918 62989464284633762 54119175706578366 161499074722073958) (.w4 172056834619804414 159670148876276502 133350043757253062 69455941290230042))))))) (.seq (.seq (.seq (.seq (.seq (.w4 70580569938791566 109286742344665598 128142215549101782 351775020827215634) (.w4 340379867036194278 133640366522044114 152915346614724306 92679412603266374)) (.seq (.w4 114774207125855550 109286742245581378 23999334570469078 133633713438789178) (.w4 340379866995032346 133212106813673158 152922016419744390 335739949501586534))) (.seq (.seq (.w4 312515269132658522 206957811917982910 74451255362522 245235990705020990) (.w4 104360157080913682 166151340325145330 113648955815694026 204848420234138162)) (.seq (.w4 331651952531023306 133352848471828178 335737084699017498 40744849391653115) (.w4 286929484512034830 39618949711201493 263393347004040327 172200694443484910)))) (.seq (.seq (.seq (.w4 312509102619955990 114776182769394306 19493338614930858 159527272383840258) (.w4 133072202392867374 45109850508174546 40743518177133966 166144674639840418)) (.seq (.w4 98733675907747542 349805924589700634 312517980462189602 266874990381175222) (.w4 50036259523986038 159535428777087766 133072202392867374 86870892342748370))) (.seq (.seq (.w4 54679175203590678 170224610028357130 259168761414748706 43981781674824362) (.w4 129548868821647922 115624593423139938 493970679472050 111816164388701318)) (.seq (.w4 41737420615648078 112524692303842478 354452361765915806 133352848471828178) (.seq (.w4 340379866995032346 255794459171163846 115374222668670278 229472481524125357) (.w4 115759580027233802 120688450028904814 320394851610986122 75087403767497874)))))) (.seq (.seq (.seq (.seq (.w4 98730769074297214 54965692307802838 94929658630702602 79167712731400834) (.w4 114774207126112658 163753056458574974 294216386038534710 90005074933519074)) (.seq (.w4 29766878589816082 133070007619225602 9926062513792210 349668309545586390) (.w4 133499895274212510 123745853941947494 185706798873247982 252415625420933686))) (.seq (.seq (.w4 59745277951673874 308717075998771694 133217011515853002 255794459004701902) (.w4 159530815794383326 354457751992078902 349672411033178586 255835815111626446)) (.seq (.w4 91975631587316873 133077682809146562 71284788405458 344878484693652942) (.seq (.w4 204846925523390170 197254261106353610 255799703342223050 94515469084331726) (.w4 275784932203662394 49751619109201106 123753262475968518 265501368531486658))))) (.seq (.seq (.seq (.w4 196264167890820858 109285539542535442 112527883609509594 331651952324970958) (.w4 636731366119102 71332982489958 2040733609460566 220475538340905442)) (.seq (.w4 166708320444817506 270011629765461150 157701181267580306 36944937465352518) (.w4 1478802383504246 30469668376608782 111821928153154394 204846109499006270))) (.seq (.seq (.w4 197247668143859146 54679398626698962 115339377778297326 133213223483803138) (.w4 133356576604104378 160797453234929946 321982310388010694 71427649773049)) (.seq (.w4 30188197741003606 210649774146913594 130535766430652049 300829909787545186) (.seq (.w4 256077768037310826 170085333061276298 305340626187389390 133067598159354982) (.w4 5503 0 0 0))))))))
def a9 : List (Nat × Nat) := [(2415,794830045493320509186562719791),(2090,403617117421180560174882455599),(1871,745940824023478606393337020366289848500352),(2087,155655771642413269507757697606173302073663660751036432),(513,642489999286252579106473154037125288697998),(570,128155324402627433098059921),(394,15643883910785662214289),(512,3579596309999643355265048698397072039260577808),(289,10669141701429874048182004747124784),(355,2843688058815600453338629607259430711534493841),(1817,76168340927351200070205487),(1086,36723980269086174368324410580054442001),(819,1337051412982828401729563230255),(2287,623997043475617211678691131439),(1496,97025447185664031108931644),(1375,8044837971329745742015184270336643233715113380461640523431930725941335524858367574022)]
noncomputable def s10 := ReplayFast.carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s9,ReplayFast.get4 s9 0) p9).1 a9 = true := by
  simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : ReplayFast.Good4 f s9) : ReplayFast.Good4 f s10 := ReplayFast.splice4 h ok9

def p10 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 204853535704290685 31596500291757514 18226168342446082 493927709605894) (.w4 197254260959150946 62137951710062426 80019078365520470 110693627446888390)) (.seq (.w4 196688704022187646 293653522134142522 193589498471715514 34552490253950478) (.w4 39196341847261650 492600537318274 30611342167703558 196400082003493730))) (.seq (.seq (.w4 204846109542388158 197247668143859146 77196567834863314 54678633853160062) (.w4 133493027717450222 100843416490809206 133213223483803138 133356576604104378)) (.seq (.w4 160797453234929946 193629721007951558 344033707308032949 75648146097508014) (.w4 114636549162605186 13584043288890726 193587827905470858 115344196569207606)))) (.seq (.seq (.seq (.w4 90285982939679802 55663731853953134 113648955960788482 159812286521872826) (.w4 133210727978701274 133067598159357626 152921668667253970 197247668239671782)) (.seq (.w4 110173086197950162 267194770989195301 286648275823042722 8515135590957093) (.w4 155592051713189206 31173398916571090 642301649813510 156437889637483366))) (.seq (.seq (.w4 34701912082420874 344742471381221378 9926062694934202 349670096234548950) (.w4 110130587513984486 256079872510435503 267758159258920298 331651574416085342)) (.seq (.w4 71427560515018 110137605343347542 9926062694934202 349670096234548950) (.seq (.w4 321349392213546470 111543416791173058 348822531473221190 204846848365765094) (.w4 331651952531023306 133352848471828178 67315511295410458 69885966419166722)))))) (.seq (.seq (.seq (.seq (.w4 321278889112308278 3177208547583341 110840575457960330 9926062594271066) (.w4 57210594445954198 331651952226143842 133638051321810278 23302346437403974)) (.seq (.w4 337419023942225038 26814475219438750 26398116813802038 120692783833875202) (.w4 331651952325362438 81565326902470007 67907893324744194 337418530020992354))) (.seq (.seq (.w4 72130112718572990 88316856608563686 159670746025890530 204848304270545458) (.w4 197254261106353610 26392314197642958 129550603960258174 120692517479056130)) (.seq (.w4 335733356781306630 77623174021817291 80152071991528250 164031391985375570) (.w4 340379866997919358 170197419893001926 159528560921483618 67951410072719918)))) (.seq (.seq (.seq (.w4 60167065320758037 94929104541648438 311109703532488246 317158087063446198) (.w4 67907498199157226 88886343268640410 322362702768710118 130537974052619866)) (.seq (.w4 26811318425292462 255793844707328750 159670758619811534 204848420238070198) (.w4 335733339512972746 80965626733778 351070169593095802 224550070945910446))) (.seq (.seq (.w4 58625970769300554 94930393031839438 171917415681825462 113648955824345874) (.w4 349673106846585274 56931696430355942 67485900173676130 114210544172730778)) (.seq (.w4 133633047725148638 340379867221135046 289994874568811846 128145076104660522) (.seq (.w4 29769430103425238 340661818940523334 60027431511591586 132224538955032314) (.w4 114778583691757954 67490968200352486 114210544172730438 163752936152699514))))))) (.seq (.seq (.seq (.seq (.seq (.w4 91837230874175322 129550595410955362 340379866995041894 335739399686000342) (.w4 51304168456755895 276625458526980483 250025918383326346 18085808823935942)) (.seq (.w4 112520126678499330 349673107010954450 133775052201989606 55523251222455622) (.w4 62700460336416402 202313010878417410 90286021681156874 202452528481634414))) (.seq (.seq (.w4 225112127615207266 113648955973373614 197248497078702522 56931696430352946) (.w4 246225426667736674 70449234136205790 204853660169735882 203970675997353418)) (.seq (.w4 258469613653526966 91836118254297294 340379866977864158 234681413534913335) (.w4 322225349512857466 91836118300561850 345866331203636302 70441825423004386)))) (.seq (.seq (.seq (.w4 133213313707611838 335733339487673014 171494592259007698 75930630406345978) (.w4 202460298060302202 26533051798329870 173043611838644966 159530815797005438)) (.seq (.w4 111537262171460058 129550595410955342 340379866995041894 170091375891779286) (.w4 225155042864991946 351079498131512501 288444439687794350 54396690733671314))) (.seq (.seq (.w4 133214902616656510 56938869042518710 112523004309604306 164034544316255390) (.w4 133633047843252058 204853535704288966 335879234257659338 133636264686197266)) (.seq (.w4 305340626187395078 163891689310722742 331658137077748154 216668569720625683) (.seq (.w4 190213881830908318 133635152346025086 54397811731924862 94929113172347522) (.w4 54122366894151218 133072168032995966 133218420297508050 240600054399182522)))))) (.seq (.seq (.seq (.seq (.w4 346713529774613830 187815086596104042 18085684247597378 110690037015453938) (.w4 41593981847406978 113648955797869506 349667197149057582 54961002246772198)) (.seq (.w4 288444302137166474 159671682116552194 340379867221135046 305334050793262794) (.w4 296931161822790102 109007487657118653 132193989984455542 177971614540829910))) (.seq (.seq (.w4 234823873168348910 348821930343860802 163893677934972622 204846216917094958) (.w4 345869720164181450 54398284181737174 94929113172347522 133070179360904754)) (.seq (.w4 220437258672088390 340806181074052602 228916712552992430 288444473935862018) (.seq (.w4 354452366061014190 106331126254210286 115900673975980942 94929113151511222) (.w4 112523090448291302 234823456486788166 340379867036715570 133070179360904754))))) (.seq (.seq (.seq (.w4 54397700290454854 65520491891624578 13725356306402578 29485412431634826) (.w4 69737377827064990 157704628943950610 65514218071588866 194996985034113118)) (.seq (.w4 110556282991482770 109850984893844698 112526788200958658 163752936195558558) (.w4 91837230874175322 240600054591985342 84939152616001122 94647621005019798))) (.seq (.seq (.w4 100278086896780930 54119665362077210 331658137077746302 176143148141676943) (.w4 348821934460439602 132229809098133194 100278086931251942 81138406955748086)) (.seq (.w4 94506883486647810 113648955761429130 160234516170478010 204846216875808230) (.seq (.w4 129556200562042314 331651952325371494 206962505065276742 109848618501081714) (.w4 245074626 0 0 0))))))))
def a10 : List (Nat × Nat) := [(482,164422028971843985576583328),(949,1134996721127399471),(608,5731637264177385891802261466166594274427527213),(1229,1188498911164318690560210870417),(1709,6014345712890236379183),(1467,5665034498168734776926425132332576854666092685),(542,1190961187949515015456230481967),(1869,1846953819953028783903928698106750468171571023957152405592049489543216)]
noncomputable def s11 := ReplayFast.carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s10,ReplayFast.get4 s10 0) p10).1 a10 = true := by
  simp only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : ReplayFast.Good4 f s10) : ReplayFast.Good4 f s11 := ReplayFast.splice4 h ok10

def p11 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 85924306173369653 163892870534866618 228637367917285814 204853535515544114) (.w4 54679242684081610 171350711933805102 204848420187873486 40892032756721098)) (.seq (.w4 182185187953288154 220466175610520386 30048400844851346 72020406635590) (.w4 308715692971854246 123787840237282734 54961500497709634 159674568334185466))) (.seq (.seq (.w4 349667197149057462 91838188446884326 340379867221135046 197247668081462446) (.w4 133350039484304542 336121524188810970 182191407065932822 31033950017234050)) (.seq (.w4 78381008618326 92967468487614858 340379867221134534 133636264915707738) (.w4 133350039485882854 123753473213927130 200762927212730702 110549423806683274)))) (.seq (.seq (.seq (.w4 43281530288410962 40894601991493022 305333385078575494 170929027658878562) (.w4 43704549998395478 133775052201993938 228630672155810646 76360475001948722)) (.seq (.w4 197247668225517158 331658137077748186 277855804369865886 262554729034752002) (.w4 340383736793080202 305336000709207366 29766788688158723 23434847024911794))) (.seq (.seq (.w4 54399044356737546 317440575530672710 337560822492502334 160234516166414778) (.w4 114219142976705078 170929027658878670 91838188571272322 340379867141575130)) (.seq (.w4 113651541314701706 133077850242747518 132225385237259474 288268076425356614) (.seq (.w4 46377819388585622 337136655531574490 114217790057555802 133493590195635358) (.w4 228636079433780270 85927750835964466 76353521364964838 133640366407755366)))))) (.seq (.seq (.seq (.seq (.w4 123782656447289022 240600982064669066 335731793290264666 267298190760026598) (.w4 175432829171864802 48485630553040302 30047455929500546 116470942790388006)) (.seq (.w4 263112804000533678 133775889767405922 133077850202118998 113651541467669714) (.w4 340379866983369854 17911361482985174 346151908070850678 290841104441090186))) (.seq (.seq (.w4 31034031606928638 70808995169110 82402596163881346 41593144148954834) (.w4 160803397566140110 228632003634996946 246224318350428722 331651952523020682)) (.seq (.w4 112523090309880502 133640632762566778 263962034131674438 18085684405273082) (.w4 16539268369416602 210443500864340710 87893566010758082 337849873527539322)))) (.seq (.seq (.seq (.w4 133495278116742634 94085761989544882 161781812652217974 263112262886167014) (.w4 85923722236202714 345866331221727586 163893677936020606 354452370359783862)) (.seq (.w4 133633047843251922 204853535704288966 76392614155331018 88739051919445709) (.w4 133077682809145806 227370832455115986 77196181008091398 130538094466238618))) (.seq (.seq (.w4 113364856494165650 252976530997448366 170081256852888006 159670148849280366) (.w4 160234516166676918 197254260925998938 133071373633523298 70301968277775570)) (.seq (.w4 76352219999305818 335739666040818058 349492203969257958 354448651037902262) (.seq (.w4 345866331334321874 111826055712673494 240600054355003514 262943480422933830) (.w4 39200465263333762 262695543848344883 12181818045957290 113374227256672346))))))) (.seq (.seq (.seq (.seq (.seq (.w4 30054538548022958 349525634937061378 109856168889093070 114219117000985282) (.w4 111818067064853818 85930791594167906 349673106918023654 133633047768012262)) (.seq (.w4 204853535704288966 75229643432240586 176705771538157114 133072180914101514) (.w4 132197541934605522 349250640950401234 220465337789911718 493176067266010))) (.seq (.seq (.w4 322923084035194882 54397313506544590 129551815218374250 348817966132432590) (.w4 354450746789659010 133633047843251922 340379867221135046 166432325848730982)) (.seq (.w4 328555735053339822 57079219970966690 204846126663666226 333241309267699146) (.w4 267754546925470397 334330285455249730 333481561125889278 25122700417375730)))) (.seq (.seq (.seq (.w4 354457751992074794 166427150372775634 133640353522057962 331651952280936934) (.w4 269768826673630566 128144831367027593 111819712031690450 243124240936796830)) (.seq (.w4 71285963298254 26250064993132018 331227420576650842 354452370327931598) (.w4 133633047843251922 305332693482802534 133077682809145738 256044908377875782))) (.seq (.seq (.w4 219797324651501670 340656565893530301 113228388419182206 152348440930197119) (.w4 71135432351358 166432201086015590 103523102447796695 109846526957001994)) (.seq (.w4 292386201539775170 133772269335286818 100982392918968650 70159710317512962) (.seq (.w4 332496093766942966 112519731477292270 91841882147328454 305332693365100246) (.w4 133077682809145738 26951733801854162 197250932288986610 128106409683527514)))))) (.seq (.seq (.seq (.seq (.w4 63968210025645606 95351334214502598 113089145450597006 199644109532889470) (.w4 340379866922419030 172197559319203526 271134149470623275 42013466804160458)) (.seq (.w4 240739627951787454 70740295360138 312512839355930154 155595689452053058) (.w4 16540690006875246 305332693509931774 166286421397014922 354452370355851890))) (.seq (.seq (.w4 133633047843251922 340379867221135046 114253902040993126 3870678483272517) (.w4 152212342002486346 26954658657275006 13026795800068210 161364336417934462)) (.seq (.w4 92958878665086814 255090230516452798 294211842018710102 116470942566124622) (.seq (.w4 204846109517613618 120683218855601610 189652761384000182 197244184928392418) (.w4 94508657286391642 159671682297169410 54679200811517466 160796083278514670))))) (.seq (.seq (.seq (.w4 133213223505170118 189683956027952302 195563066127228013 188101440939688322) (.w4 354450798394675538 26954714569713362 19502388005768550 54397926716310402)) (.seq (.w4 111397134568983154 109002114817791438 18511062085601870 268598010044685842) (.w4 197254261106348358 88316852099943662 331651952307277514 120683219067934398))) (.seq (.seq (.w4 267726085555428022 220470363149504830 354448423307517394 109852796390577638) (.w4 283806532043744886 112524434595584770 133633799428575798 33855348186878690)) (.seq (.w4 133210727852086174 204853535515544750 13021995200751050 197254260804228558) (.seq (.w4 240594419302999898 244082187354318150 259172154395661830 355926105727286) (.w4 160801241507112566 133069990456396338 264348882 0))))))))
def a11 : List (Nat × Nat) := [(1343,1557144186893362349409442434952844493695169685797869051949),(1868,10425430906964173931422054810263566),(1832,85406103545511488126389822474747633681),(1709,734173055756541999),(1561,10465911544133075001621212859441158),(811,734130174803058735),(1997,85404480935412942653638632580877361166),(1336,155352981783342788716634122),(1908,10466126954465766656223963611766791),(2016,27977801747959087959425075738435947208184353995436173939960901855853508758022842778501127)]
noncomputable def s12 := ReplayFast.carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s11,ReplayFast.get4 s11 0) p11).1 a11 = true := by
  simp only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : ReplayFast.Good4 f s11) : ReplayFast.Good4 f s12 := ReplayFast.splice4 h ok11

def p12 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 92960523674524937 123780388704556734 176705234744574322 26961900049999706) (.w4 114212537210965350 166708603844764998 108165561416651398 109853059501460094)) (.seq (.w4 133779197056454350 116465273252154494 176696949694204466 331651952283157450) (.w4 13021995183180906 197254260804228558 240594419302999898 204853660052033226))) (.seq (.seq (.w4 19632886104663498 133350018150079943 212306925659706 268602536833385006) (.w4 305335974654446718 354448281562973122 120683219076584934 133210727852087990)) (.seq (.w4 331658137077746862 268637772898965182 243267632920071885 156016308522386946) (.w4 159671325796404414 31036694339326514 34134233289131226 111826055712672206)))) (.seq (.seq (.seq (.w4 196399562399615570 354453384145208150 133215375087305470 340379867224935598) (.w4 133772252094435559 258051030707279246 152215408553958542 196400197951622590)) (.seq (.w4 34130174757114782 188095655351223126 116466291336357722 114212537069145814) (.w4 340379867221135046 240594419302993018 171072199370843462 109707619004388802))) (.seq (.seq (.w4 123782694871565934 13026273168395538 176699951856025982 188807189698125066) (.w4 14426144487711966 331651952283159090 26954658868434622 332105363450433770)) (.seq (.w4 346425888093447589 31458911014158354 155734137868190586 155867535024652358) (.seq (.w4 168821929579319638 493511313260890 332070106102046970 114208980878429898) (.w4 331653631675007742 120693067441051110 339353907985849014 344320813063539930)))))) (.seq (.seq (.seq (.seq (.w4 33854789924621362 275915852394988766 111817701896819074 92962503573053926) (.w4 239605589072610146 193449087412936954 332070105933218346 26956969385722330)) (.seq (.w4 197254261106347134 88320116301958870 335733339469582026 188141225128174802) (.w4 305330395453138517 294072251205494198 349673106818540974 133633047768012262))) (.seq (.seq (.w4 340379867221135046 114212537210965350 157706601521811042 339428385865798014) (.w4 230743147594720293 256082217484754542 193449173312278870 164030137554503010)) (.seq (.w4 91834765420996442 204853535515545302 133215375087314378 335735018816081070) (.w4 48522657313919302 33857873813507789 26252934092628454 133210727944758902)))) (.seq (.seq (.seq (.w4 204853535515544750 261561955727517130 349673106877645654 346470757827284326) (.w4 33857732079587021 133071360508764646 34139228495357138 41598503318815962)) (.seq (.w4 110831186750414174 80940930767618 349673106798740834 240594419402348006) (.w4 133070780729985486 129559245600269522 48523997509522658 264519646308144185))) (.seq (.seq (.w4 243268831091818882 197254260816946806 88320116301958870 331651952307277514) (.w4 188099607021295294 294637914702980422 106190027898428062 54115701039106418)) (.seq (.w4 30196993973747718 133776375120071706 166712683934326202 159677274281286734) (.seq (.w4 160803397473342002 120685198914561746 129551828083219126 133640366407750882) (.w4 92961850701975878 204853660052033226 19492672610837962 166749311391040474))))))) (.seq (.seq (.seq (.seq (.seq (.w4 346993794747928237 133210727932693746 340379867221135046 226381641445642566) (.w4 116466291336357722 133210727944751666 204853535515544750 120682810832266698)) (.seq (.w4 254917685624904374 226377051304825070 221455525484236506 354450832712204674) (.w4 133633799462528722 129552343621111142 157701104101168354 19492672610832766))) (.seq (.seq (.w4 17426836246037378 299140402786406105 16960527557003906 57073086774059922) (.w4 305332122336568758 346425329752277486 354452370293851490 114212537069144626)) (.seq (.w4 129551828317968062 331658137077748962 220431571971411670 110838844794151214) (.w4 71285946260222 48487842174281094 349673106838851970 240594419402348006)))) (.seq (.seq (.seq (.w4 133070780729985486 129559245600269522 190595224607855842 179370077107847854) (.w4 201335519192485586 30055436125146262 337981080433787022 349673106938462298)) (.seq (.w4 133210727905826278 97330360766893230 331651952376090210 120682810832260822) (.w4 69708254755887798 89864264370555246 222437737148909890 256075452924895790))) (.seq (.seq (.w4 179370669812550526 132226244130973058 113364848069125722 30055436125152894) (.w4 91836118304751758 129551828083217122 13584550221909702 204847479603006034)) (.seq (.w4 337709912626800074 133070754860568238 120686474661799122 335732763961662134) (.seq (.w4 197254406850289166 30189714091843087 354455625957055554 91834765420996306) (.w4 204853535515545302 120682810774201802 335737290848410294 80949642431935)))))) (.seq (.seq (.seq (.seq (.w4 110831186788683198 133636264915707738 133210728044367206 331658137077746862) (.w4 262586709439747774 33853123533939889 34552399907327050 775020729532882)) (.seq (.w4 30470604679348238 130534739884311382 82684934532964522 73826590205346538) (.w4 336860807056264910 305340089508759126 129551828046126374 114212537069147362))) (.seq (.seq (.w4 133633047883615590 335733339688867302 159529411341657946 331652897242812862) (.w4 185397274801936062 117595644124400210 204848287062101434 89299596650685898)) (.seq (.w4 307865985279919934 117626361827103458 310435758959955561 98589937210824541) (.seq (.w4 92962602324658630 94508983850436114 331228408351623278 288445071116142082) (.w4 159671587828339426 204848420238070322 80962829979690442 329823928523621890))))) (.seq (.seq (.seq (.w4 301534108338818498 340379867221135910 301532871376937339 204846882591408510) (.w4 301568657219331530 94511187096309005 54116401163864582 310403735643950510)) (.seq (.w4 204848415939301850 305333453622158794 200904424720207119 170091320241496698) (.w4 163473986626326146 340379867221135926 325598981885699111 301536062533731062))) (.seq (.seq (.w4 295759846914196322 112523159108001610 113796646904466590 19501460217338974) (.w4 165582712528642538 34700000816468586 301576070311251042 325635411997298285)) (.seq (.w4 80856567066073905 189225064337313402 3455380811750958 187395726277804402) (.seq (.w4 309977275289898590 81277890343543846 89441558019245586 170090057499608578) (.w4 163893677979935350 117626245862330814 0 0))))))))
def a12 : List (Nat × Nat) := [(2518,89615030034479),(2205,626459927122011809181459759148),(2142,46953561426664885266183922145434661885124733542416),(2313,626470202991478533531726463020),(835,158235030602179432493231719348106490944361643446156143929612134776529272502397069205613340399338322079494453021851659)]
noncomputable def s13 := ReplayFast.carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s12,ReplayFast.get4 s12 0) p12).1 a12 = true := by
  simp only [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : ReplayFast.Good4 f s12) : ReplayFast.Good4 f s13 := ReplayFast.splice4 h ok12

def p13 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 331652897246219533 12178506786346686 166009189757682218 114776483526939238) (.w4 269019973394435170 159536760163861466 54961247138385167 97047975367217678)) (.seq (.w4 134057648203041842 117593565430353510 204853535544381990 114774894389044682) (.w4 282111699202153950 170088647499425626 82301204941054586 82270380156062989))) (.seq (.seq (.w4 113787318295268542 340379867242369634 301570241930667218 134484714012220821) (.w4 242283677275464814 114781809322960082 94086423496664203 340379867019415914)) (.seq (.w4 269169450105670754 101829071769669074 103379319589247794 335732836938484450) (.w4 109851328525444062 39200108681038530 255509174512321970 165581127607718326)))) (.seq (.seq (.seq (.w4 163476714132149950 288443133898066558 54679823647052338 160797771200661998) (.w4 354448423382879422 177968976376074806 179938644957401578 323066690619901898)) (.seq (.w4 94506892107385586 54116293779982446 112524812676702766 163753069339544734) (.w4 340379867019151650 112383873209017554 160795958440035070 301538476405761162))) (.seq (.seq (.w4 255509436272808238 305471777435226550 305335042760184430 323108905921088674) (.w4 64812205465343517 70160990329440918 134620654074797082 323072321358865918)) (.seq (.w4 32440517483766922 165864187505353194 269023211613658962 204848467436176346) (.seq (.w4 163471598817977802 301538476405754954 354452086888012894 286191205177271263) (.w4 17249544591840214 165582712528642538 159536760163865194 88878427803918715)))))) (.seq (.seq (.seq (.seq (.w4 275500383228824031 38214950722017746 36388897844692090 166009189785993462) (.w4 255513971882267238 34700000816468406 109426430768943402 177407899909038686)) (.seq (.w4 163892213258453090 19496856180823742 165723458736816618 269019973238592106) (.w4 133916588753486810 354452417577297106 268741612322982359 88604692418463690))) (.seq (.seq (.w4 75367199250123546 270571783560959074 133915837161475826 17245060494201278) (.w4 165864187505353194 88884926012398686 354452417557897702 88639554699204286)) (.seq (.w4 61295146918153817 159816877802329530 165581127613878726 323108210299180734) (.w4 163894236360547205 98596998162092590 123225530440522631 65233945649947242)))) (.seq (.seq (.seq (.w4 54116293812356626 159671587807896110 164034428352270898 204848467436177886) (.w4 116606199879247306 233274257529545695 64952461971890774 117877694623978690)) (.seq (.w4 323066995591418970 270573707719934334 113648955938505478 111537962219671994) (.w4 305332693539553526 331658278878514338 110691501370444246 305471244859019522))) (.seq (.seq (.w4 165864183210119790 156855442056354910 39203604740513986 34700000853558706) (.w4 45251128265254746 118295831171763982 310259252855112062 104364413488404414)) (.seq (.w4 54678994630412214 307864907275504254 124346478230702026 156861789994553022) (.seq (.w4 295059522471398598 268746448184214958 159670148830006514 164034432647500338) (.w4 17241907875615018 165864187505353194 8663964899675326 159533740596207070))))))) (.seq (.seq (.seq (.seq (.seq (.w4 113795577349611898 340379867242369634 51195965229573330 128851808483741453) (.w4 130254287255053726 30469672914984902 281691535404631262 340938388842417926)) (.seq (.w4 288443623479379458 306882193020882710 17245343961646510 165864187505353194) (.w4 269023211685616734 305332693539554266 204854231330524322 51195965380044234))) (.seq (.seq (.w4 134305387234133369 217513917985530474 261561543379060102 247069447787975066) (.w4 269306598027362850 295759937228577002 88595810244297074 159812290772672890)) (.seq (.w4 305332693402587590 331658278878514338 14847850124607834 305471708481258026) (.w4 165864183210119790 255509969069080822 124315589779597146 130254686770632846)))) (.seq (.seq (.seq (.w4 134901029668201946 331652776983465706 165582377683588798 269023211685616734) (.w4 210195335550305242 210195352695311986 320249716261850854 164034428352271074)) (.seq (.w4 204848467436177886 349769405538313674 309556218178643710 237496072944951986) (.w4 10352582733273206 49751039330420086 158541693340942342 115053483232660698))) (.seq (.seq (.w4 13018323150377906 36388898100286834 88595088634873162 164034544273394814) (.w4 6408273885603026 17241431115891110 165723458736817050 111537962221900386)) (.seq (.w4 255509969069080822 88632996115720026 172194458121868121 132513792385815318) (.seq (.w4 204846126725669442 350331633937229258 103374676729600886 108442008022485582) (.w4 100841651010344142 307864907275504254 96898600557158406 110696784439087578)))))) (.seq (.seq (.seq (.seq (.w4 88596759437581974 163471594362834142 113788971751248438 17250463730964158) (.w4 165723458736817050 159533740718363234 282109354368240830 43807248114984794)) (.seq (.w4 123224405060550662 187395738989438150 167130773358577954 204846886865015446) (.w4 305471244917614026 165864183210119790 54116448491740254 34700000816472070))) (.seq (.seq (.w4 286229739735689050 161641143660914077 70163618861614566 306886827290595078) (.w4 255513632528734350 113795577349607862 331658278878515810 288443133887188214)) (.seq (.w4 354448423382879422 118115276206969394 237501746591767434 306882218769190558) (.seq (.w4 92820503415686618 129975204705406022 205696440161340634 104360156928614638) (.w4 54116293779981842 112524529208861230 154745874383704506 204846886865015082))))) (.seq (.seq (.seq (.w4 1478115451282890 166009189771837930 114776483526939238 34700000717643602) (.w4 116746615266286686 170090572889786838 97604693328037087 94647612384545022)) (.seq (.w4 176981491268527082 310538881091701326 43843767164276462 255513916045726434) (.w4 204846886865015222 305471313637090762 165864183210119790 282109354368240830))) (.seq (.seq (.w4 301532772591937370 82261900576924134 281835846430952522 43843814409438686) (.w4 331652897245956566 255512382907160254 305471313612575158 165864183210119790)) (.seq (.w4 282109354368240830 88638635367933786 64812205465343517 314480058933512854) (.seq (.w4 342208449398901026 308570987056140026 164034531431223006 331658278878513630) (.w4 18227027322905323 16153382904469974 0 0))))))))
def a13 : List (Nat × Nat) := [(835,46953561443005916495828837038773580119590824149021),(584,5132048861619960489594115846684748),(2338,384643575162687617309843377871211385323296036716101662),(631,8301976195452312862796),(1922,155352982022037967013781533),(1761,410085487544468648239142312677464354757698779398389888),(1545,7707939609857673055943599967445021),(2142,10425562143417790215525788438208528),(363,2854823457162667656133033575625443697135812648),(2033,384643849740667326708819205858521001514160726407888925),(629,10425562142813327305718473850855440),(2234,2854792145867552597451307670343316817012277278),(114,128721027774826413335994225673559612066872592288694284)]
noncomputable def s14 := ReplayFast.carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s13,ReplayFast.get4 s13 0) p13).1 a13 = true := by
  simp only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : ReplayFast.Good4 f s13) : ReplayFast.Good4 f s14 := ReplayFast.splice4 h ok13

def p14 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 292530095844036017 309978091347051262 82269795934211342 164034531431748030) (.w4 340379867018234334 166009189757691090 255513971882267238 99856132321382838)) (.seq (.w4 114780224339643338 163899622097231326 161647344702689722 92959252274419130) (.w4 286193812307905998 159675483124992638 340379866995036722 115620521804506322))) (.seq (.seq (.w4 221178560085040534 17248543666671918 165864187505353194 52429432582511710) (.w4 301533631559173578 34700000816471890 354452417557897702 314487961636086507)) (.seq (.w4 52144839561255054 154750989817940438 17249660399062178 165723458736817050) (.w4 159533740718363234 301576070080830942 129693635044514629 326165711521912742)))) (.seq (.seq (.seq (.w4 54397150316661710 153758594444102682 241155453847544990 123922895664908882) (.w4 88880725490607242 305471708481258186 255513971882398318 340379866977866166)) (.seq (.w4 242284776960889350 164033015468069474 354448423382879422 309383544385770022) (.w4 94647620986668858 1340358464313262 295759937013878498 1482616492723302))) (.seq (.seq (.w4 305471708481258026 255513971882398318 201471854302007734 162345660264552126) (.w4 165585048994652794 114776427644134610 163477409632165342 64952410600938183)) (.seq (.w4 323488005400626698 110552129878297638 134060663194717934 111684222886936834) (.seq (.w4 1482461798009982 305471708481258026 255513971882398318 204849562734236086) (.w4 170090731674346954 113796380579928806 34700000816468534 129660921396275034)))))) (.seq (.seq (.seq (.seq (.w4 104080971315480862 64107577468586238 123921126047556770 134343220625217454) (.w4 201473108432460486 159533740716134962 340379867018234334 305471949006775506)) (.seq (.w4 165864183210119790 354448423382879422 77900757634685639 270290252876418702) (.w4 230037381138287766 220187363291236074 69457053690827926 204423020918934134))) (.seq (.seq (.w4 54678191462221322 59745119032773246 89441407680055786 338686533392860674) (.w4 159671871275731538 163752957670658610 331651363873165878 165723458736816618)) (.seq (.w4 159533740718363234 354448423382879422 204846221127651802 301537428280780234) (.w4 178388727714390502 9360518525685498 309559280503824842 69741384854871446)))) (.seq (.seq (.seq (.w4 86485847405697238 253118032900720710 91978187367581578 160093770092188090) (.w4 25131762867833310 166009189771837930 255513971882267238 34700000816468406)) (.seq (.w4 70166840137164634 204466773777392102 113367751499386197 304345104228752198) (.w4 269020475748326914 166009189757682650 159533740718363238 48389328651488622))) (.seq (.seq (.w4 116745073325968765 331231397706009942 164034531359267610 92959252408764894) (.w4 54116448660166334 163892307848273926 340940273454387642 40329912777248114)) (.seq (.w4 165723458736817050 114776290337165930 165581346606751198 284504527704139610) (.seq (.w4 121394216338924138 120965346674942398 160093770004895410 113796646904472786) (.w4 305475587058635406 165864183210119790 241164503204306398 124031151411241338))))))) (.seq (.seq (.seq (.seq (.seq (.w4 303962659058818966 340940326001249745 160093770222609002 40331677982991570) (.w4 165723458736817050 159533740718363234 342204261895965886 110698634227322018)) (.seq (.w4 173043757877501962 94506900652887502 56937709331089906 119420949606107090) (.w4 113648955863672318 255513916046119354 165581127613878710 114781543161206462))) (.seq (.seq (.w4 160803397353414110 204465704420580038 121108742701390677 180186684902938302) (.w4 190210394247992610 96908470278622590 82268576091280182 113788971759899174)) (.seq (.w4 331658278878515810 99856170801367466 114780224339643338 163899622097231326) (.w4 161503742249636282 247490547711678246 111818088658701562 92826778230522626)))) (.seq (.seq (.seq (.w4 163751776518737238 54118617407621598 104361720408514566 307865985279921162) (.w4 309979324036748002 204848291385648338 13165678089315786 165723115130262502)) (.seq (.w4 269019904423563886 77868821258634202 195697391023887642 190210226829986422) (.w4 132932882169138314 340940712530878922 247489680099582554 163752957670657182))) (.seq (.seq (.w4 340379867018234334 67346296257979602 288443133887187462 65234409351221810) (.w4 101685564839365526 307865993870379206 164033045373719266 32440031971050846)) (.seq (.w4 34700000718033338 268884385416937514 17245060449894498 159533740582052054) (.seq (.w4 165582712528642538 101725379465384554 60591614255500937 199782828391205922) (.w4 91974098357789274 101686965060570890 94506892086150494 54116293787060742)))))) (.seq (.seq (.seq (.seq (.w4 163893995926397486 204846886865015350 160796083300672970 268887997480639174) (.w4 177403136826477694 3448109369852458 166009189757682586 159671742312288870)) (.seq (.w4 269024577574600962 48378557049406426 96900421651076525 94515941572150786) (.w4 70442452346668938 309557347805235766 308576480306597618 177407809714718046))) (.seq (.seq (.w4 241159925012299874 164034544272351610 113795577349607722 19502263544649406) (.w4 165723458736816618 159533740718363234 354448423382879422 131521371226415483)) (.seq (.w4 118011242507471618 248052475541523822 87615939293025710 78607988303268634) (.w4 54115224328930934 183594323519146066 129834252325817034 133921137176940274)))) (.seq (.seq (.seq (.w4 159812299406511230 88880729830003142 204848467436184038 3451476830135754) (.w4 208469692918733918 245382225573777902 59746111188044514 309975969638977070)) (.seq (.w4 163893677979934726 113788971756229054 331658278878515810 304910261872003515) (.w4 134336206869432382 51168103814071818 109426388729144206 310541307598019870))) (.seq (.seq (.w4 156854604509941310 13025530107861870 163471478398852946 113788971750986294) (.w4 12183914150172350 1340379940195518 305471244638945378 165864183210119790)) (.seq (.w4 159533740572348858 1488560535182814 309977983036658402 331652776983465322) (.seq (.w4 285593110856406718 269161913517278014 12178510908166446 165723458736817242) (.w4 34700000864047714 51160226955297599 266045882 0))))))))
def a14 : List (Nat × Nat) := [(1515,699655110455355064650572632882456668921884),(1749,79758811790998766884134387918125793308),(1758,1544935864545117422309782122996712197235001102762349158428),(2142,155352981751815942124724240),(532,214030523014663750991489255669419286896506859000381456),(622,180357890799815753665665114171715969487433792519241768),(1931,3150991189910944612237842660452696894644587074165135368221),(363,596749666861059558851844866076),(207,10425472995112231648445394304884750),(2029,6654041818142568568640761054841689847661325430574895627160790889952149520)]
noncomputable def s15 := ReplayFast.carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s14,ReplayFast.get4 s14 0) p14).1 a14 = true := by
  simp only [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : ReplayFast.Good4 f s14) : ReplayFast.Good4 f s15 := ReplayFast.splice4 h ok14

def p15 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 340379867165433781 74946120890125474 17241332314737734 165582712528642538) (.w4 9077613244781162 112660992955056710 12174851702721726 159533740567102270)) (.seq (.w4 305021618771272058 111819630439629834 118153251161835794 248059759756646630) (.w4 59751312342193118 54117023951947842 160801383269868078 271838549835714118))) (.seq (.seq (.w4 164034428352270898 204846887066601950 74947903326070218 32440096293850182) (.w4 165723458736816618 1482616422601314 20482173139091714 301533506941944386)) (.seq (.w4 12174851702721726 309978451188098906 271837291414490746 1340379905983294) (.w4 159812290671083778 340379867221135814 17240387432030694 165723458736817050)))) (.seq (.seq (.seq (.w4 159533740718363234 354448423382879422 20477925197810818 54400701159809402) (.w4 89300077489227374 309983713458327086 164034428352270810 165581127815465438)) (.seq (.w4 170091376084850366 252562732316925487 157419667753468678 51158487493970826) (.w4 115758175704392278 64952461927844750 132365340927264470 295198533547527918))) (.seq (.seq (.w4 328138742011597982 329260978353538670 128286002479695818 159674976574967398) (.w4 164034531431748146 305332693402718502 331658278878514338 32440517247173322)) (.seq (.w4 165582712528642538 114776290337165930 112671176335891934 301530693737972302) (.seq (.w4 338800363856529490 57915218117859230 129974994217404362 159676724444990918) (.w4 305332693407306290 340379867066469538 34700000816473298 20477925197817690)))))) (.seq (.seq (.seq (.seq (.w4 256609670568419706 134764359269948130 100000529090290270 74523878126586498) (.w4 70160603791041986 134619369838809878 329118703467701758 20759400174258258)) (.seq (.w4 269020235231601018 34692987075764714 163892239029961258 165723110709072318) (.w4 159533740718494314 165581127815465438 331658278878521178 71708127703893427))) (.seq (.seq (.w4 134759184068975326 214416920314582202 95915650063996018 78604887336880770) (.w4 74522151549732470 97181535835326530 159812299410441814 255513907452776902)) (.seq (.w4 340379867018234334 164034411314613470 133921137046262550 117974976965448290) (.w4 120971853675036886 91975511441218366 67912312983065074 159529411292629634)))) (.seq (.seq (.seq (.w4 340379867018234334 331658708338675422 221562466850636354 271701875267666166) (.w4 120964698260971994 91976065491867070 202313702288592066 154745874528541722)) (.seq (.w4 165864187494732070 113788971755707486 70167759189774046 171916084350621374) (.w4 118010074114204535 182607799539141774 134897709606700490 100277412689681754))) (.seq (.seq (.w4 95351325624568566 54397764703554186 163892273484470158 30047881195885102) (.w4 171916084141557122 331651978258092830 70159414035022402 340379867018241534)) (.seq (.w4 112521187455730982 305332285566947938 208645862867900303 181909515279337762) (.seq (.w4 231732063625743494 26951304289649150 163470061014686114 160796053009797418) (.w4 16678013145653938 83249563803651690 94647621022845750 108722606761118498))))))) (.seq (.seq (.seq (.seq (.seq (.w4 309558816612484642 171915843664026718 171780492106860490 354452417576641090) (.w4 213716431355487442 235103788984765122 91979059253941678 199920683960436306)) (.seq (.w4 54116225106118590 94506883486910830 312229006370343574 309555445179425502) (.w4 255513911668840334 30048005680597470 164034411314614746 133921137046000402))) (.seq (.seq (.w4 70159414222983778 340379867018241534 305331546502530342 200311106143463258) (.w4 219904883296504682 219947897496471498 134756941865360421 77900744646921910)) (.seq (.w4 55241132847863358 160234511811414662 164034411314614746 331651978258092830) (.w4 83432963251965594 134900995045006373 93948447601396790 131525894042749250)))) (.seq (.seq (.seq (.w4 128430060068081286 58198913561204622 112529038815859478 88880592479785522) (.w4 71783963886022 165581741861176754 113796702613611730 340379867196630874)) (.seq (.w4 134898160625162127 116745086030122750 186550369303988850 163473067494804002) (.w4 165581741794201898 113796702613611730 340379867196630874 94086573807277967))) (.seq (.seq (.w4 114774207213805098 217094272802196642 45528841872152730 267199405236225026) (.w4 261561453185015338 281691535529681410 116745081758485870 93948447599692342)) (.seq (.w4 154604844829056026 167271605338444390 159535480263611030 92685052957758006) (.seq (.w4 20764601486350074 113788971925833674 133916709091612350 253161678599688802) (.w4 160234511795424921 50035250254750151 130819607967370274 304204783329018518)))))) (.seq (.seq (.seq (.seq (.w4 340379867105004686 171775110470640306 331651978258092830 25545204940572047) (.w4 203436325261745578 116323496356421262 108018532885404614 154605119715482606)) (.seq (.w4 255514019128349290 135043935932320222 312517980462191918 354452417576636854) (.w4 120936322400199890 261561530619601402 50039811523415066 79027417759946502))) (.seq (.seq (.w4 87190054551358322 54396716485510658 94648857962941054 135043935912664090) (.w4 212165871851214126 112523708920170442 305332693410974878 204854231330524322)) (.seq (.w4 43699907418727882 212198513583392038 123639625205483569 306324431386906034) (.w4 159811208451921562 255514019128480198 46374336149006170 309274034592454395)))) (.seq (.seq (.seq (.w4 112381137220078742 94229712284747422 57920612730999274 115760112511686394) (.w4 281687399390707726 160093770045394046 305332693414646414 14013501335997602)) (.seq (.w4 51298816693699414 354452421890744870 94507978707765314 159671682297169410) (.w4 88033289767028250 307865985279920054 92821379513127386 109004519882037134))) (.seq (.seq (.w4 15664183058437822 128567125166464098 305333449345933322 255199976347599258) (.w4 16678219364375590 253119746557021806 135182487230292482 154744302490815942)) (.seq (.w4 167412347111281306 305332693407308894 331658708338674850 46373919405441434) (.seq (.w4 54115387534016514 54962861995794438 170086161964272114 109286222536054670) (.w4 233880908843650074 216423039173859333 0 0))))))))
def a15 : List (Nat × Nat) := [(1931,328068427373636214306982564375084591726608),(364,18963987030250969489424),(413,511824727264539847126492826719412082516033),(658,33617080249854420357813283280169955600311010271280),(2161,1084509830952786730825913319478),(1507,62265693641489495605100560),(1470,25914499831027897241655875540787890963923203411337829765472286),(1661,23478213721347738643380882872791921989326739849232),(1537,544491668112341485588339692047501492092972)]
noncomputable def s16 := ReplayFast.carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s15,ReplayFast.get4 s15 0) p15).1 a15 = true := by
  simp only [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : ReplayFast.Good4 f s15) : ReplayFast.Good4 f s16 := ReplayFast.splice4 h ok15

def p16 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 20759400356711877 62285775915682946 253153324724192926 117024001187845881) (.w4 261569218492432398 124345215290907250 161499074884603334 94085877941735922)) (.seq (.w4 167552848433977846 165581127815465438 51298816680994002 354452421890744870) (.w4 94507046696060994 159671682297169410 89440342509291326 164034733295870510))) (.seq (.seq (.w4 212172151264840270 211461527287929335 208508960676187286 124345335577381914) (.w4 315604451366345538 70583636535086334 233838749319497674 163471482693815454)) (.seq (.w4 113795577349607990 7680314535907938 160794145961608022 288443133871064774) (.w4 204846246980817458 53381829818262986 196400077960322382 16678214858637822)))) (.seq (.seq (.seq (.w4 70161282339635778 340939904981993426 116608145298498154 331652776983465118) (.w4 255513628447676094 14425925700751798 72003007218178 170086161964008882)) (.seq (.w4 165723398466639758 24003529831851866 2470398644519422 70583494798934782) (.w4 204846882591410130 159533740707882442 114915021001821614 220609584271657470))) (.seq (.seq (.w4 231728030754996906 154464116032343498 165581127613878570 5991464662537918) (.w4 94505710922826038 119415834056526614 188349450469186654 124345361379559714)) (.seq (.w4 29908307609583998 115616394521287946 8662401452802118 164034531388493122) (.seq (.w4 204848467436177886 255230319511807434 20341435650736602 14426144487706030) (.w4 249148045620216026 173040536585044738 123216291906915426 159811204157088362)))))) (.seq (.seq (.seq (.seq (.w4 340379867221135814 307583346316222950 164034256563147226 54116448673272422) (.w4 212166636488695814 161644729030121974 92962490687755470 340379867060832202)) (.seq (.w4 94507046696067558 159671682297169410 89440342509291326 164034733295870510) (.w4 124488130507478467 305332693414778306 204854231330524322 71702640403914))) (.seq (.seq (.w4 245981081558779314 29766054194905597 20337076046206022 109849370020875726) (.w4 190773451768007734 160093770045394386 154610518527517906 305334849662426206)) (.seq (.w4 30048005680595342 212163329211303130 36388493189287158 14433648021278478) (.w4 17917159422362874 129232747379884102 130115392360089294 29484733844881918)))) (.seq (.seq (.seq (.w4 165723110703828126 159536760163865194 30055436003770882 26257405094305343) (.w4 309278943675613958 121359213466029154 179626084027269890 113373910449985930)) (.seq (.w4 88880592495516586 51298816807210146 59748121274688038 288443133887186810) (.w4 81278633323073978 70161200685188926 309980066970274386 159812303861653990))) (.seq (.seq (.w4 109852135966582618 233842842674730686 307865985279921046 164036017499738586) (.w4 20485599465017906 354455677437018690 345870101311887246 210479088001160442)) (.seq (.w4 112525053127760774 167552977230040222 354452417557891550 75929698233165010) (.seq (.w4 163897607775652478 69456637066154426 307865985279920882 70162643887919578) (.w4 57923864027400786 263953706036863462 20337394018616142 272401551334248058))))))) (.seq (.seq (.seq (.seq (.seq (.w4 98596070360812594 233842842466456810 331652776983465118 255513628447676094) (.w4 14012698171483994 71285736538522 252384638352688562 107033988873259018)) (.seq (.w4 134337461075777446 284642895304787430 328133545076131018 167412342778307794) (.w4 162345561493412958 54398284204937742 94929113169988226 187957817000397682))) (.seq (.seq (.w4 132331360426989246 182325955383067366 129691410158652486 331088469761919738) (.w4 164034544316255282 113788971755707486 70167759365673570 98913657510896102)) (.seq (.w4 117876423538183741 29485614066505914 304773385607643982 134340459076322762) (.w4 154464395065232122 88880785669689642 30048005680206434 92967159180887290)))) (.seq (.seq (.seq (.w4 184297392513157374 106328931304410330 134480406140487178 57923546098640030) (.w4 170086243434701434 212163329211303130 331651673345038014 305340797967993982)) (.seq (.w4 331370403225639414 13440655852375182 120832572053458006 129693510435014182) (.w4 20337192040466070 69174135621094530 57915127961290550 329260978442013266))) (.seq (.seq (.w4 233844813863126986 167552985823646138 113795577349608082 340379867242369634) (.w4 51298816660153554 304738984020873954 134338036524975270 123923449759999086)) (.seq (.w4 113791312673182246 340379866998313258 329442092849765930 154605184035922389) (.seq (.w4 51165698557125079 130255897884824842 185564038482567638 201047481521734822) (.w4 255513795783238250 165581127613878710 92399106918524114 34973276617383466)))))) (.seq (.seq (.seq (.seq (.w4 112671176410471902 86204496923001410 70164774052635794 305331748682929854) (.w4 84937837133010830 129974994005067782 70159405496997894 20339387043482786)) (.seq (.w4 20768831988367942 340379867196626830 309978077445593590 20346619611123142) (.w4 331652776983462478 305340798179022526 119386238703310734 339821220631221786))) (.seq (.seq (.w4 179516883478193510 88880592479784390 57072481213680802 159812303861654122) (.w4 94621057941837502 115621565731245010 41452642822065398 113788971763045006)) (.seq (.w4 106895552634786402 216953454868236914 87893449935098826 92395864115578802) (.seq (.w4 132616515927607242 304772552340084398 17243776167514386 19919223185677866) (.w4 352618995187726 204326465845527522 338834881461947761 87756826984124090))))) (.seq (.seq (.seq (.w4 269165302136114954 176418571454713050 339817282081720750 309984598172173934) (.w4 112522407306659414 163752953375560242 167271223087927862 113795577349608086)) (.seq (.w4 46374336309301858 162064408356913154 212172151264840258 159533740816925162) (.w4 25404188242936934 114779631616327690 336896025995057654 178670341122106481))) (.seq (.seq (.w4 163470374750196718 113796646904472786 329442092849765930 189506694039932509) (.w4 339814640734897746 275217636876031646 159533740716657886 331652944444328414)) (.seq (.w4 34973276617383466 91279078180462046 179548481753781950 132651613420460869) (.seq (.w4 113366582173994606 354170873991732382 213997486495307430 106329760235196690) (.w4 87468926856268094 54396725103101442 95352532482460890 64981646))))))))
def a16 : List (Nat × Nat) := [(1798,93640079868903482871508142640524648997514786018081896182308730418121641426952),(1813,1961818805635358985145047553078723764033882944383578619934),(1392,348485369409179892244671509420741266374664),(127,6085148750604673691343178336280587),(2296,41875570440495775796376036713383305244),(1661,65892471100333383129219088),(2165,4503009406563639872723594974314526),(1318,49266125505275839197200400),(1540,123035721279814444405114175945037567488524848687967707908326121114036119126024),(1451,27218984486495551099375938641829612625978531210528937847676958),(2393,507607708162635581513554706448),(2340,500932035922969947051109374612656340983838),(1275,4103635238280990110940655990184135833864765487),(1520,234990101062457177269858496949844215903203383048241163),(495,421517249850835139924739541938545766291670480724232854709025523844963274639168108347913624174593876672509062458147175069709668729073793639989259)]
noncomputable def s17 := ReplayFast.carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s16,ReplayFast.get4 s16 0) p16).1 a16 = true := by
  simp only [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : ReplayFast.Good4 f s16) : ReplayFast.Good4 f s17 := ReplayFast.splice4 h ok16

def p17 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 214560084236110465 113648955847810226 331652944444328414 271694247489507838) (.w4 493189095693406 34973276617376742 91279078180462046 340379866977601938)) (.seq (.w4 113364584991393390 48207432536630658 341645834435759338 129975204441168926) (.w4 189506590848125978 92399218583473278 271694247720457918 34832534958971998))) (.seq (.seq (.w4 25404188242936374 114779631616327690 248618345002542938 113649488375251714) (.w4 263957296773572042 255513628362211838 18085207636387674 130253823509431643)) (.seq (.w4 214037352544538234 113651094611886925 271694638258529738 329406371829976254) (.w4 43705465015309466 182651393492451330 236378947716845221 324333246450437822)))) (.seq (.seq (.seq (.w4 26952055825571206 109992877817531542 154462956381214290 88880592479785258) (.w4 14013501335997602 162060633074631510 354450867221760578 340379866977602082)) (.seq (.w4 336860656785753710 233840999857464466 51298816669849486 227787328251732454) (.w4 113364869380776962 128819885360092862 220610151364762042 121386390845330366))) (.seq (.seq (.w4 115620689460274670 273245980734849526 154747004006770206 34832534964736294) (.w4 54961049448417682 67489207127317682 88881442733491722 91278382443072674)) (.seq (.w4 214557833625932050 204846234001147850 35114018395596234 271694247508254174) (.seq (.w4 159536760163863742 213997585315305411 214557189471012362 179516449583731918) (.w4 113788971672471150 5991464675644002 162064408325980470 204846199673523390)))))) (.seq (.seq (.seq (.seq (.w4 185572431081186762 71702529120758 90816343950165426 94092994705165266) (.w4 269164219717062098 182896941131176874 112530099744342786 165581127613878570)) (.seq (.w4 39618210795955410 91276471061118990 123218302039561918 271694247570644054) (.w4 336860046961872062 212168899956647058 14426144487703770 305331546502529242))) (.seq (.seq (.w4 179092209127106394 10066301888173250 18932570318771134 119416581570761114) (.w4 87477916242480198 94647638154348206 109848566973668530 124070573673750102)) (.seq (.w4 179514426878795406 329398876862227814 35114018395591834 92402452790182378) (.seq (.w4 212168899934751934 154464115939282046 88880592479785574 354452417557897702) (.w4 5991464662537918 18085207497965786 51298816693699414 135467724657170319))))) (.seq (.seq (.seq (.w4 96906658003589623 87189934358206966 198371149892880758 94085899419456694) (.w4 165581127613878822 204846204033377490 78471660801598922 86204862213328222)) (.seq (.w4 120545225850421426 328696095690788222 70441266859016526 154750989721865322) (.w4 352223929504354 114779764978287586 91454570628057638 204846766624673545))) (.seq (.seq (.w4 92539018725795274 92580470534900290 165580479175789093 14291965506521639) (.w4 60166640179684150 17804793413961226 27093935839053338 130397339645451442)) (.seq (.w4 309983348336952914 135463979446110754 160093770064793342 159533740707877158) (.seq (.w4 340379867018234334 25411408233440466 114779631616327690 82939244950129222) (.w4 227785671560595138 56938297924981282 119951185683745982 274512171164702550))))))) (.seq (.seq (.seq (.seq (.seq (.w4 49189257582806262 251009015192028590 83248996842540050 54396725117388670) (.w4 258467285818607130 91270892154587762 154464279144107166 165581127613878570)) (.seq (.w4 162069339248596670 201468508544469311 113788971684667626 331658278878515810) (.w4 256776459188670974 111818084140393442 340379867018103102 35114018391264358))) (.seq (.seq (.w4 6545360508223842 114779631616196614 327145951771394235 70441984231017090) (.w4 121107394096341210 255509109949927174 165581127613878710 271703842677397182)) (.seq (.w4 269020776290910930 70449924434398398 6548380043644270 113788971759379254) (.w4 340381958870210238 91414051801992382 64536021045054622 295902074776652950)))) (.seq (.seq (.seq (.w4 134619498694249842 331652781278694438 258362407240668862 309975823513882233) (.w4 134478791270797078 91418677504318638 159112073782827630 18932725045072282)) (.seq (.w4 283093837955007010 492591965209702 269020235157406690 113648955780177450) (.w4 204853535540711870 3452786640496074 18969245231422558 27092510067597397))) (.seq (.seq (.w4 309977674740993810 134484117030244118 331652776983466546 255513628447676094) (.w4 309385631740137910 54682477848889018 89440729075747454 306324538696732298)) (.seq (.w4 288443632068400726 121108734204252634 109286767968980742 163893677917146150) (.seq (.w4 340379866995036726 309519772158731474 165586307277722010 159536760163864874) (.w4 135322451696845307 130079414584415934 109990442526515818 204853535540711870)))))) (.seq (.seq (.seq (.seq (.w4 248024318790936010 170086161730573946 118153045050461806 317156038269799794) (.w4 27096671948967106 22597255333743766 255940410488455802 231309447475169830)) (.seq (.w4 35960006779404662 246924303447687730 9078721197973442 41877617163699298) (.w4 154462827383292410 167271566683607338 165581127613878934 111685318417389246))) (.seq (.seq (.w4 159536760163860578 57071303181307126 130077722199396798 340379867033701410) (.w4 128989243239601127 184402852433958590 134196895314287082 113788971756229054)) (.seq (.w4 331658278878515810 57076174903083643 22310227071667582 113788971756229054) (.seq (.w4 331658278878515810 109286771086169062 109328231649185534 157133888950042661) (.w4 231307952901135458 57352817872405930 179232526621016698 165582377675461050))))) (.seq (.seq (.seq (.w4 166004924983087770 14425685182583446 51298816680985030 255509187243212898) (.w4 22348551088187226 119982615172159121 15660953234902590 15732523343348398)) (.seq (.w4 15696144867462709 204848467436177886 201434437863941578 308678701542475342) (.w4 74522151549737742 75089654186707010 159812286521609782 113796646904467910))) (.seq (.seq (.w4 66467186380710374 201186737183856202 129412061284599378 170085161070955862) (.w4 165581127815465438 128046051438696126 57071858365699673 133915411817893482)) (.seq (.w4 255653059961228854 281264551515724794 165723114960787098 113788971762913902) (.seq (.w4 331658278878515810 3449483671306650 212162341517335646 30048576939558274) (.w4 271699543382491650 71702371568854 167412342780265906 20807870))))))))
def a17 : List (Nat × Nat) := [(1507,6013931336093107732496),(1409,1157564203394908272),(657,1004423124366639182),(134,34714812298942100962284726298329161729660776996895),(2199,131655431420008536573184159867750581907782074901620213305995247647),(663,2305065626989235928116280921263114985680768618150538780700),(649,9482761450611327041648),(2253,77682375975049914386817068),(126,1267249148787524625004960119998303964302448705438254526860991964373020),(255,1059748007815654620504515551276),(1273,9482401162641271619628),(776,9482554285028602216526),(111,732911282605809801513478201380),(1444,7379476841839285346332),(158,14633481729342962268074664105954659642092855189403095788539808482326708240)]
noncomputable def s18 := ReplayFast.carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s17,ReplayFast.get4 s17 0) p17).1 a17 = true := by
  simp only [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : ReplayFast.Good4 f s17) : ReplayFast.Good4 f s18 := ReplayFast.splice4 h ok17

def p18 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 281686097987306105 1760431933295862 41455344352821258 281732084334400106) (.w4 87051902700819885 112380535922296942 234266351968519762 281690182615108986)) (.seq (.w4 17806829222563030 163893677936020606 113788971763045006 340379867242369634) (.w4 43699477626561746 49616439326082342 18085684263453946 116751064570068994))) (.seq (.seq (.w4 309981467201667579 27236679114100474 159807815494861566 340379867221135814) (.w4 135292508160332386 159811517699400298 340379867221135814 271984208232551010)) (.seq (.w4 307585914741792254 160093770089308778 340379867221135926 165864187494732070) (.w4 170086123260805218 75367074952418735 331653850701305438 203298710302824126)))) (.seq (.seq (.seq (.w4 58165727509684710 195277373341894610 340379867017054318 167126310897257054) (.w4 18932755121505498 30048576939558274 46379477180285442 167416560377987074)) (.seq (.w4 354452417557893778 270153909197378991 271694247660920319 154462827547919410) (.w4 3453130238005546 41024984554970623 212444065741865518 165867374337917402))) (.seq (.seq (.w4 159536760163860578 641231389428982 307582392841864242 170088639889217430) (.w4 91413145599021530 195282711998697210 281686626418494046 165587776293244150)) (.seq (.w4 166004924982955170 14430701575803534 3451476564444378 18934060859333726) (.seq (.w4 36804221198210958 51298816669844310 174729737526944230 70445252895114258) (.w4 267191111841549690 211155658015838 130253054624334382 204848287067605102)))))) (.seq (.seq (.seq (.seq (.w4 165863848154310090 160801967105441890 134902073365434090 165723398466638434) (.w4 35857743834061918 204845564119681649 316174293655725514 113366540126591698)) (.seq (.w4 303785921037927422 224694940120455582 224409629603994266 92816577593017046) (.w4 43421661949005014 35821227869675374 88880832915639454 5991730824285346))) (.seq (.seq (.w4 9078111315494106 154464584087708198 159533740718232118 54116448399984706) (.w4 18939313399341062 36804221198210958 51298816669844310 134901755381621222)) (.seq (.w4 128811080690242146 237079358023474058 130255635754978982 499627229380966) (.w4 88884363262756326 340379867066469538 159536760163860578 230848804858433258)))) (.seq (.seq (.seq (.w4 75936527300628890 116603841867616014 9082286337496766 255513967576949286) (.w4 288443133854814646 108441419644736050 160801975770220050 134902073365434090)) (.seq (.w4 115761590286750306 135883323025559311 15974102475149070 160801967105441890) (.w4 134902073365434090 165723398466638434 36804221198205466 354455161952863062))) (.seq (.seq (.w4 62559631545176502 309414230904608570 70440850423486698 65232919048162682) (.w4 67345772299486746 54116293807769250 160801383139844654 163893677955288826)) (.seq (.w4 113788971759899062 340379867242369634 212162341472773330 30048576939558274) (.seq (.w4 305331546502529538 62567255019192826 204848287128947306 231309596616664522) (.w4 62561522389949922 154602285057377950 331652944444328414 115053002061185478))))))) (.seq (.seq (.seq (.seq (.seq (.w4 340379866998706954 165723106551464194 67347756853566558 163897607775652478) (.w4 89440342505361850 212162341518516782 30048576939558274 305331546502529538)) (.seq (.w4 285314212695839510 111818084242621606 255509015652800190 135606953646330294) (.w4 331652944444328414 307865989575152394 160801967105448530 165723398466638614))) (.seq (.seq (.w4 36804221198205466 51298816669844310 204846246980688990 354456682552042954) (.w4 302380818182999823 56931979907506594 104363373944571478 89440342520301374)) (.seq (.w4 160801967383707906 165723106417775154 354455161939233894 49616439326085558) (.w4 18085684263453946 17812610256273410 340379866998706966 117873352481083151)))) (.seq (.seq (.seq (.w4 285352793172810158 70443204131225858 201474435550748130 171491462218190574) (.w4 113795577349607722 331658278878515810 111676762525598150 354455162133610594)) (.seq (.w4 135639265571574198 308612248968957661 94933584206963429 60166927738019846) (.w4 171920258868119202 204848403058332090 354450837058168266 44826404214735386))) (.seq (.seq (.w4 70920675460118 171946569995847090 54967410301932453 159668503808771586) (.w4 135646141971632566 89582308458439213 285813042046767670 208506267743495069)) (.seq (.w4 78462762780269342 247490547730156350 116886042693802502 163892217607035474) (.seq (.w4 310544116489194598 154468780129456678 308709332360303206 108441419644735926) (.w4 176986786931082770 354452417557891550 170091642246603986 193025134489473590)))))) (.seq (.seq (.seq (.seq (.w4 120543950217481554 281267536399369214 160093770129147358 161501136563280990) (.w4 257347274335100731 323210017935532118 161504851492674426 310544945397697730)) (.seq (.w4 154464382239316202 115761645945557290 54960272130646926 113788971765538746) (.w4 340379867242369634 99435125639980242 58902596857304730 70445536333596238))) (.seq (.seq (.w4 162767864010315274 67485612376268806 94648845040158210 86767352459107310) (.w4 170091028141639194 163471461222781370 165581127613878838 331658278878521178)) (.seq (.w4 128395452187741286 185712004365754350 86912251964755158 58623264949607530) (.seq (.w4 54117685374944942 94515941572150810 91978109834037898 312517009674405458) (.w4 171918519404793198 159530815795956954 165723110703829558 165581127613878890))))) (.seq (.seq (.seq (.w4 331658278878521178 18932600281039066 36804221198210958 51298816669844310) (.w4 171947119483888102 62420995458671045 224554108191577246 60167065199387226)) (.seq (.w4 54959675040270138 67908735175427594 70440850321774186 172197507595439470) (.w4 159530815795958554 354452417557891550 15983826335766206 49616439326084198))) (.seq (.seq (.w4 18085684263453946 201932429397131266 246087918719140397 129690104670913282) (.w4 70448555510400590 288446449665250910 54115623770071622 159669568992642570)) (.seq (.w4 340379867221135922 3451476675726498 165587071914417246 52151482604562266) (.seq (.w4 159536760163863934 255517596793209603 98031212522738102 310538094945836706) (.w4 164034531447478506 340379867018234334 247527110961341650 0))))))))
def a18 : List (Nat × Nat) := [(2001,702384679313076020133336444115650171101213),(539,76168709943337603688169545),(1919,345748155015781575454492094260298912096267),(126,636377348533252519029331320848),(1594,9736190502156195050129580449046673),(254,623971048102066253031857840144),(444,24106596523358011283740983886933983485969880266540460589260828),(1684,345753971077914578889395712944496611393562),(2192,981902380336701518),(963,121204259149251292461400227),(2030,166841208839703543806558371),(1221,5111570822123117831089434608762896),(1434,5192829222017845847323992394006544),(403,43939738380801832682306898070542468848864477831196),(192,345753970976453012967039342805478573072412),(1960,4868181920481927082142017031364636),(1758,197473403927820442211068396836122359549485278508120719013055815708)]
noncomputable def s19 := ReplayFast.carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s18,ReplayFast.get4 s18 0) p18).1 a18 = true := by
  simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : ReplayFast.Good4 f s18) : ReplayFast.Good4 f s19 := ReplayFast.splice4 h ok18

def p19 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 62530183206086489 67344556828329790 54119948824807086 288443219985237530) (.w4 201193832589761714 171491462117132242 201897343814409082 159530944688886550)) (.seq (.w4 113788971759899174 340379867242369634 212162341472773330 30048576939558274) (.w4 305331546502529538 212413301709931002 496560514990554 135463936394994282))) (.seq (.seq (.w4 159810929249688218 340379867221135814 159536760163860578 6833295324649367) (.w4 20058478672937322 248754621087421570 112526105358049830 88880781364236854)) (.seq (.w4 331658278878514338 111539328104988770 165587071791202674 287464370006107994) (.w4 10907338055681398 27236107804542202 176980224262971371 287457430501265882)))) (.seq (.seq (.seq (.w4 212451891031642538 154604844829053494 88880592479785574 331658278878514338) (.w4 349388084084408490 113645919156765522 44826404034781762 165578206981325846)) (.seq (.w4 23577443286361946 331369407994990210 288445586350345958 94648845040158210) (.w4 163893678117558166 113788971755966914 331658278878515810 36804221198205466))) (.seq (.seq (.w4 52716851867222530 29910167611842374 30050921962078982 128430017186273175) (.w4 351493563031161030 354452417577421454 78745873946945287 234402249246446690)) (.seq (.w4 349806534257877434 134619520370415466 172056834565279454 113089055297442578) (.seq (.w4 238199030166651730 111534856813748038 113646065193653014 305332693407830462) (.w4 340379867066469538 30047941249803474 212161868970131458 17843345324579934)))))) (.seq (.seq (.seq (.seq (.w4 23011402037795265 183601337252250262 54396725093402822 346006518895282830) (.w4 109848566934345578 154745754120818418 88880592479785254 17805802695491754)) (.seq (.w4 44826404214735386 70920675460118 204846887066600882 113087560650794442) (.w4 170085341499167514 172096885307019874 156858972653822581 111534856813747054))) (.seq (.seq (.w4 35120164698398174 495907673146070 172057401606213374 204853535550017246) (.w4 43708308220093898 212161868970131458 17808160952491102 184721340277756699)) (.seq (.w4 156861201677091634 111534857029228786 6688567612604586 35122213183095142) (.w4 255509015599448078 120370524879267674 234400698574899366 94508790452390522)))) (.seq (.seq (.seq (.w4 307864907257940470 160801383167493674 120826842569051510 160234511875510714) (.w4 54960216430678582 165581127613882298 102009616092960446 237217024522128661)) (.seq (.w4 288451023805686986 54396690747433542 70445961335343742 220894224737045330) (.w4 159673537729727574 154745874379641394 113788971761734246 111685318417389246))) (.seq (.seq (.w4 111152484745022606 308713829104689753 54123341828523834 94648845092455946) (.w4 115057692149088294 14989129012019530 351850164978226 16680920722506846)) (.seq (.w4 178673390480203178 112523012920902458 165863848201097658 113788971763045006) (.seq (.w4 7680314522801854 49610542605732966 18085684263453946 43704812070441570) (.w4 269019986028331198 3456707791881190 156856799447555166 118437711286796479))))))) (.seq (.seq (.seq (.seq (.seq (.w4 56929054943811146 237076403102223574 109710178645118334 156852134891686938) (.w4 493653054128386 167129304505196398 3449402134827670 82264616177704030)) (.seq (.w4 36804221198205466 165581127547945814 331658278878521178 233101253055550006) (.w4 54117170019633018 288443219721126566 109848957713190658 70449234164912570))) (.seq (.seq (.w4 288547240902203070 94510504301892362 56936201797568026 159671587807893894) (.w4 204852732298334770 95634242826249674 23574257415950054 55249576775978626)) (.seq (.w4 162625056248628746 310546860990337542 113647671484293130 204853535544381990) (.w4 6723666359559626 302946671607090529 307582057829174654 354455162090361126)))) (.seq (.seq (.seq (.w4 310118240384913846 307865985279919934 164039663881097690 119952770545684922) (.w4 258185226746659498 99862492991657318 288443043655256702 112519826063560050)) (.seq (.w4 82263774368174522 331658278878514338 18938609051832886 30048576939558274) (.w4 156862747801354754 76843423961882 196364185996821938 102106677944847510))) (.seq (.seq (.w4 94371961510628582 163751626168273634 106189482331409646 96908148301827122) (.w4 285353987443825459 154464394994590106 8233540356476006 37828068671036510)) (.seq (.w4 17944929806779885 244954751802606334 113655887852800706 88880592479785258) (.seq (.w4 204854231330524322 13021772067186122 303087417803580855 165864187494732070) (.w4 8233540356476006 303118234220829790 234402304892012709 70589284415903146)))))) (.seq (.seq (.seq (.seq (.w4 135462665258994298 61864492318004742 94506909284370630 54116302397966854) (.w4 160801383267901998 159530824433734074 88880781364236746 204846886858853478)) (.seq (.w4 163471598817977802 354452417739295886 21469546470408562 331367238940557822) (.w4 94655987570773606 92824377333195662 331650603729755230 111539512837999758))) (.seq (.seq (.w4 354450837193163122 204846766675399222 41878414720869834 134483902421475266) (.w4 8243509097202274 172056366261666162 7674911280800978 53551874905538870)) (.seq (.w4 354455161939233894 49616439326085558 18085684263453946 17812610256273410) (.seq (.w4 106752449446314395 97040798378952762 29915952708259430 331652776983465118) (.w4 354455161939233894 340379867014566326 130678217842270619 128282729806239466))))) (.seq (.seq (.seq (.w4 97040188393590374 329546417786653910 54397631324948282 201469311703911062) (.w4 111816331795040874 255513782874743194 82264470083015094 162773292852120626)) (.seq (.w4 170090731674210822 113796380579928806 302696141837510490 117877303786283609) (.w4 111816331795043934 111685318248960442 164039019674669586 330948190683238950))) (.seq (.seq (.w4 13159867947352818 67485577913898846 86767352425416502 54115224356589158) (.w4 94648871065290266 98033434103718890 310546504469650718 242283677318450226)) (.seq (.w4 113788769826442398 340379867242369634 302696141837509842 285353987200458953) (.seq (.w4 111679915175387542 70586212612276322 135431012325722738 208507818207553270) (.w4 99862480070053094 89229986 0 0))))))))
def a19 : List (Nat × Nat) := [(126,76168340567057731181469712),(2050,1569464771020842072642184962723637546325693990336754745360),(2152,345763110595397888621095055536536527560732),(268,4059081392232897308129416246200553071022694429),(2153,2821370972751141712124056586448796321409392669),(102,49266125505280237310959632),(2150,1961818806000433397036360966680932003474580445826182930463),(2149,2576046777649619112506041263407115),(1481,735052452875686920215615271023006266302560),(680,4505988796635653279990478989649185407145875766891312415698559654306541204280997939116361879076875)]
noncomputable def s20 := ReplayFast.carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s19,ReplayFast.get4 s19 0) p19).1 a19 = true := by
  simp only [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : ReplayFast.Good4 f s19) : ReplayFast.Good4 f s20 := ReplayFast.splice4 h ok19

def p20 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 307583432223951521 163893677988585478 159533740718231846 113788769852131806) (.w4 331658278878515810 116746653743125046 26248364353555107 116744669603370602)) (.seq (.w4 165581123263464274 14434828933474138 44826404034773498 18085684426769430) (.w4 305331546502529478 302939005018211827 201897344030283310 82263774321380478))) (.seq (.seq (.w4 204854231330524322 163471598817977802 18929735510598042 30048576939558274) (.w4 51298816667877890 53551011707822566 265927449665181582 121108734259954966)) (.seq (.w4 109848957859598066 53551011692874998 165588042619232666 167412347111280934) (.w4 18930607390402394 36804221198210958 51298816669844310 302691593330958822)))) (.seq (.seq (.seq (.w4 291260374894970133 116745073145092610 154604845001938622 44825807172604562) (.w4 109743593559098662 112528428956590497 204846886858852830 163471598817977802)) (.seq (.w4 308570411639704682 190773013636257386 17803732792968410 44826404214735386) (.w4 70920675460118 354452417736279474 314338840334605703 113373463833683130))) (.seq (.seq (.w4 251858624034704490 204848403011542282 18932664819066314 30048576939558274) (.w4 109708409362907650 14434828924294446 51298816850592250 132336406801229658)) (.seq (.w4 106053048420604742 54398022203152986 162630888813823514 201475191512438350) (.seq (.w4 164034531435286254 116470659183224018 231587214841580666 29916180341523174) (.w4 54679926653257534 307872500777686574 308573074434629642 261561921551013482)))))) (.seq (.seq (.seq (.seq (.w4 39476876239510422 113648955862752682 154605020927693242 88880832915640938) (.w4 49610542394969190 18085684263453946 204848467436184038 163471598817977802)) (.seq (.w4 269019986040392926 3456707791881190 190773013541231710 17803732792968410) (.w4 354448929938544526 111819394122290839 121530487135476278 113788769826442398))) (.seq (.seq (.w4 331658278878515810 310226706639295030 236091086059932538 13019130458997482) (.w4 54678994630415918 170090061794576878 160234516166544542 113788770028030430)) (.seq (.w4 331658278878515810 199816956244857398 310402691714062945 165581089062462018) (.w4 36804221198205466 9086885947310934 283093472891837918 109709740756369506)))) (.seq (.seq (.seq (.w4 14434828924294446 51298816850592250 132334521395390298 29910175896115638) (.w4 113648925620642414 331652781278695866 70449121558498406 89166671611106962)) (.seq (.w4 162764556758354174 170084087497565162 199784258631831142 302661790638478998) (.w4 18929735573766554 305332693411500582 204854231330524322 30048005976040906))) (.seq (.seq (.w4 49611332633035798 212165171799982082 203297451867407611 305340368556070494) (.w4 98033434033300635 52710293355301454 331652897202439626 320288529909618366)) (.seq (.w4 248056955179044621 306318740735856358 113092684515705506 97040815654110026) (.seq (.w4 74527430082759830 159951623928874506 167412347116392894 340379867196623326) (.w4 164039019644260066 165581127756747490 117839900087362770 130681765199152678))))))) (.seq (.seq (.seq (.seq (.seq (.w4 54396716742674458 113092693072087690 24277944943679871 10632687902729014) (.w4 340379867064501038 242283024468873518 111544580766239906 29626072445649711)) (.seq (.w4 204846882595998770 330948190680884682 330989509435654902 97048524913452225) (.w4 330945108256427754 54961169725066018 314340068695541258 243690334810734894))) (.seq (.seq (.w4 305332693411368094 134055896096773822 170086260751011430 331652944444332774) (.w4 78466949264675366 55523316493388446 72693315864306258 79315687239386842)) (.seq (.w4 234405779548606082 8240579870395670 160234512029909362 340379867065029166) (.w4 111684515090078814 170085212614626434 331652944444332774 134195349255133967)))) (.seq (.seq (.seq (.w4 256635001367366934 239605941399258278 165862563865231594 165581127613878894) (.w4 111685318417389246 255517201559519330 493188961341878 34973276605318118)) (.seq (.w4 195382828965109214 203298095871105502 94789458046162526 85218217844606634) (.w4 114774241557678458 129693510609080830 88880712726548194 354452417557897702))) (.seq (.seq (.w4 5991464662537918 46373919398756570 20765254243385346 128318772974125634) (.w4 113367596709250425 327151243259874938 130261575762118442 90855826416405718)) (.seq (.w4 224266847761926574 309975879442171474 331652897242812862 91277579278556254) (.seq (.w4 34973276617383466 204846234054106590 132616125111936458 54404069487482506) (.w4 57076067566030598 204002955893083506 91277579278556254 34973276617383466)))))) (.seq (.seq (.seq (.seq (.w4 204846234054106590 51161771848869322 331655156332562386 114780740002322110) (.w4 118158581249120879 204853535540711870 72974837026760138 130119695781004826)) (.seq (.w4 159816877988318766 165581127613878726 204845568377038034 289286810626663882) (.w4 317161179346830086 6263490619575562 273383849122011774 13018469151605078))) (.seq (.seq (.w4 165581123340933742 305335047055282790 49611379871253334 3451476569030658) (.w4 20337200679950222 204846199629218374 271694247522936266 19914820754807902)) (.seq (.w4 38351345714135054 114779631616327690 106470183088007002 129835527941720454) (.seq (.w4 159530893036293874 165582652393591230 20768097794067618 162239054606041666) (.w4 131521560206315141 54120717769312442 70582120413072666 172197919891720146))))) (.seq (.seq (.seq (.w4 134619369838806646 159530824572150338 164034432647500222 312547830611121854) (.w4 56935669330942181 340379866977867350 40147519416639974 12318058546922622)) (.seq (.w4 48063005488120730 130401991313786022 9077673369735730 13023086348409950) (.w4 87614023658676143 116604348525906658 127721420361244590 88880609570529898))) (.seq (.seq (.w4 340379867066469538 307585218960368850 99855071356064038 159671682297169410) (.w4 170090650001540618 20759400174265010 7671608504681722 354456682402217986)) (.seq (.w4 162203870341958782 78463534577193526 130963532285413542 234405779689115294) (.seq (.w4 118158555495989618 248053282913062258 57078502775392210 61855386826116678) (.w4 55242056242890950 89863611540899490 83593718 0))))))))
def a20 : List (Nat × Nat) := [(318,6013931336093174980624),(2342,36225661849066902245855509393331945488),(2351,163816975730173866704085021),(911,7527005704551047487504),(1152,8080408026762334035984),(2220,281382181915561726765474049593521858236335732614823967),(500,90395617189784881117521498490929389584),(637,11156497206697626089198148891078105543505828168407467369202770797986772050734577333196847980450282361988213249596505026854926)]
noncomputable def s21 := ReplayFast.carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s20,ReplayFast.get4 s20 0) p20).1 a20 = true := by
  simp only [s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : ReplayFast.Good4 f s20) : ReplayFast.Good4 f s21 := ReplayFast.splice4 h ok20

def p21 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 307872642478705141 162209492462804998 20337192104563162 3449436516713038) (.w4 7671608504683622 159670114413248514 160093770088518194 165723106417775050)) (.seq (.w4 305332693407308894 204854231330524322 68575908099335626 54405379447654094) (.w4 57919719406896642 135463850549250642 204848282762153658 7710568239801802))) (.seq (.seq (.w4 45917700500162461 68613315931348550 77760913396927714 167271394879539374) (.w4 70582253508956822 45917228316825278 124202446256283206 331229220139109838)) (.seq (.w4 61435686910494890 160234511772354254 78745457421652626 88877551458130826) (.w4 204853535545822370 115762632791008714 131943296121244278 57915570563258390)))) (.seq (.seq (.seq (.w4 70587420405075598 7670783821945950 27937248434259542 51302278422528802) (.w4 331652944622717406 204846247162219682 94648076246132170 70159405639698391)) (.seq (.w4 124209155015484831 113084962150876638 331228064771018190 159951928759624274) (.w4 167412347116523958 70159405490147779 61715791743750594 167552848284419750))) (.seq (.seq (.w4 57069285762204198 28218718992404954 88877289517679382 340379867066474982) (.w4 55848415486092498 34974590854038753 114779713438680218 89307714141228246)) (.seq (.w4 170086161833464462 198230622988698835 70160474824968094 55806213197205162) (.seq (.w4 69315972619635438 57069285644240394 164034540025220222 165581127815465438) (.w4 331658278878521178 19352265815690394 160794145987691290 110556059777926743)))))) (.seq (.seq (.seq (.seq (.w4 306315974746768394 76076934076503290 116745073209837222 195978612651524342) (.w4 354032155117953574 130397227954013806 112523382305001054 167552702356327582)) (.seq (.w4 165864187494732070 159533740719805074 165581127815465438 331658278878521178) (.w4 19352265815690394 160794145987691290 131913215032103650 187397929408726734))) (.seq (.seq (.w4 90425951605032862 340379866998704770 310120830290269391 160234516166544826) (.w4 187397396927259247 65241289899705966 307865985279920390 112528244343246014)) (.seq (.w4 255513916045988402 113795577349607862 340379867242369634 27937239800292562) (.w4 87895751993656094 61297138758814446 131662061484181406 161641929647787462)))) (.seq (.seq (.seq (.w4 113795577349604946 340379867242369634 28077981583615186 69320216108926386) (.w4 188906632221100554 310085638351554158 123641682534536682 54678994630415610)) (.seq (.w4 275215661311396334 76070349777477470 164033010969020070 305332693407308894) (.w4 204854231330524322 27799118150182346 28077981495919394 57074242145813938))) (.seq (.seq (.w4 354029168879180154 275215944616054538 54397764692806846 354452370420991574) (.w4 27937252605365402 170086161725326110 115761272166455675 194854602647602318)) (.seq (.w4 187675414432517910 57919612122500730 340379867064895434 110700365236374682) (.seq (.w4 54962836155465766 119419072439064994 98033644394712054 123221712023129126) (.w4 40608492844551634 35114018378809870 86210003302547946 307866758408112710))))))) (.seq (.seq (.seq (.seq (.seq (.w4 159670114448640534 88880592479785526 27799117995510946 51299671369515810) (.w4 229481934587236826 159812303861653990 89343508302735194 111815936655950113)) (.seq (.w4 340944822649290998 124342393450471974 107741099419831170 109426229818497258) (.w4 164033315922841006 159533740718231846 113509837493570014 51299671377773334))) (.seq (.seq (.w4 229481934587236826 159812303861653990 94656348488148826 108335406868925446) (.w4 70164838538094041 338797520746780350 61292827775668722 235956344347498166)) (.seq (.w4 70160474824968094 87893321082539014 229475199970772914 305332693407304830) (.w4 204854231330524322 27799118150182346 51299671377511202 54682627251999194)))) (.seq (.seq (.seq (.w4 113791248028079286 35928938109800090 81701640356825162 114775413965919806) (.w4 78660463822042 284509523830574698 109426732363751262 134902575897709814)) (.seq (.w4 70160479252326218 342207246773456538 167271605333727610 88880592479785622) (.w4 354452417557897702 113514905766008510 27936982022816534 328382748770763550))) (.seq (.seq (.w4 97604693147323418 94649493580226458 204569689768010914 54117655293397246) (.w4 70163262258750574 242283368045678318 28218456999401850 305331546608173846)) (.seq (.w4 340379867221135910 354455162041995874 28226466297909686 234260875819683566) (.seq (.w4 134061840276590314 165588042619233490 221451067288394846 116752563610001894) (.w4 129692114808636851 201469702560743486 28227240383815590 109990451116052198)))))) (.seq (.seq (.seq (.seq (.w4 116743312208235570 340379867221135926 159536760163863714 19885805165281866) (.w4 240458032615195882 134335382447922910 217231772949745330 201469672683938394)) (.seq (.w4 2040760296083718 112520483346517062 113796380578484666 221451067288394846) (.w4 162773722302194150 65093147952484862 203161155291744059 213716024418699038))) (.seq (.seq (.w4 163893677938647578 159533740669866550 57634061069257806 270254343608404226) (.w4 218917959857800630 27800376551086230 159536760163860962 247768350401659623)) (.seq (.w4 97047665941225298 132364456078544486 107737727884400598 112522321418328470) (.seq (.w4 354455162091672218 305330610302816694 106330069459079694 198513128627047442) (.w4 92821319427623322 94647620984442606 340379867221136098 70521219880995))))) (.seq (.seq (.seq (.w4 312367703984114758 129695786791931570 281553933367055966 134481303825359394) (.w4 94647620999382842 165587776293244030 167130485599571106 305336739137129550)) (.seq (.w4 162064408639246638 92965789155498019 88456863741054698 162488064175965618) (.w4 163470061061739014 255519297678288082 154750186584478134 27804227981125466))) (.seq (.seq (.w4 205976493351440050 129692969331657258 218917307030509150 492746759019394) (.w4 54966199095722982 85359895987029522 164034531440534138 113796646904472786)) (.seq (.w4 159533740719542938 305336739137129550 351321129998946606 198517131708663694) (.seq (.w4 115758643661309722 54396716513167766 95351299878101214 19915563723721354) (.w4 495456860573414 30048233382810674 23831074 0))))))))
def a21 : List (Nat × Nat) := [(487,8397467283858155912824648285429790),(2407,735047301305862297027783897214791948746768),(308,6043831382014382268066248889467272596048707631),(1342,323297318368727416150949364379077776771677153502035984),(1325,145381152155992398890606646),(2169,89614560124944),(364,9482707429958403760175),(462,10993595907898846412772852787322927),(185,734122477349101613),(1544,527425026173864409790451032111),(1204,64685353687693858615861295),(181,3221884601018003514764095165518635301409336448813649225405551228868444195276903286107964529536287946890754259917571610294758319606793179244202672139)]
noncomputable def s22 := ReplayFast.carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s21,ReplayFast.get4 s21 0) p21).1 a21 = true := by
  simp only [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : ReplayFast.Good4 f s21) : ReplayFast.Good4 f s22 := ReplayFast.splice4 h ok21

def p22 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 130674760109203913 82550785666780906 163470061016385842 162064185114825314) (.w4 217372514807255558 204846251285484242 247774496511043018 110552769732746334)) (.seq (.w4 117872746927292550 110831401486057862 305340798006139030 51308406351045842) (.w4 322501614653475458 201469088387244718 164034531513401478 255514010538806434))) (.seq (.seq (.w4 221451067243041206 162070034860417510 204846251285484242 36672072712168906) (.w4 32447599625044234 282109423093095902 38219550565277186 70375218938870)) (.seq (.w4 16965015597154450 154464446816003282 166004929288409386 221451067288394846) (.w4 162492247325483494 170086428167965850 89018026014248038 204848403198446198)))) (.seq (.seq (.seq (.w4 162486384701941194 129659370919236306 83672476268303966 94647620984442606) (.w4 204853535478190602 170086428167972298 88453573906960907 32444082032941950)) (.seq (.w4 269310270221779434 71427738115914 123919764537540750 169524938406695434) (.w4 165588042619233490 165864187494601370 159533740719542894 154750186584474186))) (.seq (.seq (.w4 73786802790541146 29908393565816910 88456473077419078 134058511727795330) (.w4 224691499826348578 342344797545758978 159810886318366610 6403927393243590)) (.seq (.w4 493511087817126 34700000816464026 17248543688821326 165582712528642538) (.seq (.w4 178525656450142826 255514010540641386 154747626733769142 354452082728829514) (.w4 134520242064794834 69879850199752385 4996183109340610 331653064701580242)))))) (.seq (.seq (.seq (.seq (.w4 167130880897521342 221451067288394846 169564306115338726 236650939242185553) (.w4 116889551667006614 69878299827834210 204848304270544030 305330610529707466)) (.seq (.w4 189225256645004390 120552063412544034 165582545019407742 307865985279920390) (.w4 134514860438393306 242987218802118309 233982196972194078 340940612691659878))) (.seq (.seq (.w4 178672295441403586 201189619232476406 88316246639709934 6413943289350738) (.w4 94507978796113366 81280901283251714 89440342541797302 169523211831026222)) (.seq (.w4 111402176829133538 159667670530326794 166009189757681706 255513971882267238) (.w4 6123139703443894 44402834342609414 30469913194856470 167548123773468686)))) (.seq (.seq (.seq (.w4 354452086945682062 231628039411534926 132684324061122233 135359332741091077) (.w4 135889335819768881 135329499894451986 232434084600285470 116747199236476602)) (.seq (.w4 179656783514110466 231586949565453910 774071259693922 5700033738375434) (.w4 112519766079504422 167130880686492830 204846251209329742 268739224005846474))) (.seq (.seq (.w4 165723458736816618 159533740718363234 305330610343712918 94507978714845482) (.w4 159671682297169410 89440342541797638 34700000816472622 170086428115281754)) (.seq (.w4 336437021466530358 130403816583270166 170084727271657226 340379867070138830) (.seq (.w4 159536760163860970 129981604029435659 113790393558830450 169523495476340570) (.w4 109008729023221527 217196456516847906 121390058822374998 130365644089923262))))))) (.seq (.seq (.seq (.seq (.seq (.w4 247208725033854546 115906691170377018 164034531387445014 160797771019920594) (.w4 19502529706396110 305471244859015882 165864183210119790 154600760315156630)) (.seq (.w4 54116448427247482 34700000816472070 110554470539924018 153342811496710202) (.w4 159536760163861402 75227647410475559 281830481919020402 236650939435909782))) (.seq (.seq (.w4 8093335455996450 211121265246382 116882640850452630 69878299880918358) (.w4 2040760305388650 34700000816464794 164034415424372918 167130880897521342)) (.seq (.w4 221451067288394846 169529121743249894 253542245664001126 121247641983714766) (.w4 97185207930259506 121530487058268962 169520999965069758 30057841333045842)))) (.seq (.seq (.seq (.w4 159533740767779714 110555638635105386 6403557872304262 154747626733376154) (.w4 305330610302822234 131769041604773954 20621476091599910 245798940532218006)) (.seq (.w4 159533740667109518 128676497890025958 237498448056228574 29769429852292814) (.w4 111817349718019230 20618194708922758 354452086945680462 27805597932167654))) (.seq (.seq (.w4 185849722507167494 86908858725634818 97185354105030710 331652776983465086) (.w4 159533740767775846 167130880584911942 63545031186122818 89440342509291946)) (.seq (.w4 201190203318805038 160796053011108578 176277267007736322 207802314225683706) (.seq (.w4 20618237465133198 354452086945680462 94508060338758118 159671682297169410) (.w4 87091708456146622 129271323760858101 306741331088056834 116748195565211258)))))) (.seq (.seq (.seq (.seq (.w4 176282721630882306 340940132698493938 113791265268896190 160797771069854354) (.w4 204846251231087054 255515590973924810 207799320420094390 20618237465133198)) (.seq (.w4 354452086945680462 94507978724024806 163897607775652658 135286989257249210) (.w4 121143489042261606 179938258394353017 307444739349744886 288443133887187762))) (.seq (.seq (.w4 88317827124629946 340379866998837970 218922263566424962 207802314056735838) (.w4 20618237465133198 354452086945680462 28507979913601510 165587037518895618)) (.seq (.w4 340379867070138830 167555541280167698 5002861677449870 159533740569853954) (.seq (.w4 501899284912278 288444985180619750 336436914280310618 320391849416396406) (.w4 179942175407146506 115757862051187750 160797771222815286 247775849496512974))))) (.seq (.seq (.seq (.w4 110555638726465614 70521219911942 221455538356814006 305330610302816558) (.w4 204846199736048734 25411408240387530 114779631616327690 234261086603124742)) (.seq (.w4 129411086501188603 98027000260267362 296049340518043402 25410265729143802) (.w4 492591965209702 271701931132650466 4719385495407806 70521446275150))) (.seq (.seq (.w4 164032976591061174 167558367456208082 159533740719542570 305336739137129550) (.w4 160797771244048686 230602017962824402 27796510911303086 204848587671540450)) (.seq (.w4 121491833404073418 206683590994632614 119424436863307130 159533740669737370) (.seq (.w4 154750186584476750 169520999974381402 230636396185196222 120550337079873213) (.w4 120584640767397306 0 0 0))))))))
def a22 : List (Nat × Nat) := [(1204,932357283991003183),(961,9298239966677897388049),(860,4868293349896206018202766254768145),(660,932334743734198319),(45,596749666860649686204032581660),(1638,4888573278179982094160990770159644),(856,155662805933124945318141712861444605792005312741515278)]
noncomputable def s23 := ReplayFast.carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s22,ReplayFast.get4 s22 0) p22).1 a22 = true := by
  simp only [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : ReplayFast.Good4 f s22) : ReplayFast.Good4 f s23 := ReplayFast.splice4 h ok22

def p23 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 305336739266497889 169521000146080046 120579680291329726 123078732513875309) (.w4 13308907689151922 4997098005662826 58337984583374906 82544196994145794)) (.seq (.w4 200490329872600214 159672820516980314 331652897242812862 110835640663215266) (.w4 204846109542912738 303470400898409930 302518935742253618 119422684769091962))) (.seq (.seq (.w4 230602053325492962 340379867018103934 20621424479378526 354452087023802518) (.w4 6407092712313554 130393285409282459 178528856482185358 120128124305084022)) (.seq (.w4 112519817575861678 167558367456201886 159533740719542566 305336739137129550) (.w4 92962284676911406 4997750905143479 167130880811270202 221451067288394846)))) (.seq (.seq (.seq (.w4 277087747218809318 246083297602899405 220428709331462 123638035996278786) (.w4 16677458966416706 6406985570392142 165864187494732386 20622910627451502)) (.seq (.w4 354452087023802518 6441577076039362 354455952528838085 281439987846160870) (.w4 123219315656953293 281828390246714799 121108368999783270 92957306766040894))) (.seq (.seq (.w4 340379867070138830 255514010538807906 305336739137130934 169561944069312814) (.w4 86913974068517077 4998820175216774 270288418708194826 132506477763690978)) (.seq (.w4 284363554894587390 345864123663066790 159670148846127818 167130880686494258) (.seq (.w4 20621424479378526 120966678146652310 305339333360819906 354452417609797342) (.w4 163934377131058386 81137715571134201 18227164872645458 213062653386198)))))) (.seq (.seq (.seq (.seq (.w4 305615499993743362 26117247307546770 342350621261496382 91974656769723514) (.w4 169521996373107206 110831401498779330 165864196178649574 165581127675089510)) (.seq (.w4 340379867242369326 159530828725298386 23855796725387703 141797247939579782) (.w4 228068662687373342 258752415809607098 311808108191092030 236935030124382682))) (.seq (.seq (.w4 30049109524419034 242284974528724994 67629072692351586 89581075688917638) (.w4 164883358605313562 137751685217324998 240451203636986577 27803876913906402)) (.seq (.w4 139544743856901982 227934024217467362 119138022738954814 154463596223598518) (.seq (.w4 236936623419494698 113791312589951898 54679767726756130 142079526335481358) (.w4 308818296664953134 280568758046100670 164878835979584238 280600433466481774))))) (.seq (.seq (.seq (.w4 139543726019519121 137610986367683994 121671310562495901 195416878289589594) (.w4 164883470308411182 242284493494229582 154746256626881122 306319349542128802)) (.seq (.w4 118575596780067154 109995849892171142 311811801948294390 165867692172184026) (.w4 160799811179319954 71783986431498 165585049000682086 94788762282822818))) (.seq (.seq (.w4 54537445397169982 89581058508524038 164883358605313562 153336867408515014) (.w4 90323349210078318 116745103392968225 313643012711583270 125049138992322898)) (.seq (.w4 13724660445416782 218917307122254202 67631864508652418 72037343626534) (.seq (.w4 312796461944473102 256079683509887530 167271613994569670 167552689473262222) (.w4 154745900155079842 20621424479374462 24137220312305967 116745103135018894))))))) (.seq (.seq (.seq (.seq (.seq (.w4 310963202195923618 218636725573451902 115900789953989082 1059012383018062) (.w4 164910193537908878 501083108745341 338413527951806846 337136655538919258)) (.seq (.w4 82826827545220955 52989268666683286 54537445431777114 211182462046642766) (.w4 4999662087638094 264661182775234442 3166999676387330 159526572380979998))) (.seq (.seq (.w4 106579908873359822 307732252883094378 110408647832019819 308989244010173523) (.w4 492964537798598 21604040146101478 37371650997428302 82831693576865238)) (.seq (.w4 30048297904966894 54255961919393674 54537445433477918 307724199820069530) (.w4 2889454283723858 160374544950167130 264656939198645194 154744349543825786)))) (.seq (.seq (.seq (.w4 191654143221236298 152497570554519545 185140189602156783 297457720443076974) (.w4 155730843522765038 126174639512294242 140074314315665870 193867387107214626)) (.seq (.w4 168679036179125450 114528668161348222 83531975000657765 115056193319537694) (.w4 35122934978519422 114500183832068454 174588412929188614 176000129805258606))) (.seq (.seq (.w4 2890966239872482 108441148992984994 54255970407220746 183038494602888734) (.w4 121950779760774322 114072645787127006 30047606238022346 40041003027334002)) (.seq (.w4 142079526179243302 13309981243809122 136871057889886298 154745762710487626) (.seq (.w4 36557677377913971 335452568958474489 12596011650712934 52574336260833630) (.w4 36525658397544342 54398095219559066 54259114322757154 307728975823046174)))))) (.seq (.seq (.seq (.seq (.w4 193306309659787498 264661182727918030 111535376641229598 159526039977135282) (.w4 20621424343187598 41869422357151803 291124705467892074 3167450353173542)) (.seq (.w4 157705174378578298 287738329684444342 12604528570597390 165437774512456030) (.w4 9645909365461638 166851132191867974 308994200402461734 40049305273827386))) (.seq (.seq (.w4 30048495446986634 264656849131995278 28077225576047982 115902190123552562) (.w4 160375090316643406 161076088143449258 70722359629124782 67626083343599586)) (.seq (.w4 54679020399435054 308289713931224650 80919618986558 167832978900323518) (.seq (.w4 251436196961124494 28077535081340678 113648955879919414 160376267221701046) (.w4 152775201504825978 221916993801231658 88738523510022853 272124757876712135))))) (.seq (.seq (.seq (.w4 313214843112590374 192602652333248994 28084801921027190 3312405634945486) (.w4 79781452651818 56370026495279246 115484517372332678 154746767726419854)) (.seq (.w4 256072489603108030 275043910799790714 116745086045717282 111399641828135538) (.w4 161076862357278022 126456466801763014 58484460202040298 97180964486187654))) (.seq (.seq (.w4 244541026122400298 308857830903709698 238342460657303694 159529377141827350) (.w4 3312225271614542 20626058742796530 136872286462875810 318709561429823790)) (.seq (.w4 238377086726114526 308292286553851777 292244918707495498 28225676817931966) (.seq (.w4 275075284431339522 112523184717368370 166286412850074038 155590037310476530) (.w4 144940330 0 0 0))))))))
def a23 : List (Nat × Nat) := [(875,515045019805323649046351691804),(1133,10939277359),(1993,40213305075969528863672576818903597069),(977,1570587223775048306492598715486399195812365051651614332064818587336732),(1099,8892258425187779076113),(1494,7935041303837013515005054895419071393345420102235525776195588),(2266,42374274414509742233672676880742957190),(1300,3033266152961813362634020485335682646754312196),(20,2059877565970247799817127713685424215356996944234606051332),(1083,174245675893517253408704906429629916053515),(259,10466032869813338638874377229410316),(1185,118071279992976396749731604149116142317541739317804529667260104711),(972,4888570807739515926538091638390801),(1576,304927232540337506526859099662078804369413),(2225,653384684693006849675177346990729347047558),(2501,40047172057002113990503634341883682826),(1693,2854824818790656690486501311813316432622616710),(1105,58128882745674388200016276889538102585673081152369694445926362196619869429765)]
noncomputable def s24 := ReplayFast.carry4 6 s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s23,ReplayFast.get4 s23 0) p23).1 a23 = true := by
  simp only [s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : ReplayFast.Good4 f s23) : ReplayFast.Good4 f s24 := ReplayFast.splice4 h ok23

def p24 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 57212595796775237 223142034626220359 94789552500705898 314909611386275330) (.w4 159530691433931338 160797302942534878 91974914397774162 317999006152361562)) (.seq (.w4 54959640699151126 125615387458078586 35114018395594042 114779777862012114) (.w4 97182042523767110 13725712714501378 352058239484756354 155452572651555290))) (.seq (.seq (.w4 20622910494284910 160938212193670518 3312409929911466 290276620232265522) (.w4 228072279034240414 228631698517074478 113648934211092870 115197115439583694)) (.seq (.w4 16969138877143379 196965948281652550 228637445232728606 193303569576692894) (.w4 100137615688274222 54397657082693138 54818928982558214 152352667016962602)))) (.seq (.seq (.seq (.w4 111535320769827254 272263111697012191 270998578711954458 70375218938970) (.w4 24278112269960026 111540470393801986 166286412719918238 42151739021131870)) (.seq (.w4 290241897385365006 196965763853386502 160798479602751826 54679406949502122) (.w4 54818928982558222 313637351910613546 109990201991563978 311947982394557218))) (.seq (.seq (.w4 159529312594497478 290242846578381102 119556911147582214 126594232128964186) (.w4 126462153191001126 114072456647740890 159529312744705842 352059476555272654)) (.seq (.w4 13300524053731667 15270625468131019 12596007355745110 42152035463145058) (.seq (.w4 8243805456633766 3312409930039882 51967784665285406 47358557868458006) (.w4 42152035341902034 109423863314058646 311946388952517686 3310812191457866)))))) (.seq (.seq (.seq (.seq (.w4 160375236429161170 13300549637443526 50876625711176975 92121707751473518) (.w4 290310448179774518 231059111088429477 231024781219405881 112524559248723774)) (.seq (.w4 193303569571974302 136867308507173166 55242378365568530 313636201063319070) (.w4 142079388758510658 13300549823434986 76774676239194450 196121136943012526))) (.seq (.seq (.w4 223289459249973466 303650870269647222 172340044700523358 187260752453636902) (.w4 137434343111332582 52144848191428458 193306477267455222 84658510690587086)) (.seq (.w4 76212405898381958 71425974050686482 53974478294812686 61715070174955718) (.seq (.w4 89581067098720646 115203025215882778 80857854309665242 261992354665663486) (.w4 193306498738365094 108443146222637518 55242378365568530 54818928982558238))))) (.seq (.seq (.seq (.w4 163191643167760938 251154381433311802 29344683297669466 164457551328510638) (.w4 296011142232214738 273102292448773290 297590314656006146 70302535220134574)) (.seq (.w4 218498453436565594 139404788073833034 110834240379886214 74661338653590090) (.w4 86905804959975298 54679179359488714 142077864183137806 87365504022024426))) (.seq (.seq (.w4 12879032815912389 37931564443174210 311947999537857710 26389097548554298) (.w4 112521505611261642 154746767603469390 142077863899630762 159536687053349518)) (.seq (.w4 13300549623026126 29313520239319378 70299292519695026 307873106497699842) (.seq (.w4 115197102511821138 30048190378053971 348960898037124894 277608219948423234) (.w4 141233799782928722 109989686618030514 161781932895571190 112526581960737146))))))) (.seq (.seq (.seq (.seq (.seq (.w4 154746767603469470 136867308463526362 89581075688917638 88744377405081114) (.w4 160375236429161170 228111028254478278 138133872914927389 139260558829358198)) (.seq (.w4 191473664302317606 5981676116581498 216223830704270 12324668804497410) (.w4 42152035463145058 3307960292281470 307724182639675466 28081778361306178))) (.seq (.seq (.w4 159531022088208762 311497797877170410 232289150918658186 185846428309719262) (.w4 209069084741142494 314625447937123114 345725950246460694 126456823054008698)) (.seq (.w4 110834309091232894 84657776391295454 108440401682041478 63544674702788114) (.w4 95492033019448166 55241875870255234 313636200884012574 91976877222203854)))) (.seq (.seq (.seq (.w4 172201742460854966 160799540525474350 307724191229872626 352059476555271234) (.w4 313673399668511158 232289150894934877 316732292450682846 115900661290703030)) (.seq (.w4 54678681125325158 71568146066507278 115195315749980358 308853411386427866) (.w4 89584318625026846 55667348199900698 160379758977156610 343612147640207575))) (.seq (.seq (.w4 8233974160760014 159529677654662258 139436072488604282 79875613559300757) (.w4 316732292484761566 139403821846042806 110834309091232894 53974478348558990)) (.seq (.w4 54678681125325158 79026283773756942 88738501890082338 172201742460854966) (.seq (.w4 54960723099197998 142077864183137814 154746767732838634 273070167032660766) (.w4 287562245681781730 29908217588159414 315470550216182942 237956819833789718)))))) (.seq (.seq (.seq (.seq (.w4 256212848831824161 209069792208585082 316736978251877466 177544076136226070) (.w4 13300064164315446 160373750373483294 100137615780286942 54537445433477090)) (.seq (.w4 115195315749980826 312653237668219354 307724191229872626 308851942358323142) (.w4 110413282111328694 102388870268227451 79875613588784898 84375669830522018))) (.seq (.seq (.w4 316736978380590234 109431392570906806 139404130908569986 110834309091232894) (.w4 84658493650833886 108440401682041478 63544674702788114 95492033019448166)) (.seq (.w4 55241875870255234 312651038465525278 307868510957408810 54818928982561242) (.seq (.w4 152352667016962602 163647237081731510 183137365785646217 277605677189367106) (.w4 52145947523875894 163610888619754670 91981374053491410 228068606871013922))))) (.seq (.seq (.seq (.w4 193303569617325182 136870688645910830 220296315044301890 5002054211010758) (.w4 182466512560259094 282398529998094338 52988770587451662 166144073224225722)) (.seq (.w4 156430124323246714 216228299965447 287183630591664774 256212848831824906) (.w4 110835545969724814 36275493652992626 1485996711018841 8238561180188674))) (.seq (.seq (.w4 110413638562159730 257590207249711902 4575156072808450 33567508283331894) (.w4 36245321466446882 166281971807752630 36275493524144222 318844282713738237)) (.seq (.w4 174025639080299766 214638882391210 70744863212626 160798479823470930) (.seq (.w4 54679823788216950 142077864183137806 160374093899698410 42010142432861339) (.w4 165380238 0 0 0))))))))
def a24 : List (Nat × Nat) := [(2501,4888570807739515867981400676376586),(2217,23295425664690275237323971515360529353728110051372),(1166,18669249055454729748683),(86,1272650116866311262532696006667),(349,284383742040630672420975320876338878875462777782476832),(1690,694256119678074191402899370696998747652234),(630,212357467142127164251046725507008054927377),(1620,4888617849764974580123093986279441),(257,2497955714384383824781918059565251196516179979),(1830,6985322266212510912861723304696798001497737377173683088883403932464955403),(1261,5537489044399926565023090999549963)]
noncomputable def s25 := ReplayFast.carry4 6 s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s24,ReplayFast.get4 s24 0) p24).1 a24 = true := by
  simp only [s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : ReplayFast.Good4 f s24) : ReplayFast.Good4 f s25 := ReplayFast.splice4 h ok24

def p25 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 9086508138699997 154041860515102974 122093501358611610 110408660695845966) (.w4 270437033177816219 1301868041011242 136022832064433270 97179611519844358)) (.seq (.w4 239609819628640382 167689518411616054 10490975195304610 10916645256102178) (.w4 1477745779867818 110838634256072938 74661338659226186 110417950611539474))) (.seq (.seq (.w4 28081997414207430 352061787149107578 257659879272419122 315042454782543269) (.w4 12881725890822166 239613401737269614 167692898657050198 114350233794843298)) (.seq (.w4 1477745779876486 110834206144790762 166144086254486090 54255961768923770) (.w4 54679823591607254 55100412554708494 152352667016962602 36240309152059830)))) (.seq (.seq (.seq (.w4 160374545164474706 257624746397602094 108870177591828055 115757870813875606) (.w4 4580507629587646 297730158767834134 122231644686721282 257624746545057166)) (.seq (.w4 20621424435594246 114072641456248182 160379866304156274 54537445433478962) (.w4 152352667016962602 28084089069971222 318844075216437626 60737878330543126))) (.seq (.seq (.w4 164318987028727658 197106080312533758 65235079353405914 254772030163455074) (.w4 38636746280082486 65235388630106946 160373836406918978 38914995742510090)) (.seq (.w4 96654887062145722 140949309936573513 116745077365212234 38914995742510238) (.seq (.w4 112950069035502702 24561266774835938 319125551526907766 25265327786364014) (.w4 19210673710761134 297317738835027170 292664738904998842 156436257428802750)))))) (.seq (.seq (.seq (.seq (.w4 20621510334942402 114072641456248182 3312409930044018 108440818349974158) (.w4 54115426191738386 142077864183137790 13306652792656106 110550420270812258)) (.seq (.w4 22447640149819822 352059506615193866 212025180534178590 35262736045899802) (.w4 141233632289557690 97179371311924302 37226090246378322 160373750398652222))) (.seq (.seq (.w4 4996586865758686 267722078074504174 115057077988042006 244816157458637358) (.w4 318848775247695026 160376267219868658 54255961915724250 54537445433477918)) (.seq (.w4 89581092869311130 92262814613964314 116321524939660275 267756299557342398) (.w4 174032098533379318 140812051169739706 166145499298733042 54537445429677014)))) (.seq (.seq (.seq (.w4 307724165459281606 19882128474835650 222300444178973930 222334726700991662) (.w4 154744422551849665 152357829597137986 36246863395361206 352911123219538)) (.seq (.w4 222299542367044222 136877951312396666 21185180772827722 3312053472920138) (.w4 54537445425745714 307724199820069530 352059476555271234 116499010283966902))) (.seq (.seq (.w4 235244745509504985 139121805470533918 115480630503613002 251151616650052642) (.w4 211125583413610 110834240284197434 54678681100030414 142077864183137806)) (.seq (.w4 251184636116144362 29348054868758377 216528188611692870 139128634514283310) (.seq (.w4 307867552915595722 114778862784816034 42010503458390366 182891898885182118) (.w4 358627730201570 110553980907750014 154746767603469438 3312405634945498))))))) (.seq (.seq (.seq (.seq (.seq (.w4 108442411782840974 54960723000231442 142077864183137814 228069968553119978) (.w4 30048559730328350 52710476943164498 63124214608233282 216243178885809850)) (.seq (.w4 73823837127773978 307872797115487006 160938225040302666 137010451080612926) (.w4 60730383475380686 91692443125090150 57247479555230818 116745189032531405))) (.seq (.seq (.w4 140669935255624190 82122070647180350 137015772582317938 191474377413563038) (.w4 27655833540305030 110834240370704526 160375090477466186 67626641762353246)) (.seq (.w4 54537445398612950 53974478265714446 307724191229872626 352059476555271234) (.w4 13300549707960758 296570179398339682 70740405716138 20618898902418438)))) (.seq (.seq (.seq (.w4 352059476550418526 270994773589918727 271033470983017078 260720000594808301) (.w4 73395534449284374 125608227709461254 243836986478765298 308856280251172322)) (.seq (.w4 42018474765001634 126601366109622962 25122644798151894 154746767603469470) (.w4 3310812197229018 81278178154717838 95492050199841802 110417950612063778))) (.seq (.seq (.w4 33566314168913862 97217385904937126 29351520892294441 334043896846818278) (.w4 92255951502222615 42154741396606474 222018466828718770 52991522477019574)) (.seq (.w4 175855355334302706 634381733010646 182888965284364294 4436879600980658) (.seq (.w4 35396666169426050 70400961086294 20621424435595978 110408660701222262) (.w4 352059476712820678 13867365068901850 159527049211610042 119524278861896018)))))) (.seq (.seq (.seq (.seq (.w4 114773167775753526 216527918226017302 125612071974018326 97182699626365730) (.w4 222017195381949370 108441149125493766 54678200063690722 311250346494592542)) (.seq (.w4 352059476525780934 160797491847302962 110835640531096014 119666944807212406) (.w4 313783926412221554 124908358586933950 252734423616130558 261006397428924557))) (.seq (.seq (.w4 81283611283231030 256081251059303954 13863667085021130 20621424479379794) (.w4 28218714776999286 324866033799074426 260997743026570678 54537445408185358)) (.seq (.w4 110835108087800362 126002949140714106 110835434411336518 152774883909472503) (.seq (.w4 284048099136967290 169950209080757458 33428999743933978 313040021738164470) (.w4 318425153904249566 127019236212284138 222016924903476702 115478612002906971))))) (.seq (.seq (.seq (.w4 155167421267649238 76498256489321082 323345738970106066 261283001982586090) (.w4 312655264682548498 263675333117545510 125476969391790574 313918775382052366)) (.seq (.w4 85782232945465334 106611956780698470 54115224328667138 54255974953322002) (.w4 307722589206676990 33429489386331246 28500207124418874 152773955973874054))) (.seq (.seq (.w4 166422181178185894 154746767603470774 28218714776998350 97892476258190106) (.w4 111825540353561606 242420325844194154 319970019317062946 170366112048814246)) (.seq (.w4 273917736025264862 312939381095206078 5136920472657186 242420747020992654) (.seq (.w4 155167807667641462 126174974507028010 20622910415766298 28257945046685046) (.w4 79918711512825 294923874381270986 20621424435593610 294955326660874550))))))))
def a25 : List (Nat × Nat) := [(10,85406103545511488089428772635933769739),(1830,5687037155681393697020629169538027265572552830),(463,3359532557655554562955987002812125057543982448933652742268),(1579,2576061632930090537069340052791307),(406,4639115823857881557321512645402256967027785760),(1925,10425430912404967372037336894414859),(2373,17678427440189670029195397655590685815906219515625635418546182),(1139,596749366179140120603198324753),(2262,22107899782123661097896482602812499591707605843996),(1533,1089981621614534733),(1722,23295381063195889538708129393906023789630771568654),(200,4888570793531206384104598642343953),(2095,497700860867432426200273117201)]
noncomputable def s26 := ReplayFast.carry4 6 s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s25,ReplayFast.get4 s25 0) p25).1 a25 = true := by
  simp only [s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : ReplayFast.Good4 f s25) : ReplayFast.Good4 f s26 := ReplayFast.splice4 h ok25

def p26 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.w4 127270875171594429 110025094299591662 346153840805352265 170368019059772634) (.w4 19641536276665070 114779781907809722 218749899000844598 119841813424574998)) (.seq (.w4 111816349070460230 109987895717334566 168823273897528370 96478604399412666) (.seq (.w4 256080396310219398 54545773529204242 170372305570303166 155027070193701598) (.w4 30047606236190886 242424217382879234 154746767701778622 159530678490956362)))) (.seq (.seq (.w4 177654255994211538 93527442121230170 56507770225887878 119841551273108346) (.w4 111816348975440586 73543783881706686 115478062240700502 5002956297145422)) (.seq (.w4 242424217382879234 154746767701778622 159530678490956362 142218734833933431) (.seq (.w4 155170904486126274 159529793605406226 160375090477466186 352446207591202) (.w4 42010666440135474 154886676405493178 280881921328487534 271272524711265185))))) (.seq (.seq (.seq (.w4 19633491658604562 154882887998837554 155170895634436042 22694447466091130) (.w4 46092002278968458 193022958028522774 126454242007260198 22871231523526802)) (.seq (.w4 496414473912926 39759549802414098 126312632401862058 190632267542635394) (.seq (.w4 260997816243126662 35396893730612218 85075843927704406 119559749845975042) (.w4 324612685536633874 311250346445964170 324758641476177422 215825274294836334)))) (.seq (.seq (.w4 155167807667635126 193303569571975606 166141466293768494 126171259397280374) (.seq (.w4 115057601897599291 119698520430678834 111816357565244250 126171259268563530) (.w4 110418135403139818 160375103299719606 29309869510563190 115765627393871094))) (.seq (.w4 4437914715357730 113648955712545606 28218495731174622 124904622002082422) (.seq (.w4 30047606328199806 155166927332638722 126176026805342510 126840669654549038) (.w4 29908307666476066 113654286003667778 287213532061962870 13584820657658897)))))) (.seq (.seq (.seq (.seq (.w4 125752822349897698 172906568214580342 167976967833328838 84654198424404922) (.w4 273665714701928710 96760525840909142 312939381274247170 112524271345017114)) (.seq (.w4 3308192136498334 54116804983721438 126176026836017442 160375090441948670) (.seq (.w4 277184074719333323 318422220382212982 278174421149352322 112527638776061670) (.w4 94505324517196362 126035289445565954 173640174335988343 173603344768631081)))) (.seq (.seq (.w4 112242843627234134 182893642807452550 33003965525465254 213586654986798) (.seq (.w4 156438069921775926 114773086053667174 313783621511875530 54118638908939374) (.w4 159529411341656354 166422941301146186 169944329090039902 160375090441948670))) (.seq (.w4 116743325237939679 215263260512161302 222016272107373538 54121997690282842) (.seq (.w4 111816357565239618 317578482834541758 157697638041326422 170367933123333330) (.w4 166422181056417278 159526804309217906 160375090477466186 317577666759131939))))) (.seq (.seq (.seq (.w4 152665087272361314 317719576665194833 12315129549361970 313777733088903174) (.w4 317578482776739026 3169975879537274 136451735922840187 641060679254210)) (.seq (.w4 72552359383208254 55247901661399838 153339074924054018 55103041224249610) (.seq (.w4 4577470968169982 313783621532194130 115200306482193086 170366112048811134) (.w4 138275623843336926 196402633213280870 3176882082218838 13304350696610542)))) (.seq (.seq (.w4 20622764540625694 241435995751027126 156429969570864622 166994103063223202) (.seq (.w4 31737890890389622 775540109017282 20055708418637842 113407046040879662) (.w4 182896275314376841 110834206144662678 196399824303095950 30048349286897278))) (.seq (.w4 113645618797674498 113681563084194170 136448463309053641 337136655517551742) (.seq (.w4 13300549498503754 100141488837991150 239044846686111250 112099705201297402) (.w4 96795160565322486 0 0 0)))))))
def a26 : List (Nat × Nat) := [(1995,27203745873704061929644046),(122,34229791307383459867684463987768016908),(1233,333777198703052568342584363450574533344386823567687738),(200,596749364444727333013348925457),(1084,33400139322733908655714736034803752965),(1182,22107453710051587214402003515288917500090449534980),(1373,22016377526558129634484940153881407099941131902993),(1723,694302555848945708083990262872825358649097241511367070083195043192836),(687,40047760236986170909238639152424304684)]
noncomputable def s27 := ReplayFast.carry4 6 s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s26,ReplayFast.get4 s26 0) p26).1 a26 = true := by
  simp only [s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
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
  let v : Nat := (if page < 46 then (if page < 23 then (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0x2808500ca01140128004ffc9ff13fd27f84fec9fd13f927f04fdc9fb13f527e84fcc9f913f127e04fbc9f713ed27d84fac9f513e927d04f9c85090591f4a3cd877d0a87150829f453a0a7214e029a052e0a0e0e461ac8353867c0884106c1e4030005f40b2c137823503ee062c0af0139025a017400b0014 else 0x2888510ca211441288050fca1f143d287850eca1d1439287050dca1b1435286850cca191431286050bca17142d285850aca1514292850509ca1314252848508ca1114212840507ca0f141d2838506ca0d14192830505ca0b14152828504ca0914112820503ca07140d2818502ca0514092810501ca031405) else (if page < 3 then 0x2908520ca411481290051fca3f147d28f851eca3d147928f051dca3b147528e851cca39147128e051bca37146d28d851aca35146928d0519ca33146528c8518ca31146128c0517ca2f145d28b8516ca2d145928b0515ca2b145528a8514ca29145128a0513ca27144d2898512ca2514492890511ca231445 else (if page < 4 then 0x2988530ca6114c1298052fca5f14bd297852eca5d14b9297052dca5b14b5296852cca5914b1296052bca5714ad295852aca5514a92950529ca5314a52948528ca5114a12940527ca4f149d2938526ca4d14992930525ca4b14952928524ca4914912920523ca47148d2918522ca4514892910521ca431485 else 0x2a08540ca8115012a0053fca7f14fd29f853eca7d14f929f053dca7b14f529e853cca7914f129e053bca7714ed29d853aca7514e929d0539ca7314e529c8538ca7114e129c0537ca6f14dd29b8536ca6d14d929b0535ca6b14d529a8534ca6914d129a0533ca6714cd2998532ca6514c92990531ca6314c5))) else (if page < 8 then (if page < 6 then 0x2a8a5510aa195422a825500a9f953d2a7854eca9d15392a7054dca9b15352a6854cca9915312a6054bca97152d2a5854aca9515292a50549ca9315252a48548ca9115212a40547ca8f151d2a38546ca8d15192a30545ca8b15152a28544ca8915112a20543ca87150d2a18542ca8515092a10541ca831505 else (if page < 7 then 0x2b0a5610ac195822b025600abf957e2afa55f0abd957a2af255e0abb95762aea55d0ab995722ae255c0ab7956e2ada55b0ab5956a2ad255a0ab395662aca5590ab195622ac25580aaf955e2aba5570aad955a2ab25560aab95562aaa5550aa995522aa25540aa7954e2a9a5530aa5954a2a925520aa39546 else 0x2b8a5710ae195c22b825700adf95be2b7a56f0add95ba2b7256e0adb95b62b6a56d0ad995b22b6256c0ad795ae2b5a56b0ad595aa2b5256a0ad395a62b4a5690ad195a22b425680acf959e2b3a5670acd959a2b325660acb95962b2a5650ac995922b225640ac7958e2b1a5630ac5958a2b125620ac39586)) else (if page < 9 then 0x2c0a5810b0196022c025800aff95fe2bfa57f0afd95fa2bf257e0afb95f62bea57d0af995f22be257c0af795ee2bda57b0af595ea2bd257a0af395e62bca5790af195e22bc25780aef95de2bba5770aed95da2bb25760aeb95d62baa5750ae995d22ba25740ae795ce2b9a5730ae595ca2b925720ae395c6 else (if page < 10 then 0x2c8a5910b2196422c825900b1f963e2c7a58f0b1d963a2c7258e0b1b96362c6a58d0b1996322c6258c0b17962e2c5a58b0b15962a2c5258a0b1396262c4a5890b1196222c425880b0f961e2c3a5870b0d961a2c325860b0b96162c2a5850b0996122c225840b07960e2c1a5830b05960a2c125820b039606 else 0x2d0a5a10b4196822d025a00b3f967e2cfa59f0b3d967a2cf259e0b3b96762cea59d0b3996722ce259c0b37966e2cda59b0b35966a2cd259a0b3396662cca5990b3196622cc25980b2f965e2cba5970b2d965a2cb25960b2b96562caa5950b2996522ca25940b27964e2c9a5930b25964a2c925920b239646)))) else (if page < 17 then (if page < 14 then (if page < 12 then 0x2d8a5b10b6196c22d825b00b5f96be2d7a5af0b5d96ba2d725ae0b5b96b62d6a5ad0b5996b22d625ac0b5796ae2d5a5ab0b5596aa2d525aa0b5396a62d4a5a90b5196a22d425a80b4f969e2d3a5a70b4d969a2d325a60b4b96962d2a5a50b4996922d225a40b47968e2d1a5a30b45968a2d125a20b439686 else (if page < 13 then 0x2e0c5c14b8217032e045c04b8016ff2dfc5bf0b7d96fa2df25be0b7b96f62dea5bd0b7996f22de25bc0b7796ee2dda5bb0b7596ea2dd25ba0b7396e62dca5b90b7196e22dc25b80b6f96de2dba5b70b6d96da2db25b60b6b96d62daa5b50b6996d22da25b40b6796ce2d9a5b30b6596ca2d925b20b6396c6 else 0x2e8c5d14ba217432e845d04ba0173f2e7c5cf4b9e173b2e745ce4b9c17372e6c5cd4b9a17332e645cc4b98172f2e5c5cb4b96172b2e545ca4b9417272e4c5c94b9217232e445c84b90171f2e3c5c74b8e171b2e345c64b8c17172e2c5c54b8a17132e245c44b88170f2e1c5c34b86170b2e145c24b841707)) else (if page < 15 then 0x2f0c5e14bc217832f045e04bc0177f2efc5df4bbe177b2ef45de4bbc17772eec5dd4bba17732ee45dc4bb8176f2edc5db4bb6176b2ed45da4bb417672ecc5d94bb217632ec45d84bb0175f2ebc5d74bae175b2eb45d64bac17572eac5d54baa17532ea45d44ba8174f2e9c5d34ba6174b2e945d24ba41747 else (if page < 16 then 0x2f8c5f14be217c32f845f04be017bf2f7c5ef4bde17bb2f745ee4bdc17b72f6c5ed4bda17b32f645ec4bd817af2f5c5eb4bd617ab2f545ea4bd417a72f4c5e94bd217a32f445e84bd0179f2f3c5e74bce179b2f345e64bcc17972f2c5e54bca17932f245e44bc8178f2f1c5e34bc6178b2f145e24bc41787 else 0x300c6014c02180330046004c0017ff2ffc5ff4bfe17fb2ff45fe4bfc17f72fec5fd4bfa17f32fe45fc4bf817ef2fdc5fb4bf617eb2fd45fa4bf417e72fcc5f94bf217e32fc45f84bf017df2fbc5f74bee17db2fb45f64bec17d72fac5f54bea17d32fa45f44be817cf2f9c5f34be617cb2f945f24be417c7))) else (if page < 20 then (if page < 18 then 0x3098612cc251848308e6118c22984430866108c209840307c60f4c1e183b307460e4c1c1837306c60d4c1a1833306460c4c18182f305c60b4c16182b305260a0c139826304a608cc1118213040607cc0e981c30366068c0c9818302c6054c0a181330246044c08180f301c6034c06180b30146024c041807 else (if page < 19 then 0x31246244c48188f311c6234c46188b31146224c441887310c6210c41988231026200c3f187d30f861ecc3d187830ee61d8c3a987430e661c8c38986f30dc61b4c36186a30d261a0c33986630ca6190c31986230c26180c2f985e30ba6170c2d985a30b26160c2b985630aa614cc29185130a0613cc27184d else 0x31ae6358c6a98d431a66348c6898d0319e6338c6698cb31946320c6398c6318a6310c6198c231826300c5f18bd317862ecc5d18b9317062dcc5b18b5316862c8c5898b0315e62b8c5698ac315662a8c5498a7314c6294c5218a331446284c50189f313c6274c4e189b31346264c4c1897312c6254c4a1893)) else (if page < 21 then 0x322e6458c8a991432266448c889910321e6438c86990c32166428c849908320e6418c82990432066408c80990031fe63f8c7e98fc31f663e8c7c98f831ee63d8c7a98f431e663c8c7898f031de63b8c7698ec31d663a8c7498e831ce6398c7298e431c66388c7098e031be6378c6e98dc31b66368c6c98d8 else (if page < 22 then 0x32b26560cab995632aa6550ca9995232a26540ca7994e329a6530ca5994a32926520ca39946328a650cca11941328064fcc9f193c327664e8c9c9938326e64d8c9a9934326664c8c989930325e64b8c96992c325664a8c949928324e6498c92992432466488c909920323e6478c8e991c32366468c8c9918 else 0x33326660ccb9996332a6650cc9999233226640cc7998e331a6630cc5998a33126620cc39986330a6610cc1998233026600cbf997e32fa65f0cbd997a32f265e0cbb997632ea65d0cb9997232e265c0cb7996e32da65b0cb5996a32d265a0cb3996632ca6590cb1996232c26580caf995e32ba6570cad995a))))) else (if page < 34 then (if page < 28 then (if page < 25 then (if page < 24 then 0x33b26760ceb99d633aa6750ce999d233a26740ce799ce339a6730ce599ca33926720ce399c6338a6710ce199c233826700cdf99be337a66f0cdd99ba337266e0cdb99b6336a66d0cd999b2336266c0cd799ae335a66b0cd599aa335266a0cd399a6334a6690cd199a233426680ccf999e333a6670ccd999a else 0x34326860d0b9a16342a6850d099a1234226840d079a0e341a6830d059a0a34126820d039a06340a6810d019a0234026800cff99fe33fa67f0cfd99fa33f267e0cfb99f633ea67d0cf999f233e267c0cf799ee33da67b0cf599ea33d267a0cf399e633ca6790cf199e233c26780cef99de33ba6770ced99da) else (if page < 26 then 0x34b26960d2b9a5634aa6950d299a5234a26940d279a4e349a6930d259a4a34926920d239a46348a6910d219a4234826900d1f9a3e347a68f0d1d9a3a347268e0d1b9a36346a68d0d199a32346268c0d179a2e345a68b0d159a2a345268a0d139a26344a6890d119a2234426880d0f9a1e343a6870d0d9a1a else (if page < 27 then 0x35326a60d4b9a96352a6a50d499a9235226a40d479a8e351a6a30d459a8a35126a20d439a86350a6a10d419a8235026a00d3f9a7e34fa69f0d3d9a7a34f269e0d3b9a7634ea69d0d399a7234e269c0d379a6e34da69b0d359a6a34d269a0d339a6634ca6990d319a6234c26980d2f9a5e34ba6970d2d9a5a else 0x35b26b60d6b9ad635aa6b50d699ad235a26b40d679ace359a6b30d659aca35926b20d639ac6358a6b10d619ac235826b00d5f9abe357a6af0d5d9aba35726ae0d5b9ab6356a6ad0d599ab235626ac0d579aae355a6ab0d559aaa35526aa0d539aa6354a6a90d519aa235426a80d4f9a9e353a6a70d4d9a9a))) else (if page < 31 then (if page < 29 then 0x36326c60d8b9b16362a6c50d899b1236226c40d879b0e361a6c30d859b0a36126c20d839b06360a6c10d819b0236026c00d7f9afe35fa6bf0d7d9afa35f26be0d7b9af635ea6bd0d799af235e26bc0d779aee35da6bb0d759aea35d26ba0d739ae635ca6b90d719ae235c26b80d6f9ade35ba6b70d6d9ada else (if page < 30 then 0x36b26d60dab9b5636aa6d50da99b5236a26d40da79b4e369a6d30da59b4a36926d20da39b46368a6d10da19b4236826d00d9f9b3e367a6cf0d9d9b3a36726ce0d9b9b36366a6cd0d999b3236626cc0d979b2e365a6cb0d959b2a36526ca0d939b26364a6c90d919b2236426c80d8f9b1e363a6c70d8d9b1a else 0x37326e60dcb9b96372a6e50dc99b9237226e40dc79b8e371a6e30dc59b8a37126e20dc39b86370a6e10dc19b8237026e00dbf9b7e36fa6df0dbd9b7a36f26de0dbb9b7636ea6dd0db99b7236e26dc0db79b6e36da6db0db59b6a36d26da0db39b6636ca6d90db19b6236c26d80daf9b5e36ba6d70dad9b5a)) else (if page < 32 then 0x37b26f60deb9bd637aa6f50de99bd237a26f40de79bce379a6f30de59bca37926f20de39bc6378a6f10de19bc237826f00ddf9bbe377a6ef0ddd9bba37726ee0ddb9bb6376a6ed0dd99bb237626ec0dd79bae375a6eb0dd59baa37526ea0dd39ba6374a6e90dd19ba237426e80dcf9b9e373a6e70dcd9b9a else (if page < 33 then 0x38327060e0b9c16382a7050e099c1238227040e079c0e381a7030e059c0a38127020e039c06380a7010e019c0238027000dff9bfe37fa6ff0dfd9bfa37f26fe0dfb9bf637ea6fd0df99bf237e26fc0df79bee37da6fb0df59bea37d26fa0df39be637ca6f90df19be237c26f80def9bde37ba6f70ded9bda else 0x38b27160e2b9c5638aa7150e299c5238a27140e279c4e389a7130e259c4a38927120e239c46388a7110e219c4238827100e1f9c3e387a70f0e1d9c3a387270e0e1b9c36386a70d0e199c32386270c0e179c2e385a70b0e159c2a385270a0e139c26384a7090e119c2238427080e0f9c1e383a7070e0d9c1a)))) else (if page < 40 then (if page < 37 then (if page < 35 then 0x39347264e4c1c97392c7254e4a1c9339247244e481c8f391c7234e461c8b39147224e441c87390c7214e421c8339047204e401c7f38fc71f4e3e1c7b38f471e4e3c1c7738ec71d4e3a1c7338e471c4e381c6e38da71b0e359c6a38d271a0e339c6638ca7190e319c6238c27180e2f9c5e38ba7170e2d9c5a else (if page < 36 then 0x39b67368e6c9cd839ae7358e6a9cd439a67348e689cd0399e7338e669ccc39967328e649cc8398e7318e629cc439867304e601cbf397c72f4e5e1cbb397472e4e5c1cb7396c72d4e5a1cb3396472c4e581caf395c72b4e561cab395472a4e541ca7394c7294e521ca339447284e501c9f393c7274e4e1c9b else 0x3a367468e8c9d183a2e7458e8a9d143a267448e889d103a1e7438e869d0c3a167428e849d083a0e7418e829d043a067408e809d0039fe73f8e7e9cfc39f673e8e7c9cf839ee73d8e7a9cf439e673c8e789cf039de73b8e769cec39d673a8e749ce839ce7398e729ce439c67388e709ce039be7378e6e9cdc)) else (if page < 38 then 0x3ab67568eac9d583aae7558eaa9d543aa67548ea89d503a9e7538ea69d4c3a967528ea49d483a8e7518ea29d443a867508ea09d403a7e74f8e9e9d3c3a7674e8e9c9d383a6e74d8e9a9d343a6674c8e989d303a5e74b8e969d2c3a5674a8e949d283a4e7498e929d243a467488e909d203a3e7478e8e9d1c else (if page < 39 then 0x3b367668ecc9d983b2e7658eca9d943b267648ec89d903b1e7638ec69d8c3b167628ec49d883b0e7618ec29d843b067608ec09d803afe75f8ebe9d7c3af675e8ebc9d783aee75d8eba9d743ae675c8eb89d703ade75b8eb69d6c3ad675a8eb49d683ace7598eb29d643ac67588eb09d603abe7578eae9d5c else 0x3bb8776ceed1dd93bb0775ceeb1dd53ba8774cee91dd13ba0773cee71dcd3b98772cee51dc93b90771cee31dc53b88770cee11dc13b8076fcedf1dbd3b7876ecedd1db93b7076d8eda9db43b6676c8ed89db03b5e76b8ed69dac3b5676a8ed49da83b4e7698ed29da43b467688ed09da03b3e7678ece9d9c))) else (if page < 43 then (if page < 41 then 0x3c38786cf0d1e193c30785cf0b1e153c28784cf091e113c20783cf071e0d3c18782cf051e093c10781cf031e053c08780cf011e013c0077fceff1dfd3bf877ecefd1df93bf077dcefb1df53be877ccef91df13be077bcef71ded3bd877acef51de93bd0779cef31de53bc8778cef11de13bc0777ceef1ddd else (if page < 42 then 0x3cb8796cf2d1e593cb0795cf2b1e553ca8794cf291e513ca0793cf271e4d3c98792cf251e493c90791cf231e453c88790cf211e413c8078fcf1f1e3d3c7878ecf1d1e393c7078dcf1b1e353c6878ccf191e313c6078bcf171e2d3c5878acf151e293c50789cf131e253c48788cf111e213c40787cf0f1e1d else 0x3d387a6cf4d1e993d307a5cf4b1e953d287a4cf491e913d207a3cf471e8d3d187a2cf451e893d107a1cf431e853d087a0cf411e813d0079fcf3f1e7d3cf879ecf3d1e793cf079dcf3b1e753ce879ccf391e713ce079bcf371e6d3cd879acf351e693cd0799cf331e653cc8798cf311e613cc0797cf2f1e5d)) else (if page < 44 then 0x3dbc7b74f6e1edb3db47b64f6c1ed73dac7b54f6a1ed33da47b44f681ecf3d9c7b34f661ecb3d947b24f641ec73d8c7b14f621ec33d847b04f601ebf3d7c7af4f5e1ebb3d747ae4f5c1eb73d6c7ad4f599eb23d627ac0f579eae3d5a7ab0f559eaa3d527aa0f539ea63d487a8cf511ea13d407a7cf4f1e9d else (if page < 45 then 0x3e3e7c78f8e9f1c3e367c68f8c9f183e2e7c58f8a1f133e247c44f881f0f3e1c7c34f861f0b3e147c24f841f073e0c7c14f821f033e047c04f801eff3dfc7bf4f7e1efb3df47be4f7c1ef73dec7bd4f7a1ef33de47bc4f781eef3ddc7bb4f761eeb3dd47ba4f741ee73dcc7b94f721ee33dc47b84f701edf else 0x3ebe7d78fae9f5c3eb67d68fac9f583eae7d58faa9f543ea67d48fa89f503e9e7d38fa69f4c3e967d28fa49f483e8e7d18fa29f443e867d08fa09f403e7e7cf8f9e9f3c3e767ce8f9c9f383e6e7cd8f9a9f343e667cc8f989f303e5e7cb8f969f2c3e567ca8f949f283e4e7c98f929f243e467c88f909f20)))))) else (if page < 69 then (if page < 57 then (if page < 51 then (if page < 48 then (if page < 47 then 0x3f3e7e78fce9f9c3f367e68fcc9f983f2e7e58fca9f943f267e48fc89f903f1e7e38fc69f8c3f167e28fc49f883f0e7e18fc29f843f067e08fc09f803efe7df8fbe9f7c3ef67de8fbc9f783eee7dd8fba9f743ee67dc8fb89f703ede7db8fb69f6c3ed67da8fb49f683ece7d98fb29f643ec67d88fb09f60 else 0x3fbe7f78fee9fdc3fb67f68fec9fd83fae7f58fea9fd43fa67f48fe89fd03f9e7f38fe69fcc3f967f28fe49fc83f8e7f18fe29fc43f867f08fe09fc03f7e7ef8fde9fbc3f767ee8fdc9fb83f6e7ed8fda9fb43f667ec8fd89fb03f5e7eb8fd69fac3f567ea8fd49fa83f4e7e98fd29fa43f467e88fd09fa0) else (if page < 49 then 0x4040807d00f201d4038806d00d2018402e805900aa01440268049008a010401e8039006a00c40168029004a008400e8019002a00440068009000a0003ffe7ff8ffe9ffc3ff67fe8ffc9ff83fee7fd8ffa9ff43fe67fc8ff89ff03fde7fb8ff69fec3fd67fa8ff49fe83fce7f98ff29fe43fc67f88ff09fe0 else (if page < 50 then 0x40c2818102fa05e40ba817102da05a40b2816102ba05640aa8151029a05240a28141027a04e409a8131025a04a40928121023a046408a8111021a0424082810101fa03e407a80f101da03a407280e101ba036406a80d1019a032406280bd017202d405880ad01520294050809d01320254048808d0112021 else 0x4148828d05120a14140827d04f209d4138826d04d20994130825d04b20954128824d04920914120823d047208d4118822d04520894110821d04320854108820d0412081410081fd03f207d40f881ed03d207940f081dd03b207540e481c5038206e40da81b1035a06a40d281a1033a06640ca8191031a062))) else (if page < 54 then (if page < 52 then 0x41cc839507220e341c4838507020df41bc837506e20db41b4836506c20d741aa8351069a0d241a28341067a0ce419a8331065a0ca41928321063a0c6418a8311061a0c24182830105fa0bd417882ed05d20b9417082dd05b20b5416882cd05920b1416082bd05720ad415882ad05520a94150829d05320a5 else (if page < 53 then 0x424c8495092212342448485090211f423c847508e211b4234846508c2117422c845508a211342248445088210f421c8435086210b421484250842107420c841508221034204840508020ff41fc83f507e20fb41f483e507c20f741ec83d507a20f341e483c507820ef41dc83b507620eb41d483a507420e7 else 0x42cc85950b2216342c485850b0215f42bc85750ae215b42b485650ac215742ac85550aa215342a485450a8214f429c85350a6214b429485250a42147428c85150a22143428485050a0213f427c84f509e213b427484e509c2137426c84d509a2133426484c5098212f425c84b5096212b425484a50942127)) else (if page < 55 then 0x434c86950d221a3434486850d0219f433c86750ce219b433486650cc2197432c86550ca2193432486450c8218f431c86350c6218b431486250c42187430c86150c22183430486050c0217f42fc85f50be217b42f485e50bc217742ec85d50ba217342e485c50b8216f42dc85b50b6216b42d485a50b42167 else (if page < 56 then 0x43cc87950f221e343c487850f021df43bc87750ee21db43b487650ec21d743ac87550ea21d343a487450e821cf439c87350e621cb439487250e421c7438c87150e221c3438487050e021bf437c86f50de21bb437486e50dc21b7436c86d50da21b3436486c50d821af435c86b50d621ab435486a50d421a7 else 0x444e8899112a22444468889110a220443e887910ea21c4436886910ca218442e885910aa21444268849108a210441e8839106a20c44168829104a208440e8819102a2044406880510021ff43fc87f50fe21fb43f487e50fc21f743ec87d50fa21f343e487c50f821ef43dc87b50f621eb43d487a50f421e7)))) else (if page < 63 then (if page < 60 then (if page < 58 then 0x44ce8999132a26444c68989130a26044be897912ea25c44b6896912ca25844ae895912aa25444a68949128a250449e8939126a24c44968929124a248448e8919122a24444868909120a240447e88f911ea23c447688e911ca238446e88d911aa234446688c9118a230445e88b9116a22c445688a9114a228 else (if page < 59 then 0x454e8a99152a2a445468a89150a2a0453e8a7914ea29c45368a6914ca298452e8a5914aa29445268a49148a290451e8a39146a28c45168a29144a288450e8a19142a28445068a09140a28044fe89f913ea27c44f689e913ca27844ee89d913aa27444e689c9138a27044de89b9136a26c44d689a9134a268 else 0x45ce8b99172a2e445c68b89170a2e045be8b7916ea2dc45b68b6916ca2d845ae8b5916aa2d445a68b49168a2d0459e8b39166a2cc45968b29164a2c8458e8b19162a2c445868b09160a2c0457e8af915ea2bc45768ae915ca2b8456e8ad915aa2b445668ac9158a2b0455e8ab9156a2ac45568aa9154a2a8)) else (if page < 61 then 0x464e8c99192a32446468c89190a320463e8c7918ea31c46368c6918ca318462e8c5918aa31446268c49188a310461e8c39186a30c46168c29184a308460e8c19182a30446068c09180a30045fe8bf917ea2fc45f68be917ca2f845ee8bd917aa2f445e68bc9178a2f045de8bb9176a2ec45d68ba9174a2e8 else (if page < 62 then 0x46ce8d991b2a36446c68d891b0a36046be8d791aea35c46b68d691aca35846ae8d591aaa35446a68d491a8a350469e8d391a6a34c46968d291a4a348468e8d191a2a34446868d091a0a340467e8cf919ea33c46768ce919ca338466e8cd919aa33446668cc9198a330465e8cb9196a32c46568ca9194a328 else 0x474e8e991d2a3a447468e891d0a3a0473e8e791cea39c47368e691cca398472e8e591caa39447268e491c8a390471e8e391c6a38c47168e291c4a388470e8e191c2a38447068e091c0a38046fe8df91bea37c46f68de91bca37846ee8dd91baa37446e68dc91b8a37046de8db91b6a36c46d68da91b4a368))) else (if page < 66 then (if page < 64 then 0x47ce8f991f2a3e447c68f891f0a3e047be8f791eea3dc47b68f691eca3d847ae8f591eaa3d447a68f491e8a3d0479e8f391e6a3cc47968f291e4a3c8478e8f191e2a3c447868f091e0a3c0477e8ef91dea3bc47768ee91dca3b8476e8ed91daa3b447668ec91d8a3b0475e8eb91d6a3ac47568ea91d4a3a8 else (if page < 65 then 0x485290a1213a426484a909121124214840907d20f241d4838906d20d24194830905d20b24154828904d20924114820903d207240d4818902d20524094810901d20324054808900d201240148008ffd1ff23fd47f88fed1fca3f847ee8fd91faa3f447e68fc91f8a3f047de8fb91f6a3ec47d68fa91f4a3e8 else 0x48d491a5234246748cc9191231a46248c2918122fa45e48ba917122da45a48b2916122ba45648aa9151229a45248a29141227a44e489a9131225a44a48929121223a446488a9111221a4424882910121fa43e487a90f121da43a487290e121ba436486a90d1219a432486290c1217a42e485a90b1215a42a)) else (if page < 67 then 0x495892ad25524a94950929d25324a54948928d25124a14940927d24f249d4938926d24d24994930925d24b24954928924d24924914920923d247248d4918922d244a488490e9219242248349049205240247f48fc91f523e247b48f491e523c247748ec91d523a247348e491c5238246f48dc91b5236246b else (if page < 68 then 0x49d893ad27524e949d0939d27324e549c8938d27124e149c0937d26f24dd49b8936d26d24d949b0935d26b24d549a8934d26924d149a0933d26724cd4998932d26524c94990931d26324c54988930d26124c1498092fd25f24bd497892ed25d24b9497092dd25b24b5496892cd25924b1496092bd25724ad else 0x4a5e94b9296a52b4a5494a529425274a4c949529225224a42948128fa51e4a3a947128da51a4a32946128ba5164a2a9451289a5124a229441287a50e4a1a9431285a50a4a10941d28325054a08940d28125014a0093fd27f24fd49f893ed27d24f949f093dd27b24f549e893cd27924f149e093bd27724ed))))) else (if page < 80 then (if page < 74 then (if page < 71 then (if page < 70 then 0x4ae095bd2b7256d4ad895ad2b525694ad0959d2b325654ac8958d2b125614ac0957d2af255d4ab8956d2ad25594ab0955d2ab25554aa8954d2a925514aa0953d2a7254d4a9695292a4a5484a8e95192a2a5444a8695092a0a5404a7e94f929ea53c4a7694e929ca5384a6e94d929aa5344a6694c9298a530 else 0x4b6896cd2d925b14b6096bd2d725ad4b5896ad2d525a94b50969d2d325a54b48968d2d125a14b40967d2cf259c4b3696692cca5984b2e96592caa5934b2496452c8258e4b18962d2c525894b10961d2c325854b08960d2c125814b0095fd2bf257d4af895ed2bd25794af095dd2bb25754ae895cd2b92571) else (if page < 72 then 0x4bee97d92faa5f44be697c92f8a5f04bde97b92f6a5ec4bd697a92f4a5e74bcc97952f225e34bc497852f025df4bbc97752ee25db4bb497652ec25d74bac97552ea25d34ba297412e7a5ce4b9a97312e5a5ca4b9297212e3a5c64b8a97112e1a5c24b8296fd2df25bd4b7896ed2dd25b94b7096dd2db25b5 else (if page < 73 then 0x4c7298e131ba6364c6a98d1319a6324c6298c1317a62e4c5a98b1315a62a4c5298a1313a6264c4a9891311a6224c42988130fa61e4c3a987130da61a4c32986130ba6164c2a9851309a6124c229841307a60e4c1a9831305a60a4c10981d30326054c069809300a6004bfe97f92fea5fc4bf697e92fca5f8 else 0x4cf299e133ba6764cea99d1339a6724ce299c1337a66e4cda99b1335a66a4cd299a1333a6664cca9991331a6624cc2998132fa65e4cba997132da65a4cb2996132ba6564caa9951329a6524ca29941327a64e4c9a9931325a64a4c929921323a6464c8a9911321a6424c82990131fa63e4c7a98f131da63a))) else (if page < 77 then (if page < 75 then 0x4d729ae135ba6b64d6a9ad1359a6b24d629ac1357a6ae4d5a9ab1355a6aa4d529aa1353a6a64d4a9a91351a6a24d429a8134fa69e4d3a9a7134da69a4d329a6134ba6964d2a9a51349a6924d229a41347a68e4d1a9a31345a68a4d129a21343a6864d0a9a11341a6824d029a0133fa67e4cfa99f133da67a else (if page < 76 then 0x4df29be137ba6f64dea9bd1379a6f24de29bc1377a6ee4dda9bb1375a6ea4dd29ba1373a6e64dca9b91371a6e24dc29b8136fa6de4dba9b7136da6da4db29b6136ba6d64daa9b51369a6d24da29b41367a6ce4d9a9b31365a6ca4d929b21363a6c64d8a9b11361a6c24d829b0135fa6be4d7a9af135da6ba else 0x4e749ce539c27374e6c9cd539a27334e649cc5398272f4e5c9cb5396272b4e549ca539427274e4c9c9539227234e449c85390271f4e3c9c7538e271b4e349c6538c27174e2c9c5538a27134e249c45388270f4e1c9c35386270b4e129c21383a7064e0a9c11381a7024e029c0137fa6fe4dfa9bf137da6fa)) else (if page < 78 then 0x4ef49de53bc27774eec9dd53ba27734ee49dc53b8276f4edc9db53b6276b4ed49da53b427674ecc9d953b227634ec49d853b0275f4ebc9d753ae275b4eb49d653ac27574eac9d553aa27534ea49d453a8274f4e9c9d353a6274b4e949d253a427474e8c9d153a227434e849d053a0273f4e7c9cf539e273b else (if page < 79 then 0x4f789eed3dd27b94f709edd3db27b54f689ec93d8a7b04f5e9eb93d6a7ac4f569ea93d4a7a84f4e9e993d2a7a44f469e893d0a7a04f3e9e753ce279b4f349e653cc27974f2c9e553ca27934f249e453c8278f4f1c9e353c6278b4f149e253c427874f0c9e153c227834f049e053c0277f4efc9df53be277b else 0x500ea019402a8045006a00940027fe4ffa9ff13fda7fa4ff09fdd3fb27f54fe69fc93f8a7f04fde9fb93f6a7ec4fd69fa93f4a7e84fce9f993f2a7e44fc69f893f0a7e04fbe9f793eea7dc4fb69f693eca7d74fac9f553ea27d34fa49f453e827cf4f9c9f353e5a7ca4f909f1d3e327c34f829efd3df27bd)))) else (if page < 86 then (if page < 83 then (if page < 81 then 0x5098a12d42528495090a11d42328455088a10d42128415080a0fd41f283d5078a0ed41d28395070a0dd41b28355068a0cd418a830505ea0b9416a82c5056a0a9414a828504ea09941228235044a085410281f503aa07140da81a5032a06140b28155026a049408a810501ea039406a80c5016a029404a808 else (if page < 82 then 0x5126a249448a890511ea239446a88c5112a221443a886510aa211441a8825102a20143fa87e50faa1f143d287950f0a1dd43b287550e6a1c9438a87050dea1b9436a86c50d6a1a9434a86850cea199432a86450c6a189430285f50bca17542e285b50b4a16142ba85650aaa151429a85250a2a141427a84d else 0x51b2a36146ba8d651aaa351469a8d251a2a341467a8ce519aa331465a8ca5192a321463a8c6518aa311461a8c25182a30145f28bd5178a2ed45d28b95170a2dd45b28b55168a2cd458a8b0515ea2b9456a8ac5156a2a545428a7514ca29545228a25142a28144f289c5136a26944ca898512ea25944aa894)) else (if page < 84 then 0x5234a46548c2917522ca45548a29135224a445487a90e521aa431485a90a5212a421483a906520aa411481a9025202a40147fa8fe51faa3f147da8fa51f2a3e147ba8f651eaa3d1479a8f251e2a3c1477a8ee51daa3b1475a8ea51d2a3a1473a8e651caa391471a8e251c2a38146fa8de51baa37146da8da else (if page < 85 then 0x52baa5714ada95a52b2a5614aba95652a8a54d4a9295152a0a53d4a7294d5298a52d4a529495290a51d4a329455288a50d4a129415280a4fd49f293d5278a4ed49d29395270a4dd49b29355268a4cd49929315260a4b9496a92c5256a4a9494a928524ea499492a9245246a489490a920523ca47548e291b else 0x534ea6994d2a9a45346a6894d0a9a0533ea6794cea99c5336a6694cca998532ea6594caa9945326a6494c8a990531ea6394c6a98c5316a6294c4a988530ea6194c2a9845306a6094bfa97b52f0a5dd4bb297552e8a5c94b8a97052dea5b94b6296b52d4a5a54b4296752cca5914b1a96252c2a5814afa95e))) else (if page < 89 then (if page < 87 then 0x53d8a7ad4f529e953d0a79d4f329e553c8a78d4f129e053bea7794ee29db53b4a7654ec29d753aca7554ea29d353a4a7454e829cf539ca7354e629cb5394a7254e429c7538ca7154e229c35384a7054e029bf537ca6f54de29bb5374a6e54dba9b6536aa6d14d9a9b25360a6b94d6a9ac5356a6a94d4a9a8 else (if page < 88 then 0x5468a8cd5192a315460a8bd5172a2d5458a8a55142a27544ca8955122a235440a87d50f2a1d5438a86d50d2a195430a85d50aaa145426a849508aa10541ea839506aa0c5416a829504aa08540aa8115012a015400a7fd4ff29fd53f8a7ed4fd29f953f0a7dd4fb29f553e8a7cd4f929f153e0a7bd4f729ed else 0x65b8aa7154daa9a5528aa4d548aa8f551aaa255442a855506aa09540aa8054fea9f953eaa7b54f2a9d953aaa7254dea9b9536aa6c54d6a9a9534aa6854cea999532aa6254bea96952baa5654aaa951529aa5254a2a941526aa4b5494a925523aa465488a90d5212a415480a8f951eaa3c5476a8e951caa35)) else (if page < 90 then 0x5b2caf4d637b1d9621aca196bdad4c681ad369968b11d6362c8b19283043617ebf456b22ce661b8b095647332b64a6d1cd94a32ab6650d32d8bd322564d4c0998a23231690ed1e964f32306636d0d57faac6b6692cd19a2930f1583eaf7d6c930cb6014d071a22ad405bdec98166db2b96834d3398a52ba3 else (if page < 91 then 0x5798bf555bf32cf6202bddda24b2895934c4bd669b22a561cb5e98cf2c6156b4be499d6b1a1676ac4b17d2ac075e7eac6180c30da5e9ebb55966af715cdeb981762b0316084b0e1a35aceb59f0d0cda1530cd66d2cc1995632f25980c4f9941ad1f65aac2a15b9ae0c5806b655842b10866f2ae0d83a320a else 0x2db3637ec1857d12f40)))))))
  (v >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := outDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet) i)
noncomputable def outRhs (i : Nat) : Nat :=
  let r := outRef i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r)
  else if r<11012 then prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet) (r-5054)) else get4 s27 (r-11012)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg1 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg2 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg3 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg4 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg5 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg6 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg7 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg8 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg9 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg10 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg11 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg12 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg13 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg14 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg15 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg16 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg17 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg18 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg19 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg20 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg21 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg22 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg23 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg24 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg25 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg26 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg27 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg28 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg29 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg30 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg31 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg32 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg33 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg34 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg35 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg36 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg37 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg38 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg39 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg40 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg41 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg42 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg43 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg44 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg45 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg46 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg47 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg48 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg49 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg50 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg51 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg52 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg53 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg54 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg55 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg56 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg57 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg58 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg59 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg60 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg61 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg62 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg63 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg65 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg66 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg67 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg68 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg69 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg70 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg71 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg72 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg73 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg74 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg75 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg76 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg77 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg78 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg79 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg80 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg81 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg82 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg83 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg84 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg85 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg86 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg87 : ∀ i : Fin 64, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg88 : ∀ i : Fin 64, wantedMask (5632+i.val)=outRhs (5632+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg89 : ∀ i : Fin 64, wantedMask (5696+i.val)=outRhs (5696+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg90 : ∀ i : Fin 64, wantedMask (5760+i.val)=outRhs (5760+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg91 : ∀ i : Fin 5, wantedMask (5824+i.val)=outRhs (5824+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outEq (i : Nat) (hi : i<5829) : wantedMask i=outRhs i := by
  by_cases he0_46 : i<2944
  · by_cases he0_23 : i<1472
    · by_cases he0_11 : i<704
      · by_cases he0_5 : i<320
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
            · by_cases he3_4 : i<256
              · have h := outPg3 ⟨i-192,by omega⟩
                rw [show 192+(i-192)=i by omega] at h
                exact h
              · have h := outPg4 ⟨i-256,by omega⟩
                rw [show 256+(i-256)=i by omega] at h
                exact h
        · by_cases he5_8 : i<512
          · by_cases he5_6 : i<384
            · have h := outPg5 ⟨i-320,by omega⟩
              rw [show 320+(i-320)=i by omega] at h
              exact h
            · by_cases he6_7 : i<448
              · have h := outPg6 ⟨i-384,by omega⟩
                rw [show 384+(i-384)=i by omega] at h
                exact h
              · have h := outPg7 ⟨i-448,by omega⟩
                rw [show 448+(i-448)=i by omega] at h
                exact h
          · by_cases he8_9 : i<576
            · have h := outPg8 ⟨i-512,by omega⟩
              rw [show 512+(i-512)=i by omega] at h
              exact h
            · by_cases he9_10 : i<640
              · have h := outPg9 ⟨i-576,by omega⟩
                rw [show 576+(i-576)=i by omega] at h
                exact h
              · have h := outPg10 ⟨i-640,by omega⟩
                rw [show 640+(i-640)=i by omega] at h
                exact h
      · by_cases he11_17 : i<1088
        · by_cases he11_14 : i<896
          · by_cases he11_12 : i<768
            · have h := outPg11 ⟨i-704,by omega⟩
              rw [show 704+(i-704)=i by omega] at h
              exact h
            · by_cases he12_13 : i<832
              · have h := outPg12 ⟨i-768,by omega⟩
                rw [show 768+(i-768)=i by omega] at h
                exact h
              · have h := outPg13 ⟨i-832,by omega⟩
                rw [show 832+(i-832)=i by omega] at h
                exact h
          · by_cases he14_15 : i<960
            · have h := outPg14 ⟨i-896,by omega⟩
              rw [show 896+(i-896)=i by omega] at h
              exact h
            · by_cases he15_16 : i<1024
              · have h := outPg15 ⟨i-960,by omega⟩
                rw [show 960+(i-960)=i by omega] at h
                exact h
              · have h := outPg16 ⟨i-1024,by omega⟩
                rw [show 1024+(i-1024)=i by omega] at h
                exact h
        · by_cases he17_20 : i<1280
          · by_cases he17_18 : i<1152
            · have h := outPg17 ⟨i-1088,by omega⟩
              rw [show 1088+(i-1088)=i by omega] at h
              exact h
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
            · by_cases he21_22 : i<1408
              · have h := outPg21 ⟨i-1344,by omega⟩
                rw [show 1344+(i-1344)=i by omega] at h
                exact h
              · have h := outPg22 ⟨i-1408,by omega⟩
                rw [show 1408+(i-1408)=i by omega] at h
                exact h
    · by_cases he23_34 : i<2176
      · by_cases he23_28 : i<1792
        · by_cases he23_25 : i<1600
          · by_cases he23_24 : i<1536
            · have h := outPg23 ⟨i-1472,by omega⟩
              rw [show 1472+(i-1472)=i by omega] at h
              exact h
            · have h := outPg24 ⟨i-1536,by omega⟩
              rw [show 1536+(i-1536)=i by omega] at h
              exact h
          · by_cases he25_26 : i<1664
            · have h := outPg25 ⟨i-1600,by omega⟩
              rw [show 1600+(i-1600)=i by omega] at h
              exact h
            · by_cases he26_27 : i<1728
              · have h := outPg26 ⟨i-1664,by omega⟩
                rw [show 1664+(i-1664)=i by omega] at h
                exact h
              · have h := outPg27 ⟨i-1728,by omega⟩
                rw [show 1728+(i-1728)=i by omega] at h
                exact h
        · by_cases he28_31 : i<1984
          · by_cases he28_29 : i<1856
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
          · by_cases he31_32 : i<2048
            · have h := outPg31 ⟨i-1984,by omega⟩
              rw [show 1984+(i-1984)=i by omega] at h
              exact h
            · by_cases he32_33 : i<2112
              · have h := outPg32 ⟨i-2048,by omega⟩
                rw [show 2048+(i-2048)=i by omega] at h
                exact h
              · have h := outPg33 ⟨i-2112,by omega⟩
                rw [show 2112+(i-2112)=i by omega] at h
                exact h
      · by_cases he34_40 : i<2560
        · by_cases he34_37 : i<2368
          · by_cases he34_35 : i<2240
            · have h := outPg34 ⟨i-2176,by omega⟩
              rw [show 2176+(i-2176)=i by omega] at h
              exact h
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
            · by_cases he38_39 : i<2496
              · have h := outPg38 ⟨i-2432,by omega⟩
                rw [show 2432+(i-2432)=i by omega] at h
                exact h
              · have h := outPg39 ⟨i-2496,by omega⟩
                rw [show 2496+(i-2496)=i by omega] at h
                exact h
        · by_cases he40_43 : i<2752
          · by_cases he40_41 : i<2624
            · have h := outPg40 ⟨i-2560,by omega⟩
              rw [show 2560+(i-2560)=i by omega] at h
              exact h
            · by_cases he41_42 : i<2688
              · have h := outPg41 ⟨i-2624,by omega⟩
                rw [show 2624+(i-2624)=i by omega] at h
                exact h
              · have h := outPg42 ⟨i-2688,by omega⟩
                rw [show 2688+(i-2688)=i by omega] at h
                exact h
          · by_cases he43_44 : i<2816
            · have h := outPg43 ⟨i-2752,by omega⟩
              rw [show 2752+(i-2752)=i by omega] at h
              exact h
            · by_cases he44_45 : i<2880
              · have h := outPg44 ⟨i-2816,by omega⟩
                rw [show 2816+(i-2816)=i by omega] at h
                exact h
              · have h := outPg45 ⟨i-2880,by omega⟩
                rw [show 2880+(i-2880)=i by omega] at h
                exact h
  · by_cases he46_69 : i<4416
    · by_cases he46_57 : i<3648
      · by_cases he46_51 : i<3264
        · by_cases he46_48 : i<3072
          · by_cases he46_47 : i<3008
            · have h := outPg46 ⟨i-2944,by omega⟩
              rw [show 2944+(i-2944)=i by omega] at h
              exact h
            · have h := outPg47 ⟨i-3008,by omega⟩
              rw [show 3008+(i-3008)=i by omega] at h
              exact h
          · by_cases he48_49 : i<3136
            · have h := outPg48 ⟨i-3072,by omega⟩
              rw [show 3072+(i-3072)=i by omega] at h
              exact h
            · by_cases he49_50 : i<3200
              · have h := outPg49 ⟨i-3136,by omega⟩
                rw [show 3136+(i-3136)=i by omega] at h
                exact h
              · have h := outPg50 ⟨i-3200,by omega⟩
                rw [show 3200+(i-3200)=i by omega] at h
                exact h
        · by_cases he51_54 : i<3456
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
          · by_cases he54_55 : i<3520
            · have h := outPg54 ⟨i-3456,by omega⟩
              rw [show 3456+(i-3456)=i by omega] at h
              exact h
            · by_cases he55_56 : i<3584
              · have h := outPg55 ⟨i-3520,by omega⟩
                rw [show 3520+(i-3520)=i by omega] at h
                exact h
              · have h := outPg56 ⟨i-3584,by omega⟩
                rw [show 3584+(i-3584)=i by omega] at h
                exact h
      · by_cases he57_63 : i<4032
        · by_cases he57_60 : i<3840
          · by_cases he57_58 : i<3712
            · have h := outPg57 ⟨i-3648,by omega⟩
              rw [show 3648+(i-3648)=i by omega] at h
              exact h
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
        · by_cases he63_66 : i<4224
          · by_cases he63_64 : i<4096
            · have h := outPg63 ⟨i-4032,by omega⟩
              rw [show 4032+(i-4032)=i by omega] at h
              exact h
            · by_cases he64_65 : i<4160
              · have h := outPg64 ⟨i-4096,by omega⟩
                rw [show 4096+(i-4096)=i by omega] at h
                exact h
              · have h := outPg65 ⟨i-4160,by omega⟩
                rw [show 4160+(i-4160)=i by omega] at h
                exact h
          · by_cases he66_67 : i<4288
            · have h := outPg66 ⟨i-4224,by omega⟩
              rw [show 4224+(i-4224)=i by omega] at h
              exact h
            · by_cases he67_68 : i<4352
              · have h := outPg67 ⟨i-4288,by omega⟩
                rw [show 4288+(i-4288)=i by omega] at h
                exact h
              · have h := outPg68 ⟨i-4352,by omega⟩
                rw [show 4352+(i-4352)=i by omega] at h
                exact h
    · by_cases he69_80 : i<5120
      · by_cases he69_74 : i<4736
        · by_cases he69_71 : i<4544
          · by_cases he69_70 : i<4480
            · have h := outPg69 ⟨i-4416,by omega⟩
              rw [show 4416+(i-4416)=i by omega] at h
              exact h
            · have h := outPg70 ⟨i-4480,by omega⟩
              rw [show 4480+(i-4480)=i by omega] at h
              exact h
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
        · by_cases he74_77 : i<4928
          · by_cases he74_75 : i<4800
            · have h := outPg74 ⟨i-4736,by omega⟩
              rw [show 4736+(i-4736)=i by omega] at h
              exact h
            · by_cases he75_76 : i<4864
              · have h := outPg75 ⟨i-4800,by omega⟩
                rw [show 4800+(i-4800)=i by omega] at h
                exact h
              · have h := outPg76 ⟨i-4864,by omega⟩
                rw [show 4864+(i-4864)=i by omega] at h
                exact h
          · by_cases he77_78 : i<4992
            · have h := outPg77 ⟨i-4928,by omega⟩
              rw [show 4928+(i-4928)=i by omega] at h
              exact h
            · by_cases he78_79 : i<5056
              · have h := outPg78 ⟨i-4992,by omega⟩
                rw [show 4992+(i-4992)=i by omega] at h
                exact h
              · have h := outPg79 ⟨i-5056,by omega⟩
                rw [show 5056+(i-5056)=i by omega] at h
                exact h
      · by_cases he80_86 : i<5504
        · by_cases he80_83 : i<5312
          · by_cases he80_81 : i<5184
            · have h := outPg80 ⟨i-5120,by omega⟩
              rw [show 5120+(i-5120)=i by omega] at h
              exact h
            · by_cases he81_82 : i<5248
              · have h := outPg81 ⟨i-5184,by omega⟩
                rw [show 5184+(i-5184)=i by omega] at h
                exact h
              · have h := outPg82 ⟨i-5248,by omega⟩
                rw [show 5248+(i-5248)=i by omega] at h
                exact h
          · by_cases he83_84 : i<5376
            · have h := outPg83 ⟨i-5312,by omega⟩
              rw [show 5312+(i-5312)=i by omega] at h
              exact h
            · by_cases he84_85 : i<5440
              · have h := outPg84 ⟨i-5376,by omega⟩
                rw [show 5376+(i-5376)=i by omega] at h
                exact h
              · have h := outPg85 ⟨i-5440,by omega⟩
                rw [show 5440+(i-5440)=i by omega] at h
                exact h
        · by_cases he86_89 : i<5696
          · by_cases he86_87 : i<5568
            · have h := outPg86 ⟨i-5504,by omega⟩
              rw [show 5504+(i-5504)=i by omega] at h
              exact h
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
            · by_cases he90_91 : i<5824
              · have h := outPg90 ⟨i-5760,by omega⟩
                rw [show 5760+(i-5760)=i by omega] at h
                exact h
              · have h := outPg91 ⟨i-5824,by omega⟩
                rw [show 5824+(i-5824)=i by omega] at h
                exact h

end CollectiveLeaf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  unfold OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2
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
