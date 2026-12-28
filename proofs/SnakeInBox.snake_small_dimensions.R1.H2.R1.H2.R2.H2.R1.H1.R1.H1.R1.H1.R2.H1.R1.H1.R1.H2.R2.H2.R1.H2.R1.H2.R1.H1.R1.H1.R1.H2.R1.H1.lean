import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
  let v : Nat := (if page < 20 then (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x3400cf03380c803140c402c80b102bc0ae029c0a4028c0a2028409a0254094024c0920244090023c08e023408b0228089021c08601ec07901d006f01b406a01a0064018405f017805d017005b01680570150052013c04d01240480114043010803d00f003b006c01a00640180058014 else 0x63018b0618184060818105b816c05ac164057c1570530145050c142050013f04f813d04ec13a04e413704d413404c413004bc12e04b412c04a412704981250490123046c10c042c10a0424108041010204040ff03ec0f303c00e803980e403700da03640d8035c0d603540d403480d1) else (if page < 3 then 0x86c2190860215084420b0828208081c203080820108001ff07f81fd07ec1fa07e41f707d41f407cc1f207c41ef07b41ec07ac1ea07a41e507901e207841e0075c1d607501cd07281c9071c1c606fc1be06f41b006b81ad06941a4068c1a0067c19e066819806541930648191063818d else (if page < 4 then 0xabc2ae0ab42ac0aac2aa0aa02a70a982a50a8c2a10a8029f0a7829d0a602970a582940a4c2910a4028f0a302890a1028309c026f09b826d09ac26a09a4268099c26509902630988261097c25e096c25a09642580954253094824f093824308ec23908e023608c022f089c221088021c else 0xcf43370cd83340cc43300c9c3260c943240c5c3160c503130c183050c103030c083010c002fe0bf42fc0bec2fa0be42f60bd02f30bbc2ee0bb42ea0b942e10b782dc0b5c2d50b502d30b482d10b402cf0b382cd0b302cb0b282c90b202c70b182c50b102bd0ad82b50acc2b20ac42b0))) else (if page < 7 then (if page < 6 then 0xfbc3ec0fa83e90f8c3e00f783dd0f603d60f543d30f403cf0f383cd0f2c3ca0f243c80f1c3c60f0c3c00efc3b80edc3b60ed43b30ec83b10ec03ae0eb03ab0ea83a90e7839d0e643980e5038a0e243880e1c3860de03760dd43740dcc36e0db436c0dac36a0da43640d7c35e0d0033e else 0x11e447811d047311c846a1198461117c45b11684591160454114c451114044f113844c112c44a11244481114444110c442110043e10f443c10e043510d043310c842f10b042b108041e106c4191060416103040b102840910203fc0fec3fa0fe43f80fdc3f60fd43f40fcc3f20fc43f0) else (if page < 8 then 0x143c50e143450c142c50a1424508141c506141450313fc4fe13f04ec13ac4ea13a44e8139c4e613904e313884d613304cb13244c513084c113004bf12f84bd12f04bb12e84b912e04b512cc4b212c04ad12b04ab12a44a8126c494124c490123c48e1224488121048311f847c11ec47a else (if page < 9 then 0x16c85af16b85ac16ac5aa16a0595164058d161c584160c58215f457c15ec57815cc568159c56515905631584560157c55e1574552154054f153454b150454014fc53e14f453c14ec53a14e453814dc52d14a8528148c5221484520147c51e147451c146c51914605171458515144c512 else 0x194c6521944650193c64d193064b1928648190c63318c863118c062f18b862d18b062a18a4628189c626188461f1870616185060918045ff17f85fd17f05fb17e85f817dc5f317c85f017ac5e9179c5e517905e317605d717545d117345c817145c4170c5c217045bf16ec5b616d45b3)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x1bfc6fc1bc86f01bbc6ee1bb46e81b646d31b306cb1b1c6c41b006bf1af46bc1ae86b81adc6b61ad06b31ac46ae1ab06aa1aa06a71a586951a506931a446891a206861a146841a0c68119f067519d067219c0668199c6651990663198865f197865d197065a1964658195c6561954654 else 0x1e287891e207841e087801de07771dd87731dc87711db87691d8475f1d687581d547521d4074c1d207441d0c7411d0073e1ce07341ccc7321cbc72e1cac72a1ca47281c9c7261c947241c8c7211c8071f1c7871d1c6c7191c607161c547141c4c7121c4470e1c3070a1c247081c1c701) else (if page < 13 then 0x203c80720047fd1ff07fb1fe87f91fe07f71fd47f41fcc7f21fc47f01fbc7ee1fb47ec1fac7ea1f9c7e61f947e41f887e11f807dd1f707db1f607d71f547d41f487d11f3c7ce1f307cb1f207c71f187c51f107c31ef87bc1eec7ba1ee47b31eb47971e587951e507931e447901e3c78e else (if page < 14 then 0x23348cc232c8be22ec8b622b48ac22ac8aa22a48a8225c892224488f223888d222c88a22208872214884220c882220487421cc87221c487021bc858215c856215085321488512120846211483520d082b20a8828209c8262094824208c8222084820207c81a20608162054814204c812 else 0x2560957255895525509532548950253c94e253493d24e092f24b892d24b092b24a891e247491c246c91a2464918245c9162450913244890c242c90723e88f823d08f123c08ef23b88ed23b08eb23a88e923a08e4238c8e123808df236c8da23648d8235c8d623548d4234c8d2233c8ce))) else (if page < 17 then (if page < 16 then 0x27d49f427b49e627949e4278c9e227849e0277c9de27749dc276c9d927609d727589d527509ce27349c126f89b926dc9b626d49b226c09ab26a89a5268099f267899d267099b2668998265c99526509932610983260497c25cc97225c497025bc96e25b496c25ac96a2598965256c95a else 0x298ca622984a60297ca5e2970a5b2968a592944a4f2938a4c2918a45290ca422904a4028fca3d28f0a3b28e8a3828dca3628d0a3328c4a3028bca2e28b0a2b28a8a2928a0a272894a24288ca1f2874a15284ca122844a10283ca0e2834a0c2828a092820a072818a032808a0127e89f9) else (if page < 18 then 0x3cc0f2f3cb8f2d3ca0f233c78f193c50efa3b54e9e3a74e0f3838dce3698d6634f4cf73350c692f74b232bd8a8f2a38a8d2a30a8b2a28a892a1ca862a14a842a0ca822a00a7f29f8a7d29f0a7a29e4a7829dca7629d4a7429cca7229c4a7029bca6e29b4a6c29aca6a29a4a68299ca64 else (if page < 19 then 0x45b116b457915c454114e4535149450513f44ed13144bd124448d117445910a44210fe43f50f243c10e643910dc43690cf43350c6430d0c142ed0ba42e10b342c50ae42ad0aa42a10a742990a542850a0417d05e417505b416905940d901a3fdcfd13e94f713cd8f353cd0f333cc8f31 else 0x4b512cb4b192c44b092b94ad12b24abd2a74a8d2a24a5d2954a212864a1527c49d527449cd26a4991261497d25849452504939246490924148e5238488521f4845210483d20848051ff47f11f647b91ec477d1dd47451cf47151c346e11b546bd1a5465d18a462518545f117b45e5175))))) else (if page < 30 then (if page < 25 then (if page < 22 then (if page < 21 then 0x5051413503d40d5029409502140750194055011403500940150013f64fc93f14fc13ef4fad3e84e5d3934e293824dfd37d4dcd3724da93664d893594d613554d3934b4d253454cfd33b4ce53344cc132c4ca53284c8931f4c753164c493094c112ff4be52f84bd92ef4b9d2e54b592d5 else 0x5225488521d4865215484520d47d51e947951e147751d947551cd47151bd468519d4665195464518d45a5165458515d4565155454514d452514544f513944b51194455111441510143e50f543c50ed43a50e543850c942f50b9429509d425508d4225085420507541b50694195061417) else (if page < 23 then 0x53c14ef53b94ed53b14eb53a94e953a14e753994e553914e153814df53754dc536d4da53654d8535d4d653554d4534d4d253454d053394cd53314cb531d4bf52e14b452cd4b052bd4a952a14a752994a552914a352894a1528149f527949d5271496524d492524548e523548c522d48a else (if page < 24 then 0x56255885615584560d582560557b55e157655d557455c156f55b95665595561558155d556d556553954d550153f54f953b54e953954e153754c552d549d525548d5225485520547d51d54695195459515544d5125445510543d50e5429509542150754195055411503540950053e14f4 else 0x5a0167e59e167759d567159a566759596515935646590964158d963458c963158bd62c58a5625588d620585d614584560a581d60358015ff57e15ec57a55e5578d5e057795dd57695d457415cf57315ca57195c457055c056fd5b756d55b056bd5a9569959a56615945649590563d58a))) else (if page < 27 then (if page < 26 then 0x5df577c5ded77a5de57785dd176e5db576b5da57685d6574d5d297495ce17375cc172f5cb572c5ca57265c8971b5c4d7115c057005be16f75bd96ed5ba56e25b7d6dc5b516d05b396cd5b256c65b0d6c15b016bd5ac96ab5a896a15a8169e5a7169a5a616965a4d68c5a196855a11683 else 0x612d84a612584560fd83660d583260bd82d60b182b609d8266095824608181e606d8196061817604180e60258015ff97fb5fdd7f65fc17ef5fa57e75f957e45f717da5f557d25f457cb5f297c65f157c45f057b85edd7b35ec97b15e9979a5e4978e5e3578b5e217875e157835e0977e) else (if page < 28 then 0x63f98fd63f18fa63e58f663d18f363c58ee63b58eb63a98e9639d8e263698d963618d763598d4634d8d1633d8c963218c4630d8c062f98b962dd8b662d58b162c18ad62a98a6629189e626188e6219885621188361f987d61e187661c587061ad869618d860617d85e617585c616584f else (if page < 29 then 0x66b19a866999a5665d98d6631989661598165f197b65e997865d597465b996965a1965658195f6565953654994d653194a651d946650d941650193e64f593c64e193664d193364c593064bd92e64b592b649d9216475919646191664519136449911644190e6431905640d90264058ff else 0x6b85ae06b6dad96b59acb6b29ac96b21ac76b19ac56af5aba6ae1ab76acdaaf6ab9aab6aa5aa66a95aa26a85aa06a79a9d6a71a986a4da8e69fda6a69a5a646989a586955a4a691da456909a3f68e1a3468c9a2c68ada226875a1768219fb67c59f067b59ec67a59e8679d9d367099ae)))) else (if page < 35 then (if page < 32 then (if page < 31 then 0x6f49bcf6f25bbf6eedbba6eddbaf6eb9bad6ea9ba86e8dba16e7db9c6e6db8e6e2db886e0db7e6df5b7c6dedb796dd5b746dcdb6e6dadb696d8db576d39b426cfdb3e6cf1b386cddb346ccdb2e6cadb286c9db256c91b236c81b1e6c75b1a6c55b126c3db0c6c29af96bd1aeb6b95ae2 else 0x7365cd87355cd47341cc872fdcae72b5cac72a1ca77299ca2727dc887219c84720dc8271b1c6a71a5c68719dc637189c61716dc54714dc527141c4c712dc4a7115c437101c3a70c5c277095c237085c177049c0f7035c0c7009bfb6fd5bf46fc1be66f95be46f85bdd6f69bd76f51bd3) else (if page < 33 then 0x7695da37685d9f7679d9d7671d9b765dd937645d8d7631d8a7619d8075f5d7c75c1d6f7591d637589d617581d5a7561d577551d50752dd477519d3c74e5d3874c9d3174a9d29749dd267485d1e7471d1b7469d0f7439d0d7431d0a7425d087419d047405d0073d1cf1737dcde7375cdb else (if page < 34 then 0x79c1e6e79a9e677991e637985e5e7975e5c796de5a7965e587959e557921e4678ade287891e137849e107839e097819e037805dfb77cddf277c5dee77a9de87795de0777ddda7761dd77759dd57751dd27745dd07739dcd772ddc97721dc57711dc176f5dbb76d9db576c1daf76adda8 else 0x7d8df627d75f5b7d55f547ce9f377cd9f337cc5f2b7ca9f267c91f1d7c6df147c4df0a7c25f087c1df067c05eff7bf9efd7be5ef87bd9ef57bc9ef07bb5eea7b9dee67b95ee37b7dedc7b69ed67b51ec87b1debc7addeb67ad5eae7aadeaa7a7de9e7a65e927a45e8e7a11e7c79dde73))) else (if page < 38 then (if page < 36 then 0x817204f813a04a810a03f80f203780da03180b202a80a6027809a0258082019805e0128021fff7ff1ffb7fe5ff17fb9fec7f9dfe07f71fd57f45fcc7f2dfc07eedfb67ec9faf7eb9fab7ea9fa87e79f9a7e61f977e4df8a7e05f7e7df5f777dc5f6f7db9f6d7dadf697da1f667d95f64 else (if page < 37 then 0x852e14985221478516144850a14084fe13e84f213784da13584ce12f84ae12984a2127848611f847a11d847211a8462116844a1118442108841a0ff83e20f383be0ed838e0d283460cf833a0c8831a0c383060be82f60bc82ee0ba82ce0b282c60b082a60a78252089821e08181fe07d else 0x8b7e2d98b5e2d48b322ca8ad62908a2628889f2261897e25d8932248891624288fe21f887a213884a20f88021ff87f61f987e21ea875e1d687521d3873e1cc872a1c5870e1b386ba1ad86a21a7868619f864a18b862a188861217c85de17385a6168858215e856e1578546150853a14c)) else (if page < 39 then 0x904a410903e40e903640c902e40a9026408901e4069016404900a4008ffe3fe8ff63fc8fee3f98fe23f78fda3f58fc23ef8fba3ec8f963e48f8e3e28f7e3d88f5a3c88ec63a58e823948e4238e8e263768daa3648d8a35d8d6234e8d2233f8cbe31d8c4230f8bda2f28bae2e78b922e2 else (if page < 40 then 0x93ee4fa93e64f893de4f693ca4f193be4e993a24e793964e4938a4e0937a4d7935a4d4934a4cd93324c9931a4b992ca49d926e491923248a91fa47b91e647891da47591d2467918e45c916e459911e444910a43c90da43590d243190be42c90aa420907e41e907641c906e4179056413 else 0x97da5c596b659a9646590963e58e963658a96225869612581960257f95f657c95d257395ca57095ba56d95b256b95a256695965649586560957e55c956a5599562557955a554954e552954254f952e54a952654895125419472511944250e943250b9426508941e504940a4ff93fa4fd))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def rhs (i : Nat) : Nat :=
  let r := refAt i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r) else prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet) (r-5054))

noncomputable def seedValue (i : Nat) : Nat := rhs (if i<2624 then i else 0)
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
theorem inPg0 : ∀ i : Fin 64, refAt (0+i.val)<9719 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg1 : ∀ i : Fin 64, refAt (64+i.val)<9719 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg2 : ∀ i : Fin 64, refAt (128+i.val)<9719 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg3 : ∀ i : Fin 64, refAt (192+i.val)<9719 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg4 : ∀ i : Fin 64, refAt (256+i.val)<9719 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg5 : ∀ i : Fin 64, refAt (320+i.val)<9719 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg6 : ∀ i : Fin 64, refAt (384+i.val)<9719 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg7 : ∀ i : Fin 64, refAt (448+i.val)<9719 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg8 : ∀ i : Fin 64, refAt (512+i.val)<9719 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg9 : ∀ i : Fin 64, refAt (576+i.val)<9719 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg10 : ∀ i : Fin 64, refAt (640+i.val)<9719 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg11 : ∀ i : Fin 64, refAt (704+i.val)<9719 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg12 : ∀ i : Fin 64, refAt (768+i.val)<9719 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg13 : ∀ i : Fin 64, refAt (832+i.val)<9719 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg14 : ∀ i : Fin 64, refAt (896+i.val)<9719 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg15 : ∀ i : Fin 64, refAt (960+i.val)<9719 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg16 : ∀ i : Fin 64, refAt (1024+i.val)<9719 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg17 : ∀ i : Fin 64, refAt (1088+i.val)<9719 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg18 : ∀ i : Fin 64, refAt (1152+i.val)<9719 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg19 : ∀ i : Fin 64, refAt (1216+i.val)<9719 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg20 : ∀ i : Fin 64, refAt (1280+i.val)<9719 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg21 : ∀ i : Fin 64, refAt (1344+i.val)<9719 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg22 : ∀ i : Fin 64, refAt (1408+i.val)<9719 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg23 : ∀ i : Fin 64, refAt (1472+i.val)<9719 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg24 : ∀ i : Fin 64, refAt (1536+i.val)<9719 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg25 : ∀ i : Fin 64, refAt (1600+i.val)<9719 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg26 : ∀ i : Fin 64, refAt (1664+i.val)<9719 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg27 : ∀ i : Fin 64, refAt (1728+i.val)<9719 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg28 : ∀ i : Fin 64, refAt (1792+i.val)<9719 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg29 : ∀ i : Fin 64, refAt (1856+i.val)<9719 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg30 : ∀ i : Fin 64, refAt (1920+i.val)<9719 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg31 : ∀ i : Fin 64, refAt (1984+i.val)<9719 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg32 : ∀ i : Fin 64, refAt (2048+i.val)<9719 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg33 : ∀ i : Fin 64, refAt (2112+i.val)<9719 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg34 : ∀ i : Fin 64, refAt (2176+i.val)<9719 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg35 : ∀ i : Fin 64, refAt (2240+i.val)<9719 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg36 : ∀ i : Fin 64, refAt (2304+i.val)<9719 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg37 : ∀ i : Fin 64, refAt (2368+i.val)<9719 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg38 : ∀ i : Fin 64, refAt (2432+i.val)<9719 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg39 : ∀ i : Fin 64, refAt (2496+i.val)<9719 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg40 : ∀ i : Fin 64, refAt (2560+i.val)<9719 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inEq (i : Nat) (hi : i<2624) : refAt i<9719 := by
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
      · by_cases he35_38 : i<2432
        · by_cases he35_36 : i<2304
          · have h := inPg35 ⟨i-2240,by omega⟩
            rw [show 2240+(i-2240)=i by omega] at h
            exact h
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
          · by_cases he39_40 : i<2560
            · have h := inPg39 ⟨i-2496,by omega⟩
              rw [show 2496+(i-2496)=i by omega] at h
              exact h
            · have h := inPg40 ⟨i-2560,by omega⟩
              rw [show 2560+(i-2560)=i by omega] at h
              exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedOk (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 4665, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet) j))) (i : Nat) (iok : i<2624) : Sat f (rhs i) := by
  have e := inEq i iok
  unfold rhs
  split
  · exact hr _ (by assumption)
  · exact hi _ (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem seedInit (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 4665, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet) j))) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  split
  · exact seedOk f hr hi _ (by assumption)
  · exact seedOk f hr hi 0 (by decide)

def p0 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 187256238476437757 159109900499099594 203304551290835530 345585904320582094) (.w4 72555009575686402 163759314416380094 164037546549618943 160375378206723846)) (.seq (.w4 369406969780966606 130685158438670901 369374242280904174 497552685991686) (.w4 42152177332977666 345585904295285306 340242651367411766 368101183638277454))) (.seq (.seq (.w4 158126829878577166 368532355679199046 159109900499095954 163753790898770386) (.w4 8349935188253478 492823883359826 91273108384584114 37929979473889834)) (.seq (.w4 368673114334102594 345585904336443070 368103576207036974 35820501991205103) (.w4 164030326853144994 162908623126990598 368250889289935030 369233397224513038)))) (.seq (.seq (.seq (.w4 244536216051329254 164738085768730366 345585904295417042 158411276972659246) (.w4 38352076066040039 92402998149190066 345585904231189050 72279933900100142)) (.seq (.w4 96199061165549758 257906178352555846 342911771693093298 152911322116466562) (.w4 303086919437064998 345585904295286418 75508061335390958 75930196521460622))) (.seq (.seq (.w4 164738085768730366 153197654637483218 158833454803527902 342953316979910910) (.w4 289572246377274529 342911763102894642 153197753591075378 368385394506672350)) (.seq (.w4 199782952082188478 163188053580519882 342907953415655974 24845142564082198) (.seq (.w4 369229647593407182 100419202537823014 133077068508367070 202175722137520242) (.w4 163753790898770346 368385394781131218 186829967458478335 38362190753760418)))))) (.seq (.seq (.seq (.seq (.w4 92402998149190066 368948172679350842 367118744437457626 164175135970895414) (.w4 163893699494355366 187537730757011038 155167979474458226 164453960951730434)) (.seq (.w4 246337058256136422 92121523172476358 283807691713350186 368103799391851082) (.w4 48911991846543778 187393673172944122 160376572343424654 163749513233896658))) (.seq (.seq (.w4 1343913750008378 2755605057081594 226381122744688678 164741891243315762) (.w4 366975206501717618 296324072370012502 158829735447430466 204422488178891610)) (.seq (.w4 187537597538050470 153194055302840502 245134517728127198 276200845225826969) (.w4 36385629493070510 160797552098870238 340655861533839898 367259460402221474)))) (.seq (.seq (.seq (.w4 191481335256918210 55943347101173598 42854567352139798 164181548052448442) (.w4 100422397901345230 153203955276385354 368388800501590238 159112468960975654)) (.seq (.w4 320250459136397718 163753790898771570 42584340164481490 6408561505020098) (.w4 158831092713597134 204848424466319898 204708915442029774 187537597538050470))) (.seq (.seq (.w4 153197753591075378 261607005675006174 224690194244899233 367114908906230210) (.w4 36388120768742558 72279968360763834 204848424723616322 204708915442029774)) (.seq (.w4 187537597538050470 155168078428049970 368426793771804862 159108745099421237) (.seq (.w4 369270531517125074 96201918123157317 25403879154586134 100419202537823014) (.w4 76072673645889634 159109900499093614 160516102838358602 340057720011827390))))))) (.seq (.seq (.seq (.seq (.seq (.w4 164039285938398666 163049369016271558 155023505246848050 100424936292680854) (.w4 320250459128794982 76072673417562202 159109900499093614 155167979496608330)) (.seq (.w4 91558573145657602 368385399078192014 163891624984258750 257947865422702174) (.w4 66368130377779013 633342380146950 42152181324906498 289572246371376290))) (.seq (.seq (.w4 203018837117176386 163895052410230414 75227857829045854 159109900499093590) (.w4 366978724083864018 369229622143815938 257941629320761926 89442232444855109)) (.seq (.w4 159953127080136482 339534196583240218 341084774442018302 257906294282987394) (.w4 286335430366004234 163893699494355366 75508727226115678 207097522730378126)))) (.seq (.seq (.seq (.w4 187537730640877170 158270539285205458 368385399078193186 138109070717424174) (.w4 232298419443534558 199503522448480098 136312016626194190 283805883607224858)) (.seq (.w4 135604802814151110 133069578084879694 159110050700789874 79878611453809042) (.w4 164739400138688610 367540956763984338 369227036315426854 341082175755325858))) (.seq (.seq (.w4 203304551483123934 203160803071562962 164175174472504526 164597490147856946) (.w4 210619738447653094 136313674424717142 286337882716441014 320250459128794982)) (.seq (.w4 207097531320569542 160516132876654194 367540956763984274 369227036315426854) (.seq (.w4 341082175755325858 203304551483123934 203160803071562962 164175174472504526) (.w4 164597490147856946 63403537000278246 340655831484530870 159386183009764410)))))) (.seq (.seq (.seq (.seq (.w4 90989588835803174 73264271690893882 366977736409813554 164603760821080322) (.w4 288838920556718310 187538907595997222 154882660672252111 32018029895557490)) (.seq (.w4 91840048195503162 42584306683283994 211121271537922 5981530092142594) (.w4 159112477603857074 187537601793036858 155169323821110974 369236034329847998))) (.seq (.seq (.w4 163899214196183190 368385398886835806 297027479882273186 34551283349783070) (.w4 299709537598772546 26670787035079034 203019545875906946 303078492593133198)) (.seq (.w4 86740694754465426 151931090246110342 8665799063044330 32028994907996330) (.w4 91840048195502158 164174946733198890 203304551331862206 320250459084493262)))) (.seq (.seq (.seq (.w4 158833523598371006 163054110756246054 163893364564239826 272267080229791326) (.w4 164594784066669914 368106363491920102 187537730757005738 342243285870777970)) (.seq (.w4 55943179556296001 300269248939360286 202176873327558826 203019545875912382) (.w4 1347552621958798 203304551150453722 252419339571401938 2749262361860062))) (.seq (.seq (.w4 342208075804381410 163054110660304278 164177742820091346 160376572343427018) (.w4 75508409227747202 75227857829045134 159109900499093590 366978724083864018)) (.seq (.w4 164456314593808642 163758614146262494 274905896515211846 257903704569220898) (.seq (.w4 244541116418032602 75509895457218506 75930196521460622 75085745809595962) (.w4 160515961118070526 369236000002085450 164602901637959830 240232678))))))))
def a0 : List (Nat × Nat) := [(2619,6490881166127316182335628946014256),(1608,5760513839952171895122535756472331),(1741,6511163575730967852761775220555836),(2617,62267206882552167015235660),(2623,77076621977791278139146313),(2423,62267206882552166881017932),(2611,5731544712357924617797294084160276108455125006),(1739,14251246786429594690721419390206130078969449553934),(2420,62267206882552168156086348),(1832,2509116983995732322474313408614485215758852125)]
noncomputable def s1 := ReplayFast.carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s0,ReplayFast.get4 s0 0) p0).1 a0 = true := by
  simp only [s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : ReplayFast.Good4 f s0) : ReplayFast.Good4 f s1 := ReplayFast.splice4 h ok0

def p1 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 92117558844267681 163758614146262482 6830747366303966 8656641884235950) (.w4 149397519151601342 92117559086617154 369227620494672782 163045542391386694)) (.seq (.w4 91558573412129954 368109447238198738 222723411816714798 151931090250046530) (.w4 13589983328403822 38079010738995202 159666966394638874 91552547306545190))) (.seq (.seq (.w4 341082321837565394 303083191595635270 345585904295286418 75508641185204974) (.w4 74804262242558862 164738085768730366 366977899449226450 164004132920692994)) (.seq (.w4 262837823127358306 202174300580815522 9922025439564058 187393673172944122) (.w4 160376572343424654 164171725698962642 345585904231194662 299666666253920478)))) (.seq (.seq (.seq (.w4 187538907595998170 73958652112314695 101826658911851030 159386182709219866) (.w4 163893699457911362 366977736240473694 320252855937077506 163053127229539579)) (.seq (.w4 42584341047616358 224828178455789582 299701849551999394 204427453313915686) (.w4 160376572343427018 75227857829044098 159109900499093590 366978724083864018))) (.seq (.seq (.w4 320252855937077506 288829879650560234 203304551142596562 27234706794321106) (.w4 11753545501836046 67765682645697458 163054110660297690 42584341047615506)) (.seq (.w4 774071229548382 6122284760367110 204850877016244262 204708919738177162) (.seq (.w4 120268492678176714 202175722136733786 366978028295229866 320252855937077506) (.w4 26681000562331898 55948994984477634 296323084716545230 203304551294240066)))))) (.seq (.seq (.seq (.seq (.w4 44829887410278862 163054110660264695 38352127400284742 26674600999198758) (.w4 163897543528482042 120268492678178398 202175722136733786 187537730642186666)) (.seq (.w4 44871308241998382 73962525945172533 63835632977380410 32018029862785566) (.w4 91552556090855858 63967200859066786 70551288349870 187257479734559994))) (.seq (.seq (.w4 204708919738176718 163893699494355366 74946370030741086 159109900499093582) (.w4 366977899471376970 320252855937077506 163759314220421522 340797762974811387)) (.seq (.w4 150664504401406190 368522481353166998 345585904295285306 368566070972060206) (.seq (.w4 164602893034525237 164171579622359054 163758614146257358 164452865690505498) (.w4 245134358965332202 44866167020525093 158548260461806741 340237188400881162))))) (.seq (.seq (.seq (.w4 272258954068299086 273947812518759770 283799453884026334 154048414634545466) (.w4 76072673389388686 202178140326266990 159108727954805322 164452865619988946)) (.seq (.w4 162876819968567530 9926839895136810 296329643095164302 47358532057245142) (.w4 42573092375166990 204848424419787954 160376572343424690 368103576017769682))) (.seq (.seq (.w4 73258529469174042 368526132182848062 1347865207875774 159388025356359926) (.w4 73264262990726030 164452865647383102 204427453313919210 187537597538050470)) (.seq (.w4 155168078428049970 154048414634551486 64389399499350926 367118559505492206) (.seq (.w4 204568135038079542 75227857829041850 159109900499093590 66359699450434002) (.w4 191474652141256726 164170462702667318 9087972746400974 158829116825206798))))))) (.seq (.seq (.seq (.seq (.seq (.w4 203304551331727930 320252855768912334 90995623259608766 368525985984352690) (.w4 366984234695332402 34561628992016942 318845767722570034 42011302097523226)) (.seq (.w4 8238166313608826 73254840137355842 42583494933423670 211121271537922) (.w4 159392066778366134 90989588835803174 154048427525474874 155174314541392782))) (.seq (.seq (.w4 75227857829046462 303083182926923862 345585930182399742 187257432527410870) (.w4 163753790933636798 160515999732669222 207099318216331823 208227073470570578)) (.seq (.w4 124768106440725715 244537925367701074 111961016481257151 138845866902066379) (.w4 131943691063725754 163895056760114846 74103293556625990 244542263090284558)))) (.seq (.seq (.seq (.w4 203335483645301162 37372909487592013 50736923410506706 163471254991470930) (.w4 309415205702537658 156292844419619810 272968547166653818 126038794053820238)) (.seq (.w4 244535434093989334 160515999737385386 208227464312592150 156716027422511662) (.w4 163186030580637263 140952900422406022 163754452365021482 8378743724282430))) (.seq (.seq (.w4 159952100687809058 164880154697343218 189784810368604138 12034534879204630) (.w4 70375187226914 346426613968733374 155167820557521466 289433184036786534)) (.seq (.w4 244537740570992530 163756110218465846 262585841571664298 163329800294050001) (.seq (.w4 37226197542834714 262516844111004710 148694171012245646 244537740570992530) (.w4 263537486165381546 163756397860556446 111683058064396866 85501380913467270)))))) (.seq (.seq (.seq (.seq (.w4 158403988179459434 162907763990240619 212479516147257886 164880154697343217) (.w4 189931032307899282 70375464567126 155173653013005490 136730737125140087)) (.seq (.w4 38070643950686754 346397375013261622 159954638989623706 204566928019365226) (.w4 164315911922979258 208226012696744066 164036081898164594 75510118634297022))) (.seq (.seq (.w4 125047579930987994 75228205713268558 159111193244540494 202737382646845998) (.w4 9224878942526674 639114932716898 366031855480154274 135042600124748309)) (.seq (.w4 154886036328877946 236936426037511338 242143730088348210 146021387022441810) (.seq (.w4 124768789281702630 284368700379697094 131664458234795978 244536168717682778) (.w4 160515999737385386 164315753000933150 164456752677983922 145706816130324114))))) (.seq (.seq (.seq (.w4 134478898653890650 35681923894451794 145034236041302558 132788124649197598) (.w4 244536112874331766 163754319158776274 163009993830896042 154037900540317474)) (.seq (.w4 164034540067428146 217651056319698615 202880066790428450 346994112406691194) (.w4 298441340939863642 70375187088706 42011426656158906 160375378211968694))) (.seq (.seq (.w4 164315753000933170 164456761118363994 57253806136955438 138698540804413321) (.w4 127157117577924662 159108727933310654 163015667482563126 42014218367470274)) (.seq (.w4 75229158989827806 298438072557830146 273105200121191746 132794193448340858) (.seq (.w4 164177742869629026 156293716169527758 204847294828449738 164034398291169858) (.w4 129694475700376126 197493798 0 0))))))))
def a1 : List (Nat × Nat) := [(2129,1272636817464747342353972609053),(2052,1272651326087251752497256308753),(318,2170868077004923042),(2462,348491518001361389006728161419485598162997),(1163,927853686846767180),(1332,2821384590195080243830289688799249149360947324),(1455,5172640919436878691568027876048972),(1330,10304097981033518841999126833635452),(1444,62267206562766353613815873),(1452,686051792181117968508357013144339053289529),(1683,46588219532437500122631967363377161142943844130847),(2600,29323071644803264864231145975379921412490747183129),(1939,5172571584216060941998256565092417),(1872,42540468506039465743397376300630376572),(1453,675162756439531570705978900091520208478253),(406,204055422175483238969383644125640255488751198484680629527465361440),(185,1569466266319548584009997502418603189750153695295869222944),(1506,42373665885265812184643008722022948923)]
noncomputable def s2 := ReplayFast.carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s1,ReplayFast.get4 s1 0) p1).1 a1 = true := by
  simp only [s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : ReplayFast.Good4 f s1) : ReplayFast.Good4 f s2 := ReplayFast.splice4 h ok1

def p2 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 75229176327904225 273109138608819310 142221586536664442 163753086561488414) (.w4 139830585807180202 159953131387559442 244532526365869086 155027340799578538)) (.seq (.w4 86767155114974739 109990601495349670 270854285048616138 146019686172921310) (.w4 74945025471089738 132789864098760802 26111535193857654 195137426242603382))) (.seq (.seq (.w4 127160987343458878 163753086523479742 141656513670517162 291121814961719390) (.w4 23574810471012126 96898862644007450 239187439683047974 42154964562025098)) (.seq (.w4 138415322015008850 134478812897415010 274372528992755282 164177742788366014) (.w4 156293716213961166 163754538260434890 362435319768093138 191198584773346802)))) (.seq (.seq (.seq (.w4 493279419367606 42292914478448646 158826956489819310 135327721647315646) (.w4 160375378113535238 204848184006873406 159667782268555110 159108629193360102)) (.seq (.w4 163889301327647286 163759219774398030 203300316456751514 366132830273439323) (.w4 37652253121938426 109990614289814050 209069793220961286 163471323783698234))) (.seq (.seq (.w4 109707825114811495 244536370566857774 163471323780682154 159949317456305415) (.w4 278172166308171554 85782907452592006 57214520175170086 75790335198832806)) (.seq (.w4 274371798859058506 146019376997539410 159667782268554314 204847754563093222) (.seq (.w4 163891070800171574 158411195216895566 163752966259809062 164457959376490906) (.w4 204464888363395219 158827128575824405 160795400177519446 159104681949860274)))))) (.seq (.seq (.seq (.seq (.w4 208929700023046714 163893802528872222 259738948512818923 311952127093839034) (.w4 298856917723195014 70375196525890 350507996835939506 159108706495697178)) (.seq (.w4 155308716959666746 153197779183538734 257592715639591362 144611125904346322) (.w4 141233267298345846 132647369956460634 96765396406439626 163474519342521082))) (.seq (.seq (.w4 207944537603382054 110695049160627994 202035117867994982 262408979266212194) (.w4 208928823853520694 259771199299064366 13588664724951629 42152168400158726)) (.seq (.w4 164846281319842986 9509725791396826 109292510363849146 24559449929486754) (.w4 225251262924659526 207944649352090146 163754452365023002 159953161453507134)))) (.seq (.seq (.seq (.w4 94085915663503894 209351714793132506 95315214686689082 31037523276925554) (.w4 242984023346057514 95635433467750378 132647369915042398 274513442717241014)) (.seq (.w4 209351912566496002 156293213584430510 159954608846868834 164458135561506382) (.w4 163893802578808482 243304939020554782 346994112445225897 55945323005155890))) (.seq (.seq (.w4 71066717062466 154047877660083374 259738458762581682 155308716959666746) (.w4 156293213662155066 159954608846868834 209070544980610638 163754443703128642)) (.seq (.w4 304880511737598514 22878971136514242 42152172695126026 91834327256180439) (.seq (.w4 31174300859437530 159108453228020906 155167979471311418 163049081253335298) (.w4 84093907262547671 141094196276433442 154601082322486098 163754452365023038))))))) (.seq (.seq (.seq (.seq (.seq (.w4 356567554726924862 42011426616836482 159676909338561498 349808016015953002) (.w4 84374974068887470 154042156794317082 157141907892144206 259739919092487378)) (.seq (.w4 164175135854760478 195279220214665678 113790492170065694 156576621338759514) (.w4 128850052016574722 164458135469890850 163893802578808482 141234349796924707))) (.seq (.seq (.w4 132508393363015770 139404921189899894 244535249528626466 208086752605966802) (.w4 164316015044138806 146020150105674306 89448094031253154 209071914953150086)) (.seq (.w4 31184522772253167 155308712668238258 159916904404554286 92396946539487702) (.w4 163752807392416314 365576789980582450 159677828246741462 139405462313831978)))) (.seq (.seq (.seq (.w4 74945034110576442 124486124672193050 281972353510350458 138704802940264338) (.w4 159111193214127734 208227464324518354 158545778021570358 39904096807359038)) (.seq (.w4 72836656076231218 128817995597812294 39910225876822170 141521292099392030) (.w4 209212622385125174 203300316456752922 156298088296809646 160375163428085582))) (.seq (.seq (.w4 208223414169571898 163898149150593306 164034381106972698 274378885584586774) (.w4 163756075738271422 162879607210056486 111965027997785006 75228635099637902)) (.seq (.w4 130823872882610714 158547161000780286 142498934052949518 164594715429900014) (.seq (.w4 71006699989138 124772388539539746 244535438574555506 75371245211554254) (.w4 208225969726621794 164848128160764462 215406648002811522 159386157118070106)))))) (.seq (.seq (.seq (.seq (.w4 236694103794323774 138419471021709961 24844369472066070 158831032518116018) (.w4 306179081209317954 163185119903548766 142500810930856226 319408499529944442)) (.seq (.w4 141517864848268918 75368732626456470 159111193335760994 207944537604559418) (.w4 209071893549750066 158545777971369786 163893824048403006 164594715429898266))) (.seq (.seq (.w4 355016547692030098 47367203913407562 156289395292832986 364870715589459970) (.w4 78184521800421826 91833987974236854 159671652116007482 154319749084021718)) (.seq (.w4 160516115696786214 163752807379703602 151790107955499570 140249221738177023) (.seq (.w4 126597801170110554 125049289493124718 208931147606722674 353363033551738650) (.w4 306178058869089201 85361712989933634 154886603278979034 159670573959156262))))) (.seq (.seq (.seq (.w4 162907772534981626 164456761079563254 96618671950047327 363601840518537038) (.w4 35681826090192646 353325718833136634 262409773688226954 39901300746949174)) (.seq (.w4 164462907179075610 195278163651402534 164315856088012574 339815653505078930) (.w4 221454971503394 42302745800413658 152632608908315682 159955386213270698))) (.seq (.seq (.w4 207946028022173274 163893819708610358 160519783650234910 130256567812822814) (.w4 84375931827851398 119699765845362770 159111193353981414 128813807808352814)) (.seq (.w4 159953002607086146 131383477054282362 159676462624221190 208929695731617254) (.seq (.w4 214277621503955506 131807012513714394 124766087815564866 257624956895700526) (.w4 209069849253711750 124484595650337806 125227564914775470 0))))))))
def a2 : List (Nat × Nat) := [(1506,77078356138411928908349578),(1452,10060709065487024449003101556687010),(758,377176308853054609039689932330507641914359575820574773),(635,79763375372787573078377045051794071648),(915,154166136533486813625688785437575931626450094848868384),(1681,31425407587368775768635291509829934077015908327456),(2510,348491351847973355282301264564333663371388),(2596,62267206562768002881257537),(889,261519865373460300524857048055948313249429991145151677843154110290575388837027189481585061635703638982688)]
noncomputable def s3 := ReplayFast.carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s2,ReplayFast.get4 s2 0) p2).1 a2 = true := by
  simp only [s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : ReplayFast.Good4 f s2) : ReplayFast.Good4 f s3 := ReplayFast.splice4 h ok2

def p3 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 76071805880832573 244536383474437602 231833649288647122 361770702421951114) (.w4 160797221473944026 77900658959127066 14711914704341870 130960177991057830)) (.seq (.w4 125190671001789334 36948330384267070 284365075305140786 131804035912111902) (.w4 227647859098849562 212730836311544182 135745115077545830 163332394392556086))) (.seq (.seq (.w4 141239971741899930 139548931512799642 158265265038624850 72273723429557674) (.w4 104644526825482386 163756672784861298 125226035874175782 154743490661518381)) (.seq (.w4 125189442708773230 200345937279917210 227649379493159942 113790517926890398) (.w4 76071990570585958 124486124599052370 214281431114386906 195137426163047206)))) (.seq (.seq (.seq (.w4 163754452365022638 203300316448100762 73540343484453266 73681076710740550) (.w4 121395525234960530 126038794053815442 75228235602529438 208224981853081246)) (.seq (.w4 42152158816472650 298441504131715382 157137548387355610 204568392700994870) (.w4 82269435175315434 84516879830945922 75649262676021098 75789433209687746))) (.seq (.seq (.w4 112945311287020706 159111193243093386 208929700023046714 209071893537822122) (.w4 164034557196964398 164596420524708382 74946935655862834 135745420172532038)) (.seq (.w4 257623319413233438 97329875375034458 227646338656309550 113790517926890402) (.seq (.w4 74946365521989478 132789864099022946 198375535128813174 195138903671773082) (.w4 128710817764545966 274371876256648355 75226500489351018 113754527165779622)))))) (.seq (.seq (.seq (.seq (.w4 244534008200239470 155168078255690154 164596420531917374 96485895997592114) (.w4 33858015598774967 287599842740474306 160375378082860622 163893802528872242)) (.seq (.w4 355021151758553346 92399042484044046 163470065353689642 163333717209057974) (.w4 252699136363794310 139545529801579190 74946365521989478 132789864099022946))) (.seq (.seq (.w4 198092127546843218 212588651381331462 113089025270028654 160375378208430886) (.w4 195279220259754450 164316015044138806 128709202814112310 158261927885738566)) (.seq (.w4 109285479665277623 139827679025630798 153200107213497902 141236523040316430) (.w4 138699966733815678 75507949594676898 323207694433063450 159111193346908242)))) (.seq (.seq (.seq (.w4 195279220259754450 155168078301042486 163190119390188094 238484520115999254) (.w4 236657188483961422 212588651381330270 209071915027732846 11892582059151918)) (.seq (.w4 156298088296809822 361737752659431886 164874433761973894 158829885657521570) (.w4 106756117425230134 159672923472206814 148973215159101418 306599545531600834))) (.seq (.seq (.w4 76072265402223202 132086172308277354 220331760130395814 5981981097002294) (.w4 289430349489963010 160515999737385386 208227073470568242 164315753008795966)) (.seq (.w4 163892733082931742 164033685320438294 73683417701617630 203300131688481818) (.seq (.w4 365427094133608858 334893981641182694 42161226486190630 240169806078221466) (.w4 200626020687219674 159671454580019574 251009835541932010 229056750036916126))))))) (.seq (.seq (.seq (.seq (.seq (.w4 93382242085571486 138701336778443102 74945034082127522 74804292338387042) (.w4 236656406999271518 323208437465419742 128707055402553878 244536366148555098)) (.seq (.w4 160515999737385386 155310172986086826 164315753003946542 164030670254446226) (.w4 163891010808776746 362438038674540590 365143420201407798 365183333150557362))) (.seq (.seq (.w4 158827231331558525 91271080938901954 30470591942824410 299143215889983626) (.w4 160375378208425178 153197753413865938 163330826809708826 158830401164181551)) (.seq (.w4 236369893742150494 163325904628548782 157278874273782442 154042053790994966) (.w4 227649379491582070 148838653734885274 75509315495071590 306458180919693570)))) (.seq (.seq (.seq (.w4 208929700021868286 155168078250841886 157138407358009690 164596854323613458) (.w4 10908390375989767 314487502238720786 52851808256205366 354637683163530)) (.seq (.w4 204147004965458338 232714468738537126 212588651381330270 209071915027732846) (.w4 289431646412017982 142922623959634454 160516102816469574 20899879953568170))) (.seq (.seq (.w4 306464988371944650 73536465161881646 158546984865573010 157138415977435482) (.w4 218496688002081503 202879319464018782 158827240072093090 157280875728542658)) (.seq (.w4 159673172572704886 76077969171615882 131945426229987434 57075775591878302) (.seq (.w4 5981886587929910 298437956488729110 142928271985675642 164175135773363986) (.w4 208227490050150862 158545777971369786 164030670296388158 164596420524705834)))))) (.seq (.seq (.seq (.seq (.w4 365427137082624006 160799248570294791 158827287259059882 11892861347240406) (.w4 164177742950105090 208086335995056590 160519989761872190 102989529892590126)) (.seq (.w4 360081710913753521 285063784819269614 164880150403684514 191197716956125186) (.w4 308573186178354030 155310194431955478 153197611806429746 136309233338356154))) (.seq (.seq (.w4 75509800832803826 244536383467359934 223814034818535890 11901094748429850) (.w4 151790120882208838 159949317582785391 164177253131161826 153197753413865934)) (.seq (.w4 139827678002909722 218534865985283206 6123517615218161 158828962537996294) (.w4 102949474900707906 159112614870192590 153760578811267330 229056749992089270)))) (.seq (.seq (.seq (.w4 218496078246123386 138706675473388058 73540343576334738 208931181760157294) (.w4 274371785920680070 160518568127439366 164594741199572554 203300316643919878)) (.seq (.w4 212273483489284506 154037913446582870 209212631039283666 159915813490201134) (.w4 164876761673180962 11901094748426658 93104014250541058 136309233382265106))) (.seq (.seq (.w4 323771267182039390 94793151809001370 131804890661325470 151787685510974794) (.w4 291119547088047818 156292908851601014 160375378208430886 155310198768603602)) (.seq (.w4 36948420531655214 72273723303203382 125197147843269170 494464765436423) (.seq (.w4 12737036914465674 202597844558226162 129272414757525122 153196765762490722) (.w4 164175153105412970 163895185558278606 320573492224135538 0))))))))
def a3 : List (Nat × Nat) := [(957,348491517940605789823642858423377686839408),(803,9756472921734517898661684256718960),(685,1094416070686094638333968990347),(889,62267206792454332656222273),(2177,66196289601264563369115713),(2277,157010407429348999668419030146540226773334630924861268131937701146899136760726144742250933090380775135615584846602285)]
noncomputable def s4 := ReplayFast.carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s3,ReplayFast.get4 s3 0) p3).1 a3 = true := by
  simp only [s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : ReplayFast.Good4 f s3) : ReplayFast.Good4 f s4 := ReplayFast.splice4 h ok3

def p4 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 131807012398375829 278594559179689538 162910134800945526 124766087806130502) (.w4 135746163206987598 163753090818447306 334471747779399958 158831032377606146)) (.seq (.w4 160375378202921530 163893802528872242 77898265600037142 250025901319854814) (.w4 2463543889043438 151790378530314034 80537095499485718 152066952952613030))) (.seq (.seq (.w4 160519783645255486 124766087752521502 163752923389697870 2183606781903247) (.w4 163752807347196474 83922298562220310 209351878080268558 315853427329931062)) (.seq (.w4 43136106985755874 298433846213018194 108724367660227466 159955386390348174) (.w4 164180062167830106 284365096855998926 131805453369676242 124484595598954630)))) (.seq (.seq (.seq (.w4 200344614559224090 138703742035498910 244539991100557410 164036081892266410) (.w4 41984738916241990 155167738833348770 159388008129800355 159955386107111586)) (.seq (.w4 160375378273570394 163893819716604222 238490675730354739 158827257247105466) (.w4 163051022521405914 157280257274749846 278596350254453018 131804890673645918))) (.seq (.seq (.w4 124767582395893842 281972353377308890 125195348382916498 72270948838609478) (.w4 365429718273819674 159111193280713278 208929700023046714 203335324734527262)) (.seq (.w4 164873969796457061 157274197147851298 163052886476657058 219343518249454450) (.seq (.w4 164034565901721326 208927041335920642 163612168638371642 284366634498992206) (.w4 75509895386829266 159111193353981402 20449450767749678 337665045079719986)))))) (.seq (.seq (.seq (.seq (.w4 191755453116419838 232715190441416018 21041575388317062 70375464567126) (.w4 152215824966680750 163612069858841146 160519783788777830 146021683402708766)) (.seq (.w4 281971365478731330 159671677881752358 18375744997728871 191614624385831182) (.w4 49757804037610098 43558800431191314 212440097816930 21322371583508498))) (.seq (.seq (.w4 220852839668318802 337003142302861022 215997360633354234 209068848353972133) (.w4 80398179081983802 194153277494331638 160766758223419198 365435860246140922)) (.seq (.w4 209351908196684050 157138145439978926 74945631066459210 163049360422931922) (.seq (.w4 158831616583738718 273106101981487718 164462834140518346 124766087752522410) (.w4 208226012696747854 203300294976936742 78045402409177646 214277797540858554))))) (.seq (.seq (.seq (.w4 98452227658162066 244539991100557410 293760789869171114 209069844773146502) (.w4 124906833843263290 74947022606504330 284370366783884754 211883353372037586)) (.seq (.w4 164030971043320226 75509895392468562 159111193353981402 240173542700165198) (.w4 160761217710363178 365428708989540346 163053741338202386 46804670396573022))) (.seq (.seq (.w4 160375378314596918 160519783788777790 81141701270902558 75509895295994662) (.w4 61859106295451098 74947022772572738 159111193353981394 163752906171421226)) (.seq (.w4 21744610112873063 164875773889544194 225116998025938574 1759718984450630) (.seq (.w4 103093347841806810 278593962192343578 72695918779244206 160375378348806726) (.w4 160519783788777790 138703334008231710 163189990504597602 141237399079421662))))))) (.seq (.seq (.seq (.seq (.seq (.w4 244539991100295250 158546984864911786 156433619499586094 112247602578886195) (.w4 195277691192283442 139545675885253018 128426860217960530 244539991100557410)) (.seq (.w4 203306380943364522 240173542700160426 212726932152418803 17526153256702534) (.w4 214279030439350682 281971365478731622 164456752485833510 36526357185403562))) (.seq (.seq (.w4 356422703691801190 134478791297405462 158548110147125746 141236608841617962) (.w4 244539991100295250 240208581043360170 164312905394625809 164031782835524162)) (.seq (.w4 159953002459897158 15411199518642610 158547156706201858 284366299640304170) (.w4 75508138745205202 141232644473818586 244539991100295250 15450812139901354)))) (.seq (.seq (.seq (.w4 25126617704501665 164602798557299366 164031782571283010 15418084480065262) (.w4 163612168675462706 214279030439350630 100422552495136658 75509581789466678)) (.seq (.w4 159111193353981402 91978903280390702 109004700467894955 25126548823413270) (.w4 240173370772751030 356419907763507782 158545481733444150 214279030439350826))) (.seq (.seq (.w4 119281375934750610 124766087806126338 163752923389697870 78190808655954358) (.w4 239440787930943230 38492212328204266 159390190021706182 154603461806066714)) (.seq (.w4 363037344256692794 284368928021746034 244536383405756882 70550222901674) (.seq (.w4 155027018804698610 18366777156767006 119279816856769082 163468020949261638) (.w4 363034569716474314 61865260986600522 278594864315699774 141233877123403622)))))) (.seq (.seq (.seq (.seq (.w4 112524460336678994 281968028408156714 159111193285304210 160516102845568970) (.w4 252556195573965415 163052697571101990 164316040751424102 278594864315697170)) (.seq (.w4 158546740093063634 119281560806953318 75510204559724150 124906833879043546) (.w4 163752923389697870 15416959207541886 323628270697226855 148133913943025158))) (.seq (.seq (.w4 72695935832104514 96900851054744118 208086335994142382 363037133811028378) (.w4 160519783650236050 138700769859933982 132930365310439558 281971369773959806)) (.seq (.w4 276378240100408102 255091003478974621 209355348408863386 157984215342454558) (.seq (.w4 77053871585397403 90848675186414018 158826887883724574 18366775960244762) (.w4 108023884552409638 75509040605498666 125047579930987994 61865260986604870))))) (.seq (.seq (.seq (.w4 158544579600650158 15416959207541886 244537740686335822 163754027168108970) (.w4 31462904561766866 14993406828551070 159956563066552410 225253852757822634)) (.seq (.w4 86070871990407082 201049629036192954 134481162062337614 95495408881046070) (.w4 162914614522614298 157979718468970626 207946027958211130 209212656807908782))) (.seq (.seq (.w4 157144484764520766 160519783720228810 79872980742379294 124766087773753190) (.w4 141232988081817950 75790021665818706 125047579964411358 163752923389697870)) (.seq (.w4 203300294933549458 309838427730411958 164035794156298855 363037207005038602) (.seq (.w4 293479100144096914 141098285088837722 164032873492975526 103096139603715482) (.w4 240170982828476838 8339 0 0))))))))
def a4 : List (Nat × Nat) := [(1444,7600977363616053952577),(145,3345392206348739058910059751233743186580185105),(2399,153542988070075410165538989),(2596,4928811818930541119726315486225154986123567147),(439,152334099143956623716262069),(2179,120899998421860498675949584),(908,143870437670901272314216604),(109,65894058146375752904982604),(1706,120899998421872044353396875),(2592,77598816285474922126010273630333935755),(124,22747050292615385911652000144658166179898098794513),(678,13915592329558926641956479566905838448512136913335773687760276882940100656),(2201,5132066189757494883004710174441548),(1455,626463553936548780007917994060),(2084,46895385288229184782564636715700155357420768540492205304005101713572319943156785884649008519975147683812690975283332381833349704148494549008)]
noncomputable def s5 := ReplayFast.carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s4,ReplayFast.get4 s4 0) p4).1 a4 = true := by
  simp only [s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : ReplayFast.Good4 f s4) : ReplayFast.Good4 f s5 := ReplayFast.splice4 h ok4

def p5 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 91974326190284945 164312905581531366 208931190332135102 158547165295875498) (.w4 214279030439350826 81141516590456722 124766087801801158 124484595651905818)) (.seq (.w4 163752923389697870 239435904477499642 75232809517930 38494931042502926) (.w4 112102393991594458 141097043820220706 158822816118542246 163049287510856230))) (.seq (.seq (.w4 304349790136503154 278457622803057514 72132968719520326 204848433038821406) (.w4 139545529801441718 110694267368704962 125047562723461234 157142238465166802)) (.seq (.w4 244537925369929550 195137426167763370 209212656808039854 363037344259707198) (.w4 220858843915556498 236795855902154142 35431742894841878 7531098480640237)))) (.seq (.seq (.seq (.w4 159956386969096738 281127808147066758 148692964046344106 75226491886702510) (.w4 110411933414656082 35400467032515018 101685972962185690 209071494151737626)) (.seq (.w4 73118139727288122 134761116794425762 72132985879465338 203306380865770038) (.w4 159108629148406170 71006554882218 160376907214168354 35361937994355258))) (.seq (.seq (.w4 115198622975197858 119559887437504970 162908635938098506 164596854283898614) (.w4 363034591190779906 160516102811358866 298433846224425386 164175174481285466)) (.seq (.w4 35400466135617906 101684478313565274 158827248791916826 142922623959634454) (.seq (.w4 73399606028866118 163752906171426894 71006695002578 160376907214168354) (.w4 265475376497103418 164846886944184046 17381606134322362 1766400879730722)))))) (.seq (.seq (.seq (.seq (.w4 53872146323014678 154603457426690521 50600120013365706 134761116672791102) (.w4 72132985879465338 159108629143556662 72110600684026 160376907214168354)) (.seq (.w4 73396831559160378 163752807387179086 359517128917950923 75790760372670398) (.w4 109004833393412778 160796233444953290 24708189051621914 162912930781528738))) (.seq (.seq (.w4 160515961042833142 209212656795981630 73399606114062746 142923766363525694) (.w4 203306380864590406 22562471649022510 105377892616831502 303085081056975521)) (.seq (.w4 204149030849577486 344600727787640486 1487276622549434 1202030368465318) (.w4 23151323277231362 265501836591563406 5981886621621370 16678592911572994)))) (.seq (.seq (.seq (.w4 156293720464364090 160795958584084510 162912402500559338 278736718350327614) (.w4 208928944154283878 119707032965939290 159948613077502070 75648712947212086)) (.seq (.w4 148837356509794870 304351138682964066 195137383214683934 214275027345018846) (.w4 203306380945330730 108020327205540398 141238648913858438 304351138682439762))) (.seq (.seq (.w4 209071893505446314 164316010701985594 363034552536598558 141063436797154962) (.w4 209212656744336382 163471280783925047 289014587867204722 50601666294646266)) (.seq (.w4 110694890323120546 75509895397184026 244540674139688638 164594732609769938) (.seq (.w4 163612327745619970 20905214468494994 321271626430980119 260301537477984853) (.w4 188385947879022882 155308712668239034 291124327462801754 16682239262790058))))))) (.seq (.seq (.seq (.seq (.seq (.w4 141238648913859034 73118139698317394 138703488632557978 304353191730808930) (.w4 73399606111181606 163759146636743238 298407480663806506 159358902130253902)) (.seq (.w4 17384698350471726 57070694600346738 286620774880575994 102813642259243030) (.w4 162913059509178186 252698655162049450 160375378191519658 209071498400700210))) (.seq (.seq (.w4 214277595726812986 159112614873466270 139544859812890730 163048518762172794) (.w4 132788124642383962 281128117367673398 274371777330220974 164597391269503434)) (.seq (.w4 164453986531739650 158546984864917582 117730268878705198 163471474034942038) (.w4 237354652467922014 29345099953546886 147145526096887810 24136988353564762)))) (.seq (.seq (.seq (.w4 252699067357012998 109006049104567450 140953312711085066 219344351583212066) (.w4 141233267244999666 138699541532053374 75507949684198474 132789864099029026)) (.seq (.w4 158831543731298386 160516115696786214 208227073470568214 158545520323532598) (.w4 164036081911403050 164594724020095014 203306380950571010 309416355963441710))) (.seq (.seq (.w4 298443359882514786 160375378072896450 114499495888130394 271131120416034790) (.w4 163467677436412174 70443917184998 7534096520259262 163330547700925534)) (.seq (.w4 240882470111355458 138700714058125230 132506649606295042 136312630662729406) (.seq (.w4 156717148483555090 73118139622037450 151788772135080518 159671355752784398) (.w4 159392204360587946 76215670201059902 119699718678712746 73399606057705438)))))) (.seq (.seq (.seq (.seq (.w4 160515944088015426 304351022801031726 20197850373988931 36812781175382650) (.w4 75147047010642 125753058428519518 121396355272876322 336160070280220638)) (.seq (.w4 126034335816949366 138839827993136826 159957572484665186 306744685445714362) (.w4 81419714428606206 152210739987156298 164034557205750218 73396831459936258))) (.seq (.seq (.w4 164175135854760514 195138903633105358 158545520323532574 203306380943364650) (.w4 164493478748557870 139686404876341285 138559482669369434 273105200240199746)) (.seq (.w4 158546740081135998 249989227667460498 163186232427090294 74947022684489438) (.seq (.w4 111397216261573698 158264144208138790 356422703656403538 72643059454518) (.w4 160375137688428834 164458294363361850 163755530396439082 97041992476696683))))) (.seq (.seq (.seq (.w4 156570745857838174 202741957959811450 23863914339443362 159111193221468726) (.w4 164456095360029138 298433846274362746 160376907214164338 14571000965042746)) (.seq (.w4 314799574462572622 111116759031156877 311666662191206778 310537674157658662) (.w4 20195840329319902 311950830029969066 160375378208428622 156293973865730514))) (.seq (.seq (.w4 164458294363361686 14571000968057050 244008617819842638 147989741571346313) (.w4 141234349637961438 110411933381363802 163471572845928570 243978364113323022)) (.seq (.w4 14575935884826106 208086722575274426 363037344259707198 142220066121258642) (.seq (.w4 298433846216036930 160376907214164338 34983549374927418 145038281920942622) (.w4 9929042897042 0 0 0))))))))
def a5 : List (Nat × Nat) := [(1522,8043708269819446542412),(1886,1621361844068098120),(123,89466709383548851905232937),(143,19258914281590448472071),(1997,1247920940261079637778457092216),(2282,50424661330431452589932928016766384485354643497024),(2067,5731528375647396014376990894850994515900243982),(1017,1094416071829819797449527738507),(1168,9298086866831696052300),(992,4282090208174045568742293414353402441245925440),(2074,190835122028583381044433335023880035466004330585497605),(1733,1563321319840842762182360745291085854627110408707444547588),(994,151729341059218685667492022),(2236,1563321318379318794161743618681539199822629324625235255327),(2311,63166759858421301948801945308659630340156057976743734959791507216406286529570685631963177)]
noncomputable def s6 := ReplayFast.carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s5,ReplayFast.get4 s5 0) p5).1 a5 = true := by
  simp only [s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : ReplayFast.Good4 f s5) : ReplayFast.Good4 f s6 := ReplayFast.splice4 h ok5

def p6 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 164314404372816925 160803457521492518 102673003621848466 112523884776065266) (.w4 127159127562721962 208931190455079162 203300294976410158 152212612458025362)) (.seq (.w4 298433846274359890 160376907214164338 22555878826381882 307621661736502342) (.w4 314799290842030833 225113884026933789 320680406855910378 141234358228166802))) (.seq (.seq (.w4 75226474666855494 89863624440615134 102670710102102490 129696594242112718) (.w4 154468999313295910 208931147472640806 163612168646235930 152212612458026642)) (.seq (.w4 157142513226941010 164175174481285466 102705877367984662 291968773873930829) (.w4 328978399668015482 75509036338063506 141512972640127066 139831273947467698)))) (.seq (.seq (.seq (.w4 163759146717221258 164456095355179410 298433846274361082 160376907214164338) (.w4 203300294935777850 74947241729893511 135745570402670074 164321894812294738)) (.seq (.w4 102672982171788422 163755530289353146 158406247376556442 72643082522570) (.w4 214277595728519458 88352929892602318 164321568299618845 164034531614589198))) (.seq (.seq (.w4 110553607401841534 75226474707489202 92258304995954910 274089318829460274) (.w4 79030561584388822 88317749976048542 163754443775349202 164457959375835546)) (.seq (.w4 298433846216036582 160376907214164338 352549251551802 260439753774537026) (.seq (.w4 342630404041409506 61859110593698970 356418417409859382 273106072025901202) (.w4 100701918625604958 75226509052939334 162906337938704646 163752966259809062)))))) (.seq (.seq (.seq (.seq (.w4 164457959375835546 157142513226941010 164175174481285466 38921532881930703) (.w4 153197637450798586 227931361355174426 100137194854622558 163468879864858730)) (.seq (.w4 98167398254318010 78049191866607126 112382004835454718 163612327489769746) (.w4 70731822077586 214277595728519458 316134279536775630 260441948637569698))) (.seq (.seq (.w4 163045456171172362 100707979005727254 164031838409003054 163470855555188998) (.w4 198378850867024314 88315387509934470 298433846224422982 164175135854760306)) (.seq (.w4 155310172953711054 156295185051226670 152212612525133770 11610849242941903) (.w4 13305506064957830 14566619991320502 139723324358988030 129692002956020189)))) (.seq (.seq (.seq (.w4 90008163039906342 132788124588777998 160518568057183862 163754271934058726) (.w4 60033165378095367 35260889371709974 204150642648880354 208086335949836858)) (.seq (.w4 164458294376468890 274371785920679782 38918586456677158 163754272119783838) (.w4 164280097260241166 282673133152577426 35255812579070494 203300294976410158))) (.seq (.seq (.w4 206117534866444866 71814323839174 188245017348342098 14566620085162574) (.w4 363037090861879738 138703334007445138 74947022672562274 244536383467359926)) (.seq (.w4 280388525040931282 80399098143508646 194294019067021558 80471304168871742) (.seq (.w4 203300295118754341 109004080876196418 61864002744291594 164040419835846454) (.w4 101545613372102746 139686933244086470 81278706361245538 95635433425412622))))))) (.seq (.seq (.seq (.seq (.seq (.w4 100419576062478942 74946365494462918 132789864099022946 244536031106768502) (.w4 208086335995449810 158545778021570334 164458294420247082 94937462831614415)) (.seq (.w4 61864002552400922 93382242042322742 75789424660910014 328837185377997374) (.w4 164033715492693906 115196681702411022 209351912566493722 209212631038105006))) (.seq (.seq (.w4 203300294976410158 138699859344429634 159951675379197051 164175088676708946) (.w4 158545777971368398 142220066158088746 88317620966725578 316065911159328570)) (.seq (.w4 269729149591558145 12455467475998874 157280845553401874 191201522432544586) (.w4 72720516716042 365425964635068166 164175251613220914 155310203063570894)))) (.seq (.seq (.seq (.w4 214277595734544794 110692399112327746 15702256681945274 163754272119787962) (.w4 137677778431971746 209212652471914246 135359298242679342 191196759281836821)) (.seq (.w4 38500810554549006 6127065053069318 164319249221484714 135329972101907126) (.w4 132506632488158422 160375378287992438 163612168638370258 153900676406382938))) (.seq (.seq (.w4 363037223867589754 88317620966069906 24418136770249943 164029544967111986) (.w4 121394418368448654 159667159468544370 203306380946772538 164458294376469038)) (.seq (.w4 88317621083115738 43603463748389018 24418137073717697 151926120947844402) (.seq (.w4 364589571307541046 164175075610533458 163754272119787982 289431663671578970) (.w4 126173522772300194 91700808433110886 78188949820869026 157566495540711998)))))) (.seq (.seq (.seq (.seq (.w4 88036137428652458 214276706666352398 164457959375834238 132506632488159514) (.w4 160518568127438454 164880154780410303 153195554394416442 163612327552160314)) (.seq (.w4 289433184036001426 338659815340052758 213149582649402674 157415604767761722) (.w4 164033672417579542 74945214497628606 157274291668979382 127159754863480862))) (.seq (.seq (.w4 244541412659106042 195138903633105322 158545778021569966 142220061863121450) (.w4 88317620966725578 146018522242420030 70550247149414 3167781324790194)) (.seq (.w4 262971954953257386 160375378201744778 163754272119787838 158827274477834586) (.seq (.w4 147819781130357198 77062332781759746 127166416177669434 142220066116145562) (.w4 88035931241650122 148833744509929626 138703488521277722 335348454611292718))))) (.seq (.seq (.seq (.w4 117876522175500313 142220061868363010 273105638207721526 3175712886460262) (.w4 164175011180384706 163612327552160206 158828794842257042 164842381496879566)) (.seq (.w4 225114476946596966 112241735560535314 290838823735201818 346995521111526678) (.w4 198516272532358466 207384263338164226 159667159429612522 74945214446249274))) (.seq (.seq (.w4 162908549894842514 102389660507640346 244536392056117338 208929700026585514) (.w4 363037344259707198 158264075369256594 151790400060067786 77478682579509282)) (.seq (.w4 138699193649400906 43562953626291982 15692412738905403 4864550975111170) (.seq (.w4 164175256174006642 163754272119787982 88317621013123418 260576083538448186) (.w4 47359872100673158 20512675758931974 0 0))))))))
def a6 : List (Nat × Nat) := [(2185,747733617413567048551105871886),(2236,190835121872475434420415630815927063137768382396735519),(653,1020139065009787157147043373195),(571,14758300588607091646603),(2008,73445019291658490828857076303513878586),(627,631411687242178774045232316492),(2334,745941321611744267192447086436590719434798),(961,10060585256369124940404790301147212),(2159,6110726810965329348658283661455458346648322124),(309,50059274704022806829797596978126760152732464152635),(837,5731638638268388480573829315154087461899337760),(2382,50059274704022806708063521648071421086580280492091),(34,27520377332998046348475062070738531317285784976987041263353904),(145,1742398869396561574039707647434400261358302023802416290277883384143889)]
noncomputable def s7 := ReplayFast.carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s6,ReplayFast.get4 s6 0) p6).1 a6 = true := by
  simp only [s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : ReplayFast.Good4 f s6) : ReplayFast.Good4 f s7 := ReplayFast.splice4 h ok6

def p7 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 15700461275513001 214277595731530298 203306380840997282 330768908150313518) (.w4 16396542459842078 141231957354677218 160803139746465874 101264795686212118)) (.seq (.w4 160518567979453238 158264298702706094 88317792811814858 43562953613971510) (.w4 203306380840997246 163758300792951358 117869821904060555 115198515463134706))) (.seq (.seq (.w4 203306380949785806 117905526109573678 263953256371524121 298441487274938738) (.w4 5981345415234882 151926576129582262 139825046324580898 148130984829980262)) (.seq (.w4 164311165940994154 154047414096430386 160375378287985878 363037189637871022) (.w4 158404812857611922 151790400060067786 100418893181427746 336962061999474842)))) (.seq (.seq (.seq (.w4 21050843993670166 34974711164903714 6127060758102022 164311170379481258) (.w4 197958154420027818 147849737451409858 101263640159916566 164173361912813658)) (.seq (.w4 363037344259707342 158264075369256594 164458294363361686 146017839408554018) (.w4 154041821855682406 157133408174115579 157566362362380458 202881968240042018))) (.seq (.seq (.w4 353891013686792782 102391494543475690 157415359618945590 125753457857335646) (.w4 79591007584722226 164174981100278298 158545520322613710 163754272119788074)) (.seq (.w4 214277166232965466 110692729831363138 148834079455776258 6512127305781474) (.seq (.w4 219627913672066606 162908442419331122 5001186747027274 262972509003776446) (.w4 163046809184439502 208227490050019898 363037344259708730 158404812857611922)))))) (.seq (.seq (.seq (.seq (.w4 158827274477834186 138699232285624782 194433481013661498 186693308788476666) (.w4 25121695377594794 343751605250888214 156716186330796474 158827136853283394)) (.seq (.w4 356422703823530062 303932700373652014 163186296739925534 141801598772777506) (.w4 160518568281180266 142220061821441454 146017839413794762 79169718537489146))) (.seq (.seq (.w4 219344381718106686 163611562943905934 351881923701184146 298438815482183850) (.w4 14991559870717782 219341791673651650 164171609639157902 203306380949787086)) (.seq (.w4 164458294376469038 138699799186051490 25125522482431191 61859110593692746) (.w4 132506632488165174 96900700893292138 158264144085719846 88317792811814858)))) (.seq (.seq (.seq (.w4 157561822446423242 146020141695046206 20445061311434510 163190024780972498) (.w4 271979897182687766 198379516586698282 96336140252416374 156716031713280426)) (.seq (.w4 214277166232840270 153899138756448834 164317221887478986 96374451332392850) (.w4 346710867861375285 147847512638824002 79167545259534546 158404714000617062))) (.seq (.seq (.w4 367716414712122570 163476410026107829 244534764351589042 195279611056689578) (.w4 203300294976411422 164316036523691978 159924192972056466 162907600911401386)) (.seq (.w4 5992443746001574 72256464559682 72700020366709318 274372739479447442) (.seq (.w4 141234126299669414 74945025459162442 110411942004460630 164177742824416182) (.w4 158546740048892366 163754272119788074 363776241895280986 134337555551554885))))))) (.seq (.seq (.seq (.seq (.seq (.w4 160796010230516762 351918790497997334 164456095355313650 88317620965936330) (.w4 164317222073206066 121392043227424658 157142513226940586 367678992701922934)) (.seq (.w4 156293879456535086 271874653359118282 118578998444363065 109145802827304550) (.w4 14993406709010882 271839133845094846 75509715059805562 244542263364489790))) (.seq (.seq (.w4 158547135185883562 214277166237952078 203300294936040002 133606282579349922) (.w4 157137110283258562 75228235657322102 164036236511612770 160518568107387090)) (.seq (.w4 214279030253621806 75228273456026178 96901911947579094 121390432620318446) (.w4 151932446499639666 229334153514518670 207414976718899586 343618156592829005)))) (.seq (.seq (.seq (.w4 193727753537262010 336296066120619406 156293763417575874 126180957389916426) (.w4 319408125855993462 208086761195902774 230320947770232722 138700924536947682)) (.seq (.w4 61859106270414946 274371777330220974 72695918614617838 164456653781145546) (.w4 367681711359988286 158546984864917582 334009641550811694 153197444033222718))) (.seq (.seq (.w4 280003561865155002 20903913133385266 81420285732913490 321096232625703074) (.w4 209075286514798966 140251257450075926 34980294693816410 75509895318934038)) (.seq (.w4 141231957354679998 278598231361521746 214275044524362570 164316036473625382) (.seq (.w4 363043571967920138 163752906171421226 67485379160156258 57641109165507094) (.w4 180463018628154622 181908703574037534 190071538027402234 182331169443222814)))))) (.seq (.seq (.seq (.seq (.w4 182787552692606382 192043529145483849 178530965196837962 176701326307169226) (.w4 201752543397745550 173745748854379378 172619805996421954 171634613512246050)) (.seq (.w4 169945712110932730 168679036059718354 167553101792088754 166145683957813906) (.w4 179375510373340250 204005219375059586 201611483776882302 208086722506987582))) (.seq (.seq (.w4 171248727989752418 26389282266089425 173042014165861274 174449423410205502) (.w4 172197666545013614 171493987692779114 170790321725051782 169945935449101218)) (.seq (.w4 169242273776210886 168679349592069078 168116433997861878 167553505518752782) (.w4 216210970314546 182186128382956594 170086711708291706 188097837332501574)))) (.seq (.seq (.seq (.w4 356905510442322 166709029063038558 204005219239924314 201611483776882302) (.w4 94932342009860822 250020992047321386 183738943762273466 171207728133772410)) (.seq (.w4 229196534023262626 194434786729989214 57071454809560458 71006572971210) (.w4 144468099258189986 163192954062704654 157279114996552058 135323302031729526))) (.seq (.seq (.w4 138701104904477074 132647387094648922 278598231361785526 81419834704202410) (.w4 164314121067760970 72693122545160758 363740761313317446 159112730854626234)) (.seq (.w4 184300635266028246 211182260069012610 207947101703574682 208086335982212914) (.seq (.w4 158545520323532598 156295185236955690 289431697984919498 159918025399015230) (.w4 163612061226050226 163473131957982866 312509197216555699 8883))))))))
def a7 : List (Nat × Nat) := [(837,42373321047159813058013794711022174256),(309,745941321611744265378468047693489369612347),(2285,1094415467366909990135074480186),(1979,5192923329041157618844477676707979),(1473,22499584908849621551067680811604098314697616246681856610918539),(552,46953349475661584145142880424418228375164335530018),(1176,62267206769941835500077132),(2220,214036369556471800065255461805919113811545239498899466)]
noncomputable def s8 := ReplayFast.carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s7,ReplayFast.get4 s7 0) p7).1 a7 = true := by
  simp only [s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : ReplayFast.Good4 f s7) : ReplayFast.Good4 f s8 := ReplayFast.splice4 h ok7

def p8 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 363037344218686129 312547766022117010 287005368815396681 164594711134931826) (.w4 163612168643217870 185461822664026190 164039788465301269 158828700356124298)) (.seq (.w4 145596988555728022 75790790459853698 110411942004983890 13862971459051962) (.w4 202738534600081418 160518568207782478 163759146717221182 153764538769805714))) (.seq (.seq (.w4 163610729697841422 163469210660443794 71006552392202 165582630787031330) (.w4 164175174481285466 159670638590204867 15697111323577526 351924180662948422)) (.seq (.w4 363037344155633682 142787014689232530 214277814705394242 249743579320914150) (.w4 341643643970724330 3167261530853826 155308716959670226 203300294976410158)))) (.seq (.seq (.seq (.w4 163053213013055434 21924869738795618 21884844845760657 203306380939175094) (.w4 19496830363570734 70551297397286 165582630787031330 164175174481285466)) (.seq (.w4 141515867555004971 362894759845369522 111115444812452414 164596145568942090) (.w4 19496989090059414 85787129180652098 18371230938632154 163612168643219726))) (.seq (.seq (.w4 214277823404779598 250060385616204354 363184038728897061 163189535267554318) (.w4 336294116360658662 140108496848359126 74215012109938 159387501292226666)) (.seq (.w4 138560281515467042 142500810886943170 229337975861349754 103098974249752910) (.seq (.w4 164313472514329142 72411922479780406 185426663983876114 164177742820084174) (.w4 208086722497024462 163612168688572214 163754272119787878 165582673918890330)))))) (.seq (.seq (.seq (.seq (.w4 345019840493163671 74947619568816046 77761506123776002 157135254987677666) (.w4 72410629765275658 160375378287989318 363037344259707346 214277595734677138)) (.seq (.w4 185422364753334850 288625034408301082 138560135427329757 121390187802070802) (.w4 298823246326075762 3167781376034794 85221430578184618 155308712668236162))) (.seq (.seq (.w4 156293978202384462 163050038901151690 75509713944154722 244533759027388022) (.w4 164458294383415762 275071474826250815 75224825464291918 273110203760705538)) (.seq (.w4 163752961969557874 214277595771507242 23718959192805778 250025201244116118) (.w4 132790143238708819 92261758256483018 244536374890666358 153760759209726418)))) (.seq (.seq (.seq (.w4 105068563693673410 159670561216465314 20761049424269706 195139990129805382) (.w4 214277664454153646 163610729822884242 20798798043354770 163330122383301941)) (.seq (.w4 14988639424939102 197951235319337410 238062265764618902 72445638805386) (.w4 311392149264597582 110694490758647678 132506649606293958 158408377783488190))) (.seq (.seq (.w4 160515999737387814 158545520310556074 158264075369261134 163050038901149914) (.w4 111398444582638178 164456112576860714 214277832074135942 154183611498274387)) (.seq (.w4 28366152411189838 336292243457641650 16399754966401622 163189930393413198) (.seq (.w4 235526074698241950 138700980351340434 160795958555250294 102811039563319386) (.w4 287178897414098618 244534347578809974 209071889254650322 156716031708960570))))))) (.seq (.seq (.seq (.seq (.seq (.w4 185422364753334618 154748498610295322 164456112539896926 214277832074135942) (.w4 273106119185207870 287215026744928334 160793089647120973 102813719567080910)) (.seq (.w4 204424382408364342 138700147314330678 158264144085716042 163050038901149970) (.w4 111398444502553186 85784517954834986 363037374225782730 160760577723405970))) (.seq (.seq (.w4 119697871933351502 362900721305845762 274369621333185054 75508851639521206) (.w4 72414452400589714 142780799973397062 164177742940933214 163612168643219918)) (.seq (.w4 156293978202384462 165582630922819530 288622410261926162 159668967744806537) (.w4 163196192355191874 132790139108394718 163752966339365786 158265509888201114)))) (.seq (.seq (.seq (.w4 164458294363885874 248753512821073995 14988639424945614 341643609648468278) (.w4 85790573796068426 160375378204364762 214277595734544702 163050038901150274)) (.seq (.w4 164312621969379938 163754272119785482 145742063961018331 61858440496877242) (.w4 34974341897589178 158545777976220454 158265844932612650 81708447093330498))) (.seq (.seq (.w4 36526250949418790 319410221817466890 141234349718832862 88035531784259866) (.w4 132647387094648922 193874263371878070 163469210640255686 164594702545266762)) (.seq (.w4 207944537603382054 209212656807908778 203306380949787034 165582673918890542) (.seq (.w4 281130994191667506 141233267486820062 75507949684198474 274371785973763786) (.w4 74520502509572466 158264144083355714 263114447929971094 75507949708709758)))))) (.seq (.seq (.seq (.seq (.w4 263539320107765430 163186232440720926 195279220214668070 154886435773420078) (.w4 142818385177415626 145033183776279853 278177152828772382 140255363557560202)) (.seq (.w4 119278399508910214 132789868340250714 154745208658661778 97040870430313654) (.w4 74524857642065526 164175135854758278 208086722497024462 203300294976410158))) (.seq (.seq (.w4 164034561546981722 141655259585155378 92261796746170046 159670561121443138) (.w4 142217506320483306 164038349652830282 158545777976220454 165582673866725322)) (.seq (.w4 145988767933600018 127160639453857890 163189990446010234 163612168526300138) (.seq (.w4 142226109140767122 203306380865114694 154886624803885614 261003713317077995) (.w4 148838606599168594 110694490746326842 335702807594340754 103797533679620354))))) (.seq (.seq (.seq (.w4 363313828406821034 61858921553535266 75509714936077942 35259729517420466) (.w4 160375378287989042 156293973865730514 152212286061221834 117878523655295358)) (.seq (.w4 185422364677837382 363033779443405338 335695171215103634 103797533679620354) (.w4 363313828406821034 61858921553535266 75509714936077942 154744267993194418))) (.seq (.seq (.w4 152212286053620518 109008968365609342 71006868148698 163196089515581730) (.w4 274369621448659314 94367408791162806 160375378287987302 208227073483805138)) (.seq (.w4 156293973865731898 165582630922819530 356422703867040018 203306380865114694) (.seq (.w4 20943508256133678 129694580122128833 251009577716098234 97185371256983666) (.w4 146018122867082454 293177442 0 0))))))))
def a8 : List (Nat × Nat) := [(1500,85737173310047276864283029749486460942),(1776,4178681499903204520496319303098411),(1317,510092956531152879075589464080),(552,631425893486023675344302981259),(1629,34231758886824155778350304197498855469),(655,347128061431411762596615426121101535182907),(2392,24256290571804747671837267178333019969192791786818409703096384),(2050,4178681499903204538527210621468717),(250,4178681499903204543014317440081965),(609,3885810273399996615174147257436774034049268086088884649203066157636319623492921475089),(148,11074705736550343204370767600517165),(2236,37390453323549077464411295316684368743122989191861181271374187197638259373039874128590190863704236074)]
noncomputable def s9 := ReplayFast.carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s8,ReplayFast.get4 s8 0) p8).1 a8 = true := by
  simp only [s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : ReplayFast.Good4 f s8) : ReplayFast.Good4 f s9 := ReplayFast.splice4 h ok8

def p9 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 163473591667065425 142218829051005318 46797433381786182 164177910444664722) (.w4 163612168643219918 214277823404779598 23718959192805778 250060385616204950)) (.seq (.w4 117877892246868409 351919112739422654 59044184624531474 298433846210528914) (.w4 163612168643088954 156293978202384462 153760724844877770 163050038901149926))) (.seq (.seq (.w4 250026000102658658 17637617231531326 16396426375004678 74666217739190286) (.w4 157980100626685750 23723099541279122 235529020900185238 165584005286924122)) (.seq (.w4 209210479161446874 158547156657704806 163614960276673078 132506632488162962) (.w4 163758313492258422 92221377941674790 313780284196850378 203300294978244646)))) (.seq (.seq (.seq (.w4 97605904346190226 235528526978941458 164034342498930522 158545013555398262) (.w4 163754417938306866 214277879362687346 97180564063490626 145036035820163622)) (.seq (.w4 102813174337309814 235526473965178750 274372739461877430 335734073856819730) (.w4 146019376949825338 208931147427158822 209212626731210154 203300294976410158))) (.seq (.seq (.w4 163049399076329418 250024947832394338 251150499814614343 127159754676178218) (.w4 159390078351772702 15974183831145750 351919104160108802 59050253413320722)) (.seq (.w4 298433846210528914 274372528992751570 191765073598942910 152208317591130486) (.w4 164175135854761110 158547135185883598 163754272119788074 164456585033486682))))) (.seq (.seq (.seq (.seq (.w4 268145759536353818 78190796719984866 14993415299205494 269726993610768830) (.w4 158827261436953270 160515961012029602 163754272119789342 165582630911021634)) (.seq (.w4 185426612422774138 157142513226940586 164175174481285466 225253599510826363) (.w4 269444822798634310 281551854589251850 102395033313812446 72693122648969790))) (.seq (.seq (.w4 96620406890107462 132790104624930422 160518568062159522 208086335994140478) (.w4 363037189688071990 185426612437455406 93701001731183146 163612336092811013)) (.seq (.w4 138702453545309842 118680012805310562 163470885585095386 257630428667514906) (.w4 139828761506678494 148133866699688866 133211629833227594 274377167467122358)))) (.seq (.seq (.seq (.w4 142217927188091298 46797433381786182 148833018671212434 119278399508909882) (.w4 162907072389908578 244536439198258326 163612168643219882 214277823404779598)) (.seq (.w4 159918025399669138 201053125246651598 15701127315267438 158829340309393882) (.w4 154040301392694098 207944533313133350 156293720508798382 133071837241086322))) (.seq (.seq (.w4 75790949333534834 135041049651906662 164312905631470118 74804262262482834) (.w4 158549136639857042 164460639597565434 363034569716470314 75367229400225426)) (.seq (.w4 208225969636447998 102287508899435054 12466217816887729 148267994232848402) (.seq (.w4 209351702072600134 163328430207866678 112383233231884322 156432220307137846) (.w4 163186189656856058 75226715307843066 159948445687941206 164312905631470118))))))) (.seq (.seq (.seq (.seq (.seq (.w4 74804262262482834 158270384591409734 273809656425026090 291120333096818634) (.w4 207097514140176438 163754422253720162 213295172617605586 363879767803633474)) (.seq (.w4 115197154218158170 98452257755305790 94648879436204218 281125020698609778) (.w4 72695936031724094 74804262262483022 203300294933418258 164458294485913342))) (.seq (.seq (.w4 75510118802330010 159108783807596638 102250683852855070 251011446097878631) (.w4 337705644275342950 195277957449453310 291119843469758874 119278025910325826)) (.seq (.w4 75367229402845238 207097496959781470 160517460021547618 72695936031724094) (.w4 98486054860433486 246502327494058405 34270619944550410 154886478611424838)))) (.seq (.seq (.seq (.w4 145040077219762726 198797743294195210 153621104087473822 208086722496893498) (.w4 157138235585007934 110696573950300114 75367229402845238 75648712947207878)) (.seq (.w4 281130995079516702 104649401528029766 164312905363687538 74947022702061458) (.w4 208226167243606094 163752906171421226 162908498381314854 3177392349481710))) (.seq (.seq (.w4 349100372952940546 23855564879111750 14571306038136746 133635126551056470) (.w4 208931190412217958 157138145439979318 134058997017284562 163187417773312222)) (.seq (.w4 164319597004130014 363034569716475794 207097496959782830 160517460021547618) (.seq (.w4 98450844681703834 163470026699772210 164457959375834206 20206049735907123) (.w4 34128855958887262 20205078029239246 68187328140876638 33713416666023830)))))) (.seq (.seq (.seq (.seq (.w4 163045554950317358 163467398225667086 154885039865139642 156293720464364090) (.w4 291120290141378506 163330873963254302 164603369789267766 74947022886995986)) (.seq (.w4 159108783807596622 203300294978246430 98450844681703834 80716103255301274) (.w4 23858622896741458 147990444998856606 279438717867598862 195138916596255838))) (.seq (.seq (.w4 291119843464779578 103939091290068938 95633423362756742 157557935419492994) (.w4 363034569716473654 61857130796618262 141235088565801534 93384161993757226)) (.seq (.w4 165583975164086354 163754027162472874 101270498256982482 154047267824542814) (.w4 140670738231658742 158265660253474846 25543908135964575 159391379727651234)))) (.seq (.seq (.seq (.w4 9503373313641498 237786481590862238 140670553572184506 197951235447394754) (.w4 200207493311829522 244539248136753526 209212656807909142 119281560739975122)) (.seq (.w4 146018522253953282 148833065898281182 133070213740431458 124906838121056898) (.w4 164601071899183210 162908623123974162 164312905384667114 163611640365918098))) (.seq (.seq (.w4 74945562407671442 159108783807596622 160516102845568798 34983486052013487) (.w4 246502327464404271 68330131508625418 33742841685016866 246511784990679721)) (.seq (.w4 33988118470395654 330808266036544462 26398499090009630 159948883529892834) (.seq (.w4 114493466654609958 162909602182794442 281128113156459246 72695927263135454) (.w4 164175088714319154 163612168638370254 158264075406092366 356461757904523634))))))))
def a9 : List (Nat × Nat) := [(1176,7600977369117034659916),(999,1281193189496664764986408976037103584651734681984257231750919913138115433415388477776848394203011272565091185922839494720),(2532,3114408099726432977341109014874181897169277192116112048204)]
noncomputable def s10 := ReplayFast.carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s9,ReplayFast.get4 s9 0) p9).1 a9 = true := by
  simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : ReplayFast.Good4 f s9) : ReplayFast.Good4 f s10 := ReplayFast.splice4 h ok9

def p10 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 146021683588305473 74947022619084898 159108783807596622 356457772194666270) (.w4 3173038152819837 355685263132787814 248190563140698194 159958581701181962)) (.seq (.w4 61859106180765554 158827269997920306 200907465564948490 163049351832999506) (.w4 275077913057890886 212030825437925102 138701105105801782 74946365521989686))) (.seq (.seq (.w4 75367207860373602 165586539382772082 214277595735331218 158546984864917582) (.w4 160515999737385386 155344000111286046 188237836207856857 237778471427150291)) (.seq (.w4 103098970078383434 205975547546670878 237362250486716026 11894493444873907) (.seq (.w4 202490728069930094 298405981673822881 124629366245626202 70973234174953558) (.w4 282007576325326694 71150851457620409 110522164868486902 99575121031794738))))) (.seq (.seq (.seq (.w4 109744753219145698 152490226162409665 209351671898874051 106617560754788150) (.w4 110698291875875158 139543794607392866 140528664967712686 140566288882141298)) (.seq (.w4 192323586957969309 191196707853374702 280245618598152118 105063182985660598) (.seq (.w4 324614897654763542 244536052578847854 78606343378110918 188766556139751522) (.w4 134482668571169090 156439563689889562 50876978066955534 235068343803647154)))) (.seq (.seq (.w4 47780753119846814 259458813564977503 47359468354737382 211473491492866) (.w4 10063079397098674 47927877493006534 223667434689462626 133883363731637638)) (.seq (.w4 262127650262290482 221630708568624878 232716268319613917 232744984434774418) (.seq (.w4 155170891336975509 34692931431727935 55106162366710170 152920315750318086) (.w4 296082184280281306 10626047868606853 54959670682517510 71284982248870138)))))) (.seq (.seq (.seq (.seq (.w4 10907497072368146 10947006348989734 33856495120358005 222014674223301166) (.w4 147818677204223018 46619635680480858 293650833241349082 62390854382063894)) (.seq (.w4 46694470156358982 46662631616617137 157141777962605466 2013883445090078) (.seq (.w4 41597293126681606 2463359168223666 151790116431921322 126736759366320818) (.w4 266244810160020878 109885516446895153 239360702830942865 117484202664725557)))) (.seq (.seq (.w4 204252619142799885 55804353559337882 70392539841754 269723578975328966) (.w4 206258057567765802 26389458287526714 271029931967578946 204248766521745845)) (.seq (.w4 13589107110647522 116322571983619290 281092122395479854 67634380354064546) (.seq (.w4 148552947234079014 149397356048358646 128990089336262606 273494467032977814) (.w4 146263022873150918 233696916785793138 54366223434323710 233734566246287386))))) (.seq (.seq (.seq (.w4 87894364930381285 119848354672576623 273530019770441307 254423943563383190) (.w4 311950830129578345 252387022004490830 154462659892418414 17805467699153891)) (.seq (.w4 24003474868732546 210195442864328982 123499617908099306 319513053030192618) (.seq (.w4 18793365050855418 72127835216626 44404458053240754 362223894823344883) (.w4 156715086810648205 71153436916089367 41869404962883374 296606372035895134)))) (.seq (.seq (.w4 37507603864297906 204001212161135830 303537100751311438 161215203340259773) (.w4 296605517544883366 162204690564449138 336829046875162646 75508031387405686)) (.seq (.w4 208364542389061738 85084347147720486 161364582192979806 244536155625038258) (.seq (.w4 158967883068674374 187679172507148706 187115376445298342 187151411222877866) (.w4 127023608695819645 241128619976100214 244571516192096702 303536662536587173))))))) (.seq (.seq (.seq (.seq (.seq (.w4 8516303881830653 206397812607095018 91699173200564654 68900438917845298) (.w4 161921167005910958 309310683529810266 253827754711519661 32304169231912050)) (.seq (.w4 13019096020353778 211520724207390 267051061390278658 285070081425217254) (.w4 303505262271730974 161502102779004526 73403780820042826 159807875592557070))) (.seq (.seq (.w4 285038037706805594 55100648937693034 327433362589286406 327462482363746342) (.w4 216108097900314681 63270136332101738 47358179864019018 305648060097299790)) (.seq (.w4 231589384813881141 61300283937851142 55380203815501838 203866401634321950) (.seq (.w4 162204841005490670 158404997536747978 305651573287748906 237502309369715837) (.w4 151936908932387146 201190353819602302 210336748477157898 162208951458142238))))) (.seq (.seq (.seq (.w4 46518574028886534 155732239390938546 160098142219082790 75367229402846878) (.w4 160234657899812606 256924752819562011 115204107680160350 148831554091028830)) (.seq (.w4 160936382467869398 157421153668629210 62425109892238794 62843001665689558) (.seq (.w4 191619830689760794 357972121676220498 286198841822483018 203722267011390502) (.w4 160234580591449754 152212402023371174 161642968981508454 242284390453517351)))) (.seq (.seq (.w4 63270136225797446 305583666503943898 494271503345454 162204841090947814) (.w4 253575189276856726 242842538363133801 253548852626137342 46518522498585030)) (.seq (.w4 155587078163307559 282393204532872831 119279692243209422 49296452529754426) (.seq (.w4 336434690547843090 203582551543584066 187964164951839962 634823095064222) (.w4 191483620079376498 303079532115334810 351606680759243998 159530905990269106)))))) (.seq (.seq (.seq (.seq (.w4 158967882963944834 162447597920784902 153484773072775386 101828243616114590) (.w4 203440881996860866 162063343307134622 133356497940222178 90569433738842634)) (.seq (.w4 255795287990017222 221736613769057726 16119319603251562 152066974421287006) (.seq (.w4 156716143382567990 164879716563358206 138699159229240990 76497351194249726) (.w4 72973957743708242 162347322172833914 159772352988778954 101826023188404414)))) (.seq (.seq (.w4 205269335618295190 3875037648717302 159530905958420226 160934836251465006) (.w4 193027995790278886 492600679662106 71707943171719174 155587138131003374)) (.seq (.w4 121951509859471710 296887301695277154 160094697842087574 42151678779397354) (.seq (.w4 37511439056963098 160234584939631182 162765132413211046 16114602678129154) (.w4 160938281024950686 294635446038894298 294079715922091962 296890630095831210))))) (.seq (.seq (.seq (.w4 160093860201825322 195560952929391106 186415636077810974 203724143829914858) (.w4 158969519370473318 305866722125353478 203723727218087090 71285244293910758)) (.seq (.w4 188384461998588074 73682652078641382 110693390233994626 213853209953765474) (.seq (.w4 272548558476908574 47331298919519666 188526874386040810 220188488506573031) (.w4 283094976106930798 51441044513298078 300127463481745670 31737276637946195)))) (.seq (.seq (.w4 48626101504902298 6403579342947890 156719209863643326 189228130007089610) (.w4 206533941404702678 297174617628415730 304170304426414438 153057702987764930)) (.seq (.w4 186302588313731462 92116554041990193 75367229386983682 196964397798198766) (.seq (.w4 44684262301927503 80582187418682615 253933115828146406 196972077315073986) (.w4 92150681672027658 0 0 0))))))))
def a10 : List (Nat × Nat) := [(1103,927853682082037836),(1140,1272679131897854954249887662085),(2039,348489190858523276554917520591895103946897),(1964,6612758808042930787699251717808148),(1704,10920940892388331913223),(1479,10994338680687019148168114440323106),(2003,945824880326294207710737735771),(1874,85405495192081340781657562028700057634),(779,347127064185854282708611776673936978329658),(2096,84025030323556756178001926),(1485,15053448488837434228884),(998,717042067247034875237224786031815437886528909888478806119681831634871057489395736),(487,1282544570938049578302874025988),(558,289610893209849136985086534383167585822338668133695612),(1104,12175328519692063703115),(1862,149916136770212030999560367),(361,10709498545500360186783248316317701),(87,10709498542478303937183760668377093),(103,97020503151956368822575109),(88,10749959369583966627278571094384652),(1589,703179262122799320730509189132),(1574,42041724009310459139297625791358386282),(1653,85737802186069159135535417196565209100),(207,96718788228420168441004064),(102,96718788228419618215288861),(2103,63358906378719213324258157659644948356675419836227853887658500101),(1633,58654720838056607027163086196649852938),(77,1427417852832785494763806580031004756855136269),(2125,993166372344919091024853381035786883829988468500589584394),(79,10344660323756169994795865909485694),(2086,9553149385964200776871969224271887615701442146664261780207251379363889156),(331,13577380161131719032880),(1898,275381985783734353019679758822974887707649235067600913),(1949,1342082358482302142110365532194),(257,386129738792618065826908313683706462616480730314932241),(1891,90060105614689836239942463911426670732),(780,1094414559528820122796816679066),(1700,21269960407059959248566075720741298183),(834,8965461421559216024239358136762426),(1708,14758300588606017904779),(1713,2676285449564954092535190009665582540442042385),(1925,10425351676685928838327613555728406),(811,1094397332298956589388226863258),(1848,85405474847763853320523893657592610838),(971,1064705511477221439167201099918),(1997,152334062232427688971657336),(2332,85405495192074388166783060269959741471),(1476,42374274372413433557796921216607838332),(369,115457138711693739461976095),(1482,344407298607785501322305256586176350994556),(1660,871548174630772217252810334239),(539,10993665234052572716058000495952018),(1942,1337036905024555450359948394548),(1807,4259616578595019440682192930960969269904916485),(2216,130217057198757070001125927089494182776441024882663428),(760,9209298469888811231275317724635314),(170,160950945486657002872126947333),(877,90392067782960126124015892007551238160),(1022,1252873002612791604128849043642),(1724,188590163946739767534928615394424422602547916953886779),(2573,111225787599531547661180945),(133,1188499516070031429785988890781),(1329,6283790334340801286691754982433251721640717859014468984670489820117914653187771826217),(2355,24709578386263618194660296165931596194075749195382324338974796),(1737,21924754868621594200471094288053914893586763448349),(2156,7707939609857673055943600302940189),(2197,2513815602356483177230709865066184134032540071351949340818779752732255523069714905728375158783770352595116040),(2326,19083934124627952348488761852963707763151038730134155816091680),(1721,87399337183282834512465033365255995426),(1801,23294912653616656702903314411248909834880261816337),(415,822029969186756512952818941964),(732,6110751314453374065232807994471356602850091146),(649,36224039033443106432056989514270728226),(2153,36224039033440990258461334502673702946),(314,308316378132674590446776813973159925970252493698433068),(2089,1557190589023154328179780586611811899197383781076850663468),(2030,2819537217276025310273875994615822),(1952,2312457168935178961313083401814021),(1520,871547570167862409388467167264),(1543,22838661792004901361580684882292447736186388234298),(1936,5687346167461435865841464063829513053920288914),(57,282280555423358357426630361092),(2132,384635262136101335654532091407897846739681886739767307),(1866,17539447027708719476520371739949898641670313984012),(327,1427402880242771445066329748991670645952872454),(1323,5798348937326841680351830652226769300253564939),(531,526794493034231404819629248367698142961806),(317,658625812788558059534941257739),(1746,66469472703313368936117183832732549256),(654,653420577296863055804599896469981977780361)]
noncomputable def s11 := ReplayFast.carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s10,ReplayFast.get4 s10 0) p10).1 a10 = true := by
  simp only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : ReplayFast.Good4 f s10) : ReplayFast.Good4 f s11 := ReplayFast.splice4 h ok10

def p11 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 131945228673550905 67487042463108595 72558556941586958 270150510785303058) (.w4 154037964860101022 130781087554933194 78885911573762198 156719437805717734)) (.seq (.w4 270185438462675070 28225973265568229 17946574610825222 160655002146382922) (.w4 103552552886145338 83677857977142917 233556192182995138 361629935120354174))) (.seq (.seq (.w4 81143994778848702 75508834457292450 76071891752652250 75790812077428194) (.w4 25409544263241182 199363583949607422 74948607614063050 158969412109667794)) (.seq (.w4 156721443374306806 279301652542037563 160933320223425310 72840315560468754) (.w4 129272350218978990 158691059433279934 207522372258438714 188383212170192110)))) (.seq (.seq (.seq (.w4 292669295892960486 203722266929207934 160234580591449750 289432539791304010) (.w4 244112023346942434 88035097934629146 210338195859900514 158969029816291846)) (.seq (.w4 162061041310539903 361489270535168826 316876191135634974 161644150205514790) (.w4 330251552493081106 209916361356021330 256784479039461158 131803159760673562))) (.seq (.seq (.w4 75507949643565510 197247397534436834 162204841050706274 335874970352816586) (.w4 152916110973014374 81841480226507194 86662525251553694 296885738159670201)) (.seq (.w4 77058742031683854 26394672264577850 161222766760628534 79316533525154270) (.seq (.w4 151790331290128830 31317507955822898 156721443483095562 87189526254653922) (.w4 202738083784495354 164880197648324230 123360408307995870 298828846976929978)))))) (.seq (.seq (.seq (.seq (.w4 73536606066287906 335874956284891450 157562977788010799 232716873741534139) (.w4 54959529275369542 99574068764780279 148551156264835242 115624383014570430)) (.seq (.w4 31319011194112298 237600398792131430 89269077595461486 115655701909802198) (.w4 132928926646867493 90012057424860966 213857032580565090 118820350917023674))) (.seq (.seq (.w4 155166570676297654 154888616475726078 250164512799134222 155172201540818994) (.w4 162343323635618046 229795084971348390 162630923190209821 218218314042774026)) (.seq (.w4 161216650547372214 155025863255986706 58901269694454146 69737240170400790) (.seq (.w4 159249336569106162 154037917742727178 56229301684732350 274798104589174186) (.w4 195418798148097346 158967943196250438 298860899140833798 188383341015404858))))) (.seq (.seq (.seq (.w4 51441753442256539 162626898808476178 160091665719958718 153056754066199042) (.w4 295169599300899318 45530023020796034 15692391018463234 132647378676027830)) (.seq (.w4 210338324778518206 162204841036945198 158682916283683274 203582985425723694) (.w4 188242079541039606 775449010738410 5279015176701194 203585609795183094))) (.seq (.seq (.w4 305934332431111346 359516403041634737 154037917741425874 159249336419558154) (.w4 15974183859589614 88034148819730890 75507949857604874 213857852770813170)) (.seq (.w4 289431277074063546 253685406756968086 162205850320179658 161642973384349106) (.seq (.w4 60734443344041182 331688012894110998 333481123067137897 138876236500110626) (.w4 95921968120145749 75789819773520006 76811120070953050 111262083469480425))))))) (.seq (.seq (.seq (.seq (.seq (.w4 250164512799134222 161782692963358770 161329446140842478 155025833358467242) (.w4 192745880921776410 138842499440122934 159249336520871450 240313936453501374)) (.seq (.w4 6404077580388338 492592096285166 162063918705345202 284087478659777866) (.w4 45820173695656134 194152006040883654 203438446894585214 253685763239384294))) (.seq (.seq (.w4 162205850320179658 161642973384349106 60734443344041182 79169748568838646) (.w4 254146192270073739 316765836130984745 306281693272540749 199637495372516710)) (.seq (.w4 196965961208237754 80020802867546 265649248464212338 187960664662282738) (.seq (.w4 244109914587728142 161221010023975342 78889270100955614 79731341389402338) (.w4 208369761011175734 162204841038520258 87893067733733894 207099996873756118))))) (.seq (.seq (.seq (.w4 129270159893275898 342381416309526986 208507345957230601 203718255426871246) (.w4 155025901957353950 151928831126475994 265370105779130782 342349904169739630)) (.seq (.w4 162204841165002494 153056972979245514 156721443293039042 161606707723438618) (.w4 207101177830380766 90428721872577614 131804310784247906 160237587042733722))) (.seq (.seq (.w4 90989077737968038 147003017934376538 119701565404947462 260720228128327794) (.w4 260755949368447230 301391708592083357 260720021994937114 87893067733733770)) (.seq (.w4 196964891795596618 340237832422889230 121112273172761938 129271250862150134) (.seq (.w4 204007998109057026 160234657944638030 162205691328270758 207698118152099030) (.w4 158688198947445749 87189363196992755 63688629313669286 68893107407754494)))))) (.seq (.seq (.seq (.seq (.w4 34838865743513634 161355725885343354 492592098120078 47647665188577882) (.w4 161786751671141710 286757664267900582 187960643190855422 158967883068674546)) (.seq (.w4 75086132321128698 90991568980610558 126738878008594010 336860088678975854) (.w4 202170542371705322 36242078963895899 336866188677026018 162207078712807674))) (.seq (.seq (.w4 129267836318454278 161639395637662142 36279870257964362 63269380442232829) (.w4 779852306908478 42574398371594254 36244827463952442 25686835759091290)) (.seq (.w4 162064017653961150 121957200653395726 124906825235892378 197248385412435418) (.seq (.w4 120545414933849258 193449577027016482 162204738088409578 78324301544624646) (.w4 42544029593309682 351077475106359050 295198464728276075 153058226974295362))))) (.seq (.seq (.seq (.w4 297033901851182859 33988921660211978 10351006487609350 154746617435719542) (.w4 37370538398650622 67063514721649630 242427124972201610 69315165124887726)) (.seq (.w4 333484759927063518 162629566023409122 138700503624912642 193308835221409162) (.w4 203442003130915306 75301629269658 203722546123835146 202179652112945654))) (.seq (.seq (.w4 242425285660610918 334745913644617914 75512188851785458 154037922036652222) (.w4 59188289514576594 162061152723992746 193162303713256122 289433768186156406)) (.seq (.w4 162345642913637706 203582985428996594 164879716597306546 222899167053944478) (.seq (.w4 86908059867614353 81982264984804122 237217999527412702 160938263893452014) (.w4 193166869272265434 335874751341598070 225808742 0))))))))
def a11 : List (Nat × Nat) := [(892,11196447240429653184937045651497097),(615,2821350558801005115052655225498758236674261036),(581,889376885477650977969088128380908447999383848607456204188042449788256854955360286),(1856,1188498911164399764703177990304),(2376,384636358485353119370071211262083736685827620560166926),(295,792319408243763261820174204960),(238,18270688526749101390451783384541933283948395593760),(2493,5753766506564264160026975235230435705364914192),(2577,178111197095576190377002898187437141691623191970430986),(77,1226136378418402574024441520865879016981068392848513507372),(1472,599233709587250690052830060706),(821,1025070876562590845869977968782),(551,91389333617900277245004661022967038091),(634,329432215763839154083411107790946877718670),(612,2698686930474617314864929152399914223193505938),(422,1508151480004284188606702281630515438688606194612696104965),(1385,169498721456633197581350693936516385648101077982459551854767439877),(2173,18818439423505608690492185541601084147949879042062),(2356,1336496264265518046154507484739587103178694343211658608654),(986,42374030998348936220753929633680056384),(2118,12368785516508901569549605325893787237117725851711056818282269307297710085),(2018,35560905795066663526156988647268220972),(1805,191584050508059075308849917222997840618462742152347744),(2250,5753929842599110439663213831083814839852130328),(403,108807456308923179341512744),(1137,49511222807095151533320543721640156029359615442988),(1852,45197808764502767808294517419156799495),(603,737774545191044673203474072392786623660076),(1425,37388959459311983891087262256879468561),(1818,21269250403868288119553346507018174472),(450,10425440811996272754848836459159566),(1583,1379410630238985985797606363147541704280642268250568384540),(1722,246509330907886956208184447828366091224387938182914384820182323396132864015434861804660178961)]
noncomputable def s12 := ReplayFast.carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s11,ReplayFast.get4 s11 0) p11).1 a11 = true := by
  simp only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : ReplayFast.Good4 f s11) : ReplayFast.Good4 f s12 := ReplayFast.splice4 h ok11

def p12 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 195418956977216233 154745805584535078 202174279036766746 162767546272488171) (.w4 264245593051956506 86634075388056062 81562290197437822 244111825775825202)) (.seq (.w4 81982264984799742 213393372939042 157133592800729022 193166869585536762) (.w4 289433768186156406 162204738088407354 78324301544624646 164879716597306546))) (.seq (.seq (.w4 90991508688934558 242426493561407850 41874133775067147 161217049945508138) (.w4 161082574737707530 87197248673876382 87753837720308134 237219562895509602)) (.seq (.w4 28219165821178226 70375187088950 152911463639875766 155170204295173494) (.w4 162345642913637706 90992535108390438 28259220656687466 73962517326799193)))) (.seq (.seq (.seq (.w4 265646967919018782 161223312061432862 339959926565573090 131521929580579246) (.w4 213852900696328638 205692750830705238 5141559040349914 193307606780805922)) (.seq (.w4 335878848777622906 127442750101590374 186413016144611506 84797113620173390) (.w4 333302419200479678 162062991279722682 193449577061876514 78324301513822722))) (.seq (.seq (.w4 15837827421245942 158686300879529994 294638898153625202 287320493920161958) (.w4 156715988740023366 162345642947843446 161783959983163570 202174279036766746)) (.seq (.w4 81560828996980154 87753287961610670 152076194606321914 287323491809563134) (.seq (.w4 237219661756310598 74945450702736850 242425286559206554 84805342602531246) (.w4 154747669676231194 233419028049891578 162204738088407354 161639395644084742)))))) (.seq (.seq (.seq (.seq (.w4 200626226905158222 267302477101601182 157138136945071814 193449577102909378) (.w4 164880180460460522 331339962558518942 157140688114749774 193308835244611106)) (.seq (.w4 299284815927417322 28077951448188026 205124891425841806 191481511249905218) (.w4 188383341051191746 24277322157724238 162767481840378307 335875915241948222))) (.seq (.seq (.w4 202174279108989286 83530252934488719 156721370330506526 71654090970978) (.w4 162767864062744958 83532537759207618 162066500151222926 193166959486772426)) (.seq (.w4 155170204295173494 24288222784460214 160933423306974538 161783955724374606) (.w4 162204909756289438 116046899601315442 258750839621882022 60739232083812626)))) (.seq (.seq (.seq (.w4 279720674031116738 195563572887360886 164879716597306546 95633973051463326) (.w4 87191098258951042 74945390542262578 156721443245727682 161783646607315422)) (.seq (.w4 127442745806754206 90991710480959666 162626834464838078 81982265106441282) (.w4 160934059082582098 152916158118175998 156721443403273590 127443759419036162))) (.seq (.seq (.w4 85080748923488434 77027321285513706 77478424876615894 213851311558427258) (.w4 305752376134402050 24278378818903294 193449577061880286 162345642985066714)) (.seq (.w4 153058235705136794 158681971390349406 125331691135407730 299846057289911942) (.seq (.w4 152634532879343938 66928125414673790 81982264992403098 47360284467728910) (.w4 211121485849838 6405138561957890 307872586599301294 193308835241073918))))))) (.seq (.seq (.seq (.seq (.seq (.w4 127443759419037050 164880180467927218 162062990973015710 156721443236946618) (.w4 200626239817716214 238594370234290674 279725870941546326 93382242076531482)) (.seq (.w4 152913782987753918 193449577061880166 78324301544756658 145878123180034418) (.w4 134625520225554078 120123245430773786 25267282144200786 193449577160970522))) (.seq (.seq (.w4 85078201978786310 312794013639709162 161782525623337382 222866542482758122) (.w4 202174334940157510 162623338450035011 150661064170869266 285773313556156582)) (.seq (.w4 193166998410435610 188382872871966358 162059318962623054 156721443236946618) (.w4 202174352189624822 95071019134649795 193168643267307350 7538867062674810)))) (.seq (.seq (.seq (.w4 162773249747390950 237643463352586046 100425627655408270 93382242067353242) (.w4 213852900696328318 25267281913256534 193449577061880090 203442007425884194)) (.seq (.w4 123637984641618510 335870469370352126 158688641474564454 96761719941566978) (.w4 17628954373984686 157425225303793982 161222865448540134 100418240205491582))) (.seq (.seq (.w4 162628750116064642 9078119972014178 7670706382243174 359083087439086) (.w4 70375187349518 6685226123727218 307872586599301294 159246051037224190)) (.seq (.w4 153899396585556530 312794013639713394 85084541234905510 193308835306213866) (.seq (.w4 335878848777622906 127442750101590374 203582985431746738 188242088123110578) (.w4 161783959983166698 222899167051060806 65239898279183513 259590823411914730)))))) (.seq (.seq (.seq (.seq (.w4 42573642338869726 16819450606190850 211129855311882 6685226123722754) (.w4 351074541643301038 244109656765696538 233419023717306798 156721443367624738)) (.seq (.w4 161639395644085682 186693971456104086 160658060076324070 42574349934761586) (.w4 138274777877774350 14857346534543870 161782692958765150 154748266633534675))) (.seq (.seq (.w4 210755336094162882 81564656768980834 86908060100268338 152916184011311666) (.w4 335874751378822514 78324301544624486 200626226905158222 194716296063947166)) (.seq (.w4 138419333526128922 161643806790453330 202174356447368566 244113900269508815) (.w4 90997517341629162 193307606886850498 156721443367622010 127443759456129542)))) (.seq (.seq (.seq (.w4 286086807442753714 160938156250438761 299851331535970354 162349525598147954) (.w4 162063231661706790 63407162901471926 14855774338875394 164879712274808926)) (.seq (.w4 335874966060471966 358502718902964582 276022351595897718 161218145229940134) (.w4 305049457352445026 289435795316085166 143766722520487574 6262829168396386))) (.seq (.seq (.w4 312653276345995790 193449577033177578 6685054364489074 161355725820854530) (.w4 261138592179488522 158690247644742054 161783959983166694 202174184781320706)) (.seq (.w4 109855958642106699 159251831945628558 36946242985593394 161364680971453438) (.seq (.w4 497544103003322 5981538985902082 223430304277139966 155170204294910202) (.w4 188238780943241730 195982929171518030 143766722428474786 208111714))))))))
def a12 : List (Nat × Nat) := [(806,6021544244786789121480586968865585577132654652),(675,38734477079361756178551789571597751021160526577704),(1583,37388959446932583498233462260895416364),(2032,404097349659824598570562953861322410321008533273149470),(1587,306322005368209045200911502683619093782853100226772739052011894779203780378383473951690316791295481356302)]
noncomputable def s13 := ReplayFast.carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s12,ReplayFast.get4 s12 0) p12).1 a12 = true := by
  simp only [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : ReplayFast.Good4 f s12) : ReplayFast.Good4 f s13 := ReplayFast.splice4 h ok12

def p13 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 161777844004263869 358249563944976806 194715269564536182 161643128059530606) (.w4 156717363316986270 161077407794895055 41736140832179166 70598564188646)) (.seq (.w4 162488077055361934 60447921675768238 276059386022793410 162632280545759762) (.w4 332640305967734118 24282162634363358 14854623573381402 110694422166962270))) (.seq (.seq (.w4 74945016921657182 194721248160323518 222863789440175470 203582994024699114) (.w4 193168325394241174 289433768186156406 162204738088407354 161640894651109894)) (.seq (.w4 334152105465549214 162061642657107750 193444418650182110 334221133106193738) (.w4 158119738612194161 157566366521040878 193449577189680182 335870469191569926)))) (.seq (.seq (.seq (.w4 334185089666978150 222899167053812214 10627289111405289 334192283622637954) (.w4 151791598345064950 158681971385242098 154745651081061706 162765110900068767)) (.seq (.w4 193312894145992894 156721443374306682 85221391893467638 161639395667154502) (.w4 306849711283574386 360789659018657794 164880768835324614 233419023588725150))) (.seq (.seq (.w4 156721443374305794 161639395667808758 200623890398778994 244679048214581478) (.w4 88174787504053018 79307943433275686 193307782980504090 195418785178654074)) (.seq (.w4 127442462299985334 128566296365828274 202174339229095494 244116640564285855) (.seq (.w4 82404490313010854 127442462369714534 351779439263320602 82404112395734414) (.w4 193449577030813902 208508557043765766 244709698145815978 122799546964315517)))))) (.seq (.seq (.seq (.seq (.w4 208508556979277198 267473892393389455 123081047711883262 278350729572454746) (.w4 298011895952776301 247211142990331906 289433768194282062 298996796380060215)) (.seq (.w4 202738577721074230 91835860602264118 144187779546548642 162069300428473050) (.w4 157417846527430454 97603799918121230 132788124585364894 278318594693206390))) (.seq (.seq (.w4 88175891406328206 193449576995686506 162208788147146970 120548021952516614) (.w4 78324301505039786 244673263833387354 152213716211535430 156721443373650422)) (.seq (.w4 278349737463058922 24287423797471345 278313024008819166 244676794296501286) (.w4 158684118843068906 233417791106123954 156721443364868610 158722872363913714)))) (.seq (.seq (.seq (.w4 152069276675805629 160938255150291434 245239949614618226 47368754215717250) (.w4 245276427702833498 161360493504041469 162772859002097438 245242235464390582)) (.seq (.w4 206260416603033978 160934059035924194 15555248524432758 156721443370897846) (.w4 71144133972266566 75509405684143418 298438639574257342 195559690236924250))) (.seq (.seq (.w4 193448615003492850 41560228679455238 162626804245666438 9504704947231138) (.w4 158120722142141514 15556124765526542 126173522739134850 72838361300533978)) (.seq (.w4 156721443350188542 137012748986419174 123078612280221106 132788124627439174) (.seq (.w4 233422232061810214 162346596444607926 156290426398249462 52747543522382338) (.w4 152773157334618557 72838361300534746 136449176262087186 245237498217304442))))))) (.seq (.seq (.seq (.seq (.seq (.w4 159526417759276386 128568478371484062 346990448686727554 132788124627436866) (.w4 156298088443090470 161642973384219114 162346596401092390 57915230107047538)) (.seq (.w4 96761986226258470 159812342510721542 162064185006556202 267476400667299638) (.w4 151791280472131794 120546441535232490 126175081880948138 199499442115644830))) (.seq (.seq (.w4 193450040920576370 162734875440910854 37226231903888438 157140889947541982) (.w4 19634638692620426 151791284803798270 335874970355833322 202174339237876070)) (.seq (.w4 290562497450971482 38215152417313298 193449576916649018 156717363316986374) (.w4 128567554755333474 161356670862009399 126036509226508354 267475335458393786)))) (.seq (.seq (.seq (.w4 202174356447366966 159216438117734182 91272914949054562 151936278507362586) (.w4 330385276234829294 132509153572751442 199505326418366142 161358144189834522)) (.seq (.w4 37929897869382118 79453465596200002 193307671466283486 152212548170618234) (.w4 120548021952517554 158686386480549290 161640864550167882 5987513126293062))) (.seq (.seq (.w4 161330300916137986 222018350747558950 162060001740531346 75509405815738150) (.w4 193449577067777726 120548021952516614 202179651976367530 297983601636086118)) (.seq (.w4 72276313404806374 325741841129867114 234403082314261654 233419028049891858) (.seq (.w4 156721443374305794 156293823542792690 42157047633612358 245235075671196874) (.w4 248336328901764150 152775420577391734 306319939006960106 132648929103913562)))))) (.seq (.seq (.seq (.seq (.w4 137016107613358170 193446102471741846 195559694465571306 15555248524433190) (.w4 156721443370897846 128568628500304218 70731857203702 92506868867078970)) (.seq (.w4 131100979834718554 92960965914728974 235388086026963050 326304426009887706) (.w4 162346596430450634 120548021914898662 335874884319907242 128567554786662002))) (.seq (.seq (.w4 134898676046537787 34696715362832754 60308236620077506 162632014311002642) (.w4 24285993653708434 62849242355667422 71655134135954 193307709935000378)) (.seq (.w4 162345642985067898 15556425383873962 202179652109668790 30615361411715430) (.seq (.w4 161219523840115866 109991258592448690 325463291054853170 161077940528156630) (.w4 154882716217446926 335870490666144058 75510118634295654 208367815255854554))))) (.seq (.seq (.seq (.w4 162347528348700974 330281600115611250 338267473175581193 99576718773784306) (.w4 365003949650805466 136874386612225090 72275780673931474 120546394128849386)) (.seq (.w4 156721443237596586 138700537931698546 195420022094235746 162347528348702498) (.w4 245245151779951994 161641942588789174 330247290902517362 330280483432244554))) (.seq (.seq (.w4 70968120780001 38212451041608878 339393364614906546 233417756692390946) (.w4 157138188507615746 197247397488824034 97043220731598258 161783646448195806)) (.seq (.w4 257172508962920050 162623278110942962 15556442630464546 156721443370897846) (.seq (.w4 162348177006989682 202174339267498482 293656999987615094 259456700384354258) (.w4 6404996857404022 47254104494375254 0 0))))))))
def a13 : List (Nat × Nat) := [(1425,4564081963131391639025118041702444),(585,6155311965814956681103823350562907350465871902),(867,6133034359817640360544799730130345517279969356),(1677,1557129222121389615169427360118712719434066117549596246022),(1127,4564037388826943144609524759232529),(2241,5731563770830104735012063716277793395822657568),(1742,4564084439011470128684586435444753),(2312,37388594326413052891246867417412239377),(335,294561844006486299234334999517114787683522380683285075026347472338149964664670498986667302169535681011722)]
noncomputable def s14 := ReplayFast.carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s13,ReplayFast.get4 s13 0) p13).1 a13 = true := by
  simp only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : ReplayFast.Good4 f s13) : ReplayFast.Good4 f s14 := ReplayFast.splice4 h ok13

def p14 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 19633577589278013 70375187088638 193444964126491834 152214717047836890) (.w4 162025325212795322 72834070558219814 234266846040232382 33856473649584634)) (.seq (.w4 15558615807885870 197247397488823710 42292674154272178 223988508351599082) (.w4 193308843839789882 120545414873026998 156721443373650422 221979237710107138))) (.seq (.seq (.w4 335870490821724182 116713338749261426 99719689630321266 234543927123315394) (.w4 24278000596357598 33847368303710490 161356589143753906 155168031013151778)) (.seq (.w4 123078612352181578 223988508196278710 122656288165533050 245241092972021858) (.w4 208366784462001526 116923838322905590 328694648174354413 162623329605855366)))) (.seq (.seq (.seq (.w4 79455694681477598 290416448113674446 75509384200654418 223989732260515290) (.w4 158686386480552762 161784101675797930 162207078712939894 195418785340264966)) (.seq (.w4 332601626566660594 162063102779401514 24278000724283870 360926058482307354) (.w4 193308835334399862 162345642985067898 203722546093560306 202179651976367530))) (.seq (.seq (.w4 269167697789161830 195562821361276366 264837345289375162 307167322977018445) (.w4 268319880888519310 96060575303538214 93523778422376586 75227840465407674)) (.seq (.w4 264801812865552222 160655616226042486 25685362721362430 193308835242115762) (.seq (.w4 335874661118317946 161642973415149926 310435471033702002 45952617670316553) (.w4 145034927534838134 142360528888991774 162627083520249378 36381733878829546)))))) (.seq (.seq (.seq (.seq (.w4 259456799094670298 12034994707042650 70375187350850 351069847244177598) (.w4 193449577061884534 161641959771938850 188242079504471702 15555248601895502)) (.seq (.w4 157138188383102282 96767916388493174 283942759842129827 162632319100724322) (.w4 259450618526372330 47358532326199642 5981530086244358 162205858942096754))) (.seq (.seq (.w4 161641740719297030 164879712272062102 15556159059859102 355437322318325066) (.w4 259490913909019154 193449577024530337 70579856919143523 309553276064703478)) (.seq (.w4 36382485570721430 28504260491577350 116180959301673058 89163853991447074) (.w4 210477576022589442 323915195721258842 323486261868045274 159818312285753834)))) (.seq (.seq (.seq (.w4 72277945511256670 75510625421165578 193308835297830126 162208788147148154) (.w4 156721443367621126 203582985431750066 164879716597305674 60451546722014878)) (.seq (.w4 5252623858471442 302977273254975190 161359655805592809 233415154085859854) (.w4 11304331562783234 152913486601855318 295198335672058202 38352110486717579))) (.seq (.seq (.w4 302947590583158742 295198335672059890 156292839959239722 162062991279724002) (.w4 154037921910690270 162764750213028562 152911756022973434 289432548415313266)) (.seq (.w4 335874661118317058 161642973415149926 186413016186295922 164879716597306550) (.seq (.w4 329371755251832478 159812342357363226 155023513836913726 202179652113077626) (.w4 333170872826794342 162346596399254042 230573359779878514 295629262628521418))))))) (.seq (.seq (.seq (.seq (.seq (.w4 156721443364475370 352172298799478 200626059486627146 188242599201542374) (.w4 159535995611451982 161640761470035830 135187807842440818 72270923067494910)) (.seq (.w4 202179652141781402 5559286771061094 152213849467724194 3448809611892419) (.w4 192889788299809246 188383341051185110 204985605636294642 295198339967156406))) (.seq (.seq (.w4 335875704819488406 60451585503859046 152213716277730330 329402308614361602) (.w4 123079686279074230 8208012329685490 91838583611524242 329402712476160258)) (.seq (.w4 155730813624066082 78324301536367794 492776780795242 71844073506126) (.w4 200626059486627138 162204600667673014 164879712316495474 266179828411340446)))) (.seq (.seq (.seq (.w4 81558437612162194 131669380172154970 123642459929912054 153193239409529262) (.w4 128709396262627210 329401058930008694 199356110397178038 85220236664840390)) (.seq (.w4 127440186038620506 188247237763733062 203442256536343730 161642969120312746) (.w4 233419028049892722 152212548052131874 156717363316986170 318146810082528683))) (.seq (.seq (.w4 303364601931567270 162346596395582758 79310249880260934 156721443236942270) (.w4 187959947442459126 313321591389359530 136168096567731034 193448486075178994)) (.seq (.w4 148242607744029030 359100233747861386 90006011250937746 225819907943630938) (.seq (.w4 130956806410800618 193449577129650206 128992271265763686 161328462515603818) (.w4 73542744420589322 225822296026581090 193449577000013354 187678223480721922)))))) (.seq (.seq (.seq (.seq (.w4 128992271265765030 161780163409547774 155591029459195550 216491686845026822) (.w4 227224692961642862 137012856473716778 315187577571447162 233419028049895854)) (.seq (.w4 155590075974095362 128992271265764570 161782619873677842 202175138104809118) (.w4 155029050164682119 495293706994326 295199177529821690 162204724969806842))) (.seq (.seq (.w4 128992133807542598 84975135719625206 242569593276009161 77478734062094478) (.w4 193449577092286562 84800699922190554 145879291392264398 314343204117221022)) (.seq (.w4 209496283554978302 156716147708468614 84939010754023750 84800553849915598) (.seq (.w4 187959947404317118 357267037543962226 503488343771846 234124502243677686) (.w4 209496283554976114 162207078712807038 128992266922698058 355437472644794730))))) (.seq (.seq (.seq (.w4 164880184724097230 158545735021958366 202174369291244046 34833462859566719) (.w4 116465195943924198 319830673302031602 130543278511953314 149397411738358282)) (.seq (.w4 151931902100705690 162207078712939894 128991639856419334 84939830913470894) (.w4 84800553849915598 14848279763947966 162767580500796746 202173158146380366))) (.seq (.seq (.w4 155029050164682119 75508409216998126 55952096036985106 260716379714421386) (.w4 79310331443617158 14852673515751786 193449577024651706 152212548052130282)) (.seq (.w4 208508947843458378 203722451610832466 202173158146380366 160938049045430695) (.seq (.w4 159528530994465246 79316421779071006 155590247772655870 164880184724098642) (.w4 155908122560763102 99293336811670389 79450493417367414 10103))))))))
def a14 : List (Nat × Nat) := [(1881,371174559184520659257321155632459446884331999118540912),(2328,22107821748578590455057488745078777745468640288800),(2152,82210460970970752584089608),(1456,82210460970988894525947912),(874,68009456825647931964358673),(105,4564037388826279003259581237567505),(1107,37819722625587493986261220898308243053956097736721),(2525,1456014024572817742817836485416449689267370135669574147195435988942894)]
noncomputable def s15 := ReplayFast.carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s14,ReplayFast.get4 s14 0) p14).1 a14 = true := by
  simp only [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : ReplayFast.Good4 f s14) : ReplayFast.Good4 f s15 := ReplayFast.splice4 h ok14

def p15 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 161219704537158121 155023496657568806 155167837736870594 202737100208153930) (.w4 5981345423884674 90004688531953750 157140297094073226 193449860567212514)) (.seq (.w4 152216984747841318 161784101714727426 123080669649114782 315151178729723506) (.w4 157559382892290906 99293336811670390 161357955036023486 38070631064080862))) (.seq (.seq (.w4 155172635210875954 100420134425011530 225815604412878694 162345462573241722) (.w4 37406886862067314 136168096567993085 159536751486897586 155867908816177690)) (.seq (.w4 225813714600791910 5986138731642882 14854494717289002 289433768186156406) (.w4 335874661118317058 202597801532789094 162766841814652706 187959947442459126)))) (.seq (.seq (.seq (.w4 226763732493602218 132512507984678262 325035516540685778 79450493442134182) (.w4 24278000722711038 162766841634296090 335874970384930166 208508947842404710)) (.seq (.w4 187959947442459126 159494696278232490 297737928503265698 28781716164511670) (.w4 94087930910409574 194713353921827126 122660883980424586 295902349613009702))) (.seq (.seq (.w4 132790778954451042 197529903327940794 315187753603241462 233419028137973774) (.w4 156721443374305794 202738083784495430 79452675360757382 161782654286630322)) (.seq (.w4 202175138104809118 338551014153295263 162625240992520530 76078286934835378) (.seq (.w4 155022354308468922 345864093772615078 293093509856959922 157144085297826498) (.w4 193308835280000542 162208788147148154 202596362715599366 5563831751874338)))))) (.seq (.seq (.seq (.seq (.w4 123358833076015574 160934101916782374 161782525623337650 123080669649114782) (.w4 152779027425236594 49900525829296434 158545378516210190 49050955473164778)) (.seq (.w4 157140297094072774 162344616464684410 193309157371877154 162201405155902702) (.w4 187959947442722418 96767366720754902 347975400761397734 159246682159515610))) (.seq (.seq (.w4 313358857644085770 100425786604588666 71993837466230982 318143983746492090) (.w4 8656641941118966 157133412191895750 317011611292991490 159808588417933554)) (.seq (.w4 194715093410451030 160654267581533990 25685362721362430 193307641120358558) (.w4 162208788147148154 155590076135707142 204005172165285078 203722451653433122)))) (.seq (.seq (.seq (.w4 202173158146380366 361167750336942486 161190632788001858 56792535386105822) (.w4 159527684776724842 15551494732714414 308010970582680002 136455197805187338)) (.seq (.w4 90004795933138950 152214716982300518 204145458668048698 361207640919574734) (.w4 202597840162717854 162204738088408706 161781507550027810 123080669649114782))) (.seq (.seq (.w4 361318520934831730 159530854463901478 295201556911692118 193449577027543594) (.w4 187678085880158698 159811358733833434 204002925713762330 156721443411924606)) (.seq (.w4 161781507672838658 123080669649114782 15556359853020786 160944349844672042) (.seq (.w4 318420772996715022 225815604445259038 193449577175518738 155589938535143914) (.w4 129131479745894178 128986078065267134 335876203049064102 157564450965098854))))))) (.seq (.seq (.seq (.seq (.seq (.w4 164880184724098482 315222959378994398 367397960300302821 780947528026210) (.w4 295197597087633754 228206514040938498 193307744304042462 202879272220824954)) (.seq (.w4 161784106052556454 187823208527763102 164880137479853270 161039548799063262) (.w4 10915691931304958 122661193173767562 156295872163940806 193307851763687622))) (.seq (.seq (.w4 155168035373913466 208508947872421078 161781683570807190 361207640878290590) (.w4 202597840162717854 123080669649114754 289431594898498890 71654271719026)) (.seq (.w4 30611466952311974 279015603425186282 41909464237672926 216528373306432945) (.w4 89863637311490154 84795013449974950 15833442182173110 162346596430450946)))) (.seq (.seq (.seq (.w4 129129065974273826 203999159358656958 156721443411924606 203722451574136866) (.w4 295905175770829210 187823796929761806 202174352147025490 233416880561263182)) (.seq (.w4 115759330886586563 161357834728311322 36381703954567606 308013019284967902) (.w4 162626774351159850 193312558982959290 152212548118451578 79311937876333782))) (.seq (.seq (.w4 5570153972436566 202738534771265106 289431594898498890 187959947442459126) (.w4 305163678967729578 233417920036278530 202596362719793382 250697433442357838)) (.seq (.w4 193449577179846026 31736841749498062 6834051260420566 18087071787715366) (.seq (.w4 225813804770066690 211129855311882 6685226123727194 307727386782662830) (.w4 153195532856137814 85500977092957578 38215148123787742 315186336113558570)))))) (.seq (.seq (.seq (.seq (.w4 193449576996872178 187818823368514026 79311937876334214 5570153972436566) (.w4 202738534771265106 289431594898498890 187959947442459126 301920862695132586)) (.seq (.w4 319832550236164442 204005206516372854 208508947872551502 79308287043766362) (.w4 248476672113287155 199218710210873502 90145314152194034 38212940510597598))) (.seq (.seq (.w4 233419028014236714 79311306463842822 46379219528912470 159528719826094102) (.w4 155589058066587678 128986078065267134 164880154697340582 156721443337737438)) (.seq (.w4 315222959533920770 357411791743029725 356480314574594 197812567922376850) (.w4 121252491169176470 193168282440247002 162347816201295222 79311933562228966)))) (.seq (.seq (.seq (.w4 72833065605337590 289290775744547178 159812166228709886 204002925713762330) (.w4 187959947441542782 162204738088406442 292989885151256610 308848420519748485)) (.seq (.w4 160935158540738510 204145458644326890 46373172239340110 123361354266119594) (.w4 156717363316985426 128143979884946174 140249221615002486 88033663468505598))) (.seq (.seq (.w4 225819907943630938 159249237821427178 156999572654986846 219200542987059650) (.w4 5983084922872710 162347816201295222 208368081535045862 129129065927612198)) (.seq (.w4 72833065605337590 289290775744547178 159812166228709886 204002925713762330) (.seq (.w4 187959947441542782 289431594898498890 189507664775291014 226276866775125418) (.w4 361671196952302093 0 0 0))))))))
def a15 : List (Nat × Nat) := [(916,68009456825647935319801873),(39,68009456825647930152419345),(2566,172882385639254562817492380640229745344520),(1378,22107866371849717516119771228560579987518457471006),(876,72846082567429069876854801),(2044,99564777813392562852433445233098626033666348277142334386141904913),(2239,68009456825647931091943441),(2081,71032693838007126114795537),(2194,68009456834673277388816401),(1607,10466280488954577646639622945644557),(2569,1617753135467349960793422066567303173233371353877324236927644742410284)]
noncomputable def s16 := ReplayFast.carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s15,ReplayFast.get4 s15 0) p15).1 a15 = true := by
  simp only [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : ReplayFast.Good4 f s15) : ReplayFast.Good4 f s16 := ReplayFast.splice4 h ok15

def p16 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 89163592268719741 82828725688404110 19353769151105534 75229004391841798) (.w4 70863247527839842 62700305766750218 293093823317084026 57633975085244614)) (.seq (.w4 70967936222774 193308835249985822 162347816162497914 208368081535046870) (.w4 129129065927612198 72833065605337590 289290775744547178 159812166228709886))) (.seq (.seq (.w4 204002925713762330 187959947441542782 289431594898498890 153905383784519282) (.w4 189508794205545034 116187576834952618 57502476148347366 295205826338948986)) (.seq (.w4 47359872134744038 187819905700272618 72837867339714134 289290775744547178) (.w4 159812166228709886 204002925713762330 187959947441542782 289431594898498890)))) (.seq (.seq (.seq (.w4 308857358463735410 226239268656583930 64247597616376011 75508409394074086) (.w4 156288996061283150 262269169540335170 219200551536101026 367395215504639738)) (.seq (.w4 193449577058474270 187818823368514026 79311937876334214 46379219528912470) (.w4 289290775744546838 159812166228709886 204002925713762330 187959947441542782))) (.seq (.seq (.w4 162204738088406442 292954700779167778 63544888614298186 248472059369293426) (.w4 72841075772424382 5562895479801126 187960647485951570 233417907196202410)) (.seq (.w4 156751022851166722 49470582273153789 152214274759138198 203718925466014022) (.seq (.w4 32589740750640806 57493851856504170 348822742098977002 47359657386385674) (.w4 70375200588078 62700468823859554 187678072990402210 157561843811947738)))))) (.seq (.seq (.seq (.seq (.w4 189367038937862582 164883182637094138 162204737926403294 118256597879559794) (.w4 285631360677384398 201472606037936226 121248303640911799 160655165209124790)) (.seq (.w4 160935046805785798 219482018237321594 48486485031454454 159249345060865794) (.w4 14988553247855086 51162752104071622 305190959390593370 189504950341278714))) (.seq (.seq (.w4 159535158044595462 193308835245400094 162207078674142586 187678188949934598) (.w4 156716134686594266 208508947887625854 187959947442459126 160906963088774770)) (.seq (.w4 357407539725408586 121252491080439278 155590247801624094 164880184724100898) (.w4 234158166120273118 194016345170581781 157417232415135566 160940269603590414)))) (.seq (.seq (.seq (.w4 352550393942234 159809838514505278 187821301603571294 225815604445251738) (.w4 251995242655585658 161784101714727426 202175138104809118 209635383596651894)) (.seq (.w4 209490854657858414 225815604445252094 5141554960209502 23151508034357610) (.w4 356772344435134 153193247863144874 251999786589163866 233419028049895562))) (.seq (.seq (.w4 152212548052131874 156716134686594266 208508947887625854 187959947442459126) (.w4 216637324891066878 193872287810394390 101686999625833326 79310245659350394)) (.seq (.w4 90005856587024838 311105141310851434 155590256330743810 128425644815226494) (.seq (.w4 208508492641273954 49474138600575346 162208951201239546 208367579038946678) (.w4 187959947442459126 118537660510310918 344881594011421874 112524224132876722))))))) (.seq (.seq (.seq (.seq (.seq (.w4 199919657396670866 265367146670659118 158406268873806338 119281629258387710) (.w4 84798724179167686 75510591126181698 208368214684277010 161782688665638262)) (.seq (.w4 155591029459195550 161190134618329606 155023548372814122 160943842893176782) (.w4 159249336498460482 16114929910092270 155590243544011010 156716134686594266))) (.seq (.seq (.w4 75508409276764670 157139768922937618 208366806024264190 187959947442459126) (.w4 215514805115229810 6686591918212658 289433334500894366 164880150256750822)) (.seq (.w4 153623650009322718 193450642246013238 23296007982750186 68862781585555470) (.w4 67487252917719346 118998470845865762 74945665427114434 337421162796615770)))) (.seq (.seq (.seq (.w4 209490493837090710 280985906731880230 189368073968095710 6405683881251038) (.w4 47781831143522314 156292934415753414 193166873618490954 162349525598279030)) (.seq (.w4 187819905693978854 208368077253838114 164880184724100902 234121607361008862) (.w4 16119371034337310 15697098311930286 156716134794600398 14993418640922226))) (.seq (.seq (.w4 161923430569418782 160906877230190950 75506871629456226 156288983176388850) (.w4 219208029209690282 193307817205376666 162345643037234554 202597801562673382)) (.seq (.w4 161784106052556454 162064953923540638 234121607278039534 156716134910330898) (.seq (.w4 245943684276655730 119285520725512630 156295872163941158 162345488343045498) (.w4 344073873988327026 39060526651482313 160942717526677666 48907765551932978)))))) (.seq (.seq (.seq (.seq (.w4 67344243240272174 307733133306171738 289433768147359830 46237013152829954) (.w4 161783972904507006 52571187983095454 161498486456390142 286473358869465114)) (.seq (.w4 153058188452893178 199927082595754014 114778034065708586 140249221551169246) (.w4 75507958273739206 310652221992278026 140249221650913538 199925721914477050))) (.seq (.seq (.w4 196966068672468522 109144510042153522 15974183965495734 153054439120900354) (.w4 162486393287286814 72411639147598318 286475995895629850 162346596430451094)) (.seq (.w4 208366599742362106 164880184724100902 97152795005228254 162063373514382902) (.w4 202175305602631718 272118898554278158 289325779770090202 124062009539763633)))) (.seq (.seq (.seq (.w4 89722436012413438 344070725653826978 234127311066439709 63261657923520654) (.w4 162622182881296566 251999481839027534 156299660367569866 151791284803802482)) (.seq (.w4 155589938535014434 204005172019533014 153196718255968510 97463070849567950) (.w4 138418062204145150 76073158762498130 16119371141941766 187959947442459126))) (.seq (.seq (.w4 15697098563850770 90324453018505722 56512782396883129 157141504182522078) (.w4 124625801370473958 90003919533574594 161501136483453434 193307615342952894)) (.seq (.w4 162345642985067898 156716134686593254 203722451653433122 286476124851999310) (.seq (.w4 197674505154434674 272116283976651058 221877574722060574 192463078987468574) (.w4 162627113595901270 355581895068295066 362090574554802226 0))))))))
def a16 : List (Nat × Nat) := [(1113,8301935647662100807697),(2145,21269960407057238427525618662044172295),(1488,50059129796823532983501646855755666866752541925515),(351,103678037014040560727392107663645285487648657000849411665184522268),(2035,495228004653162390992512712721),(624,4056907820163778126941579045511185),(2572,14454511301247674322526274017494608967910685033205660927590107248763586256649178311393964349805651067099343236837792894696110054255084310697313907826117656629592071)]
noncomputable def s17 := ReplayFast.carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s16,ReplayFast.get4 s16 0) p16).1 a16 = true := by
  simp only [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : ReplayFast.Good4 f s16) : ReplayFast.Good4 f s17 := ReplayFast.splice4 h ok16

def p17 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 46237013118494769 162766867580393126 156716134967484366 211473457807362) (.w4 146023976973041838 148833813177241446 307727288060414050 305194039023703418)) (.seq (.w4 152213776479095234 161784101714727426 202175138104809118 34692140182902134) (.w4 317581313071976694 149258877566651634 162628032751669022 355573322576892414))) (.seq (.seq (.w4 46237013159651154 79310245655287462 347841445027712618 5981345548538362) (.w4 219198824944697686 148832726550519842 307727288060414050 305194039023703418)) (.seq (.w4 152213776479095234 161784101714727426 193308676338423454 354207243875979758) (.w4 160653309718764913 159248735376839178 242563769241642622 221877561795878070)))) (.seq (.seq (.seq (.w4 162064180854855006 193171357787693422 204145952457560390 162766867464130814) (.w4 156716134967484366 6122087191478274 90004688531953750 82830903242461318)) (.seq (.w4 307727288051763290 161784106038531874 157139309332469406 202598737772618210) (.w4 187959947403792614 84800506791793134 48063502893950802 159248735275386938))) (.seq (.seq (.w4 88878431957624446 161924379670289982 319160027078137458 155025902016729565) (.w4 228669404076906986 73681033738520065 136173258973584862 193164911067468282)) (.seq (.w4 90569433692182306 79308162548566494 253794066221305450 162631193732776958) (.seq (.w4 157420758432949102 162066096300435294 88878487856161134 84803491633371490) (.w4 82835060850894674 75507958246477958 69455906912929550 211130065164298)))))) (.seq (.seq (.seq (.seq (.w4 6689826173419522 307733133306167470 129833015419019746 193449577024522446) (.w4 162345643037235690 46237996733370598 208368034261438970 164880184724100902)) (.seq (.w4 202178144579949790 269020909584681411 162068943921418718 202171650506166766) (.w4 199924213487735094 111967231418241058 269024672084725710 162769268428182906))) (.seq (.seq (.w4 269059624417433202 139827606012760549 111960028641561278 202174326354022350) (.w4 318425178564956470 151931064438037594 73685311549542894 210057098856698382)) (.seq (.w4 48207458258460126 135605112100552978 100419576069295974 75513790779165126) (.w4 161355945140094514 70392576807322 44404243372779442 5981547412394330)))) (.seq (.seq (.seq (.w4 219207952036603550 286473839903179178 204003926630012710 164880184762242686) (.w4 187959663959672098 289433768186156406 161923125511131650 352309861393437030)) (.seq (.w4 38918839800631266 75792048777405730 307304414076406602 162063167272195558) (.w4 73678315131048430 193449577029634050 195418956977215978 161923357302134198))) (.seq (.seq (.w4 208507341575623014 202178144578899298 352303801201530706 143100744808206306) (.w4 161355846142068073 298439601531719650 197248385386352094 193449577002506462)) (.seq (.w4 162345642985066714 156576874806056370 208507341425280254 210056871241387362) (.seq (.w4 161505993991034967 12741666911880294 305230597739977490 39200319278748137) (.w4 3174137747932226 66505706994472574 224269957533345414 33570836831736338))))))) (.seq (.seq (.seq (.seq (.seq (.w4 100420173062932930 286475802705467882 156716134792364458 13585945973298802) (.w4 87930498275411162 199500159451210017 75509470114813414 193449577076165058)) (.seq (.w4 195418956977215978 202178144578901430 75509636503017306 157138175509079558) (.w4 161788757311169070 162207078712939894 14997285066314246 202174184619315646))) (.seq (.seq (.w4 35546800001881946 256498709196111930 202174034149710750 2467551322905066) (.w4 67207942517620906 217658147310569335 206538580047503042 186694027318336166)) (.seq (.w4 202591711277814238 162208788106643318 210054380204003658 157137638563845958) (.w4 162067960397631218 14988725297153322 202174184619315430 243689209653008111)))) (.seq (.seq (.seq (.w4 96906756814347114 3171625192068326 162345642947712638 202174184619311530) (.w4 134055522313377626 248759736549286019 143064581285552258 124486120303560810)) (.seq (.w4 197247556478635762 233419028049893598 195560703783014914 120548021916211034) (.w4 54964399708246514 5989574603248126 14998994394611714 156716134785290686))) (.seq (.seq (.w4 133601364880856690 157137514133263750 12604351675731298 159530974795209242) (.w4 151928509044431130 14997285066313958 12637359446364666 256081964188111337)) (.seq (.w4 202591711277814238 120546411308716250 161923447549661682 305161595908591974) (.seq (.w4 12603540959598210 353190206048242 295198340011065358 72129627308889370) (.w4 156292930226164242 162203019860842222 11897070293163982 269724816070608410)))))) (.seq (.seq (.seq (.seq (.w4 342487360119832746 161923125508768170 121638678437630310 12600087687399506) (.w4 97039844759899862 47644563988742154 190074987044078926 162765106504473358)) (.seq (.w4 198657005831393010 197249678191693406 206534568527597246 54966220550902270) (.w4 87890563630956882 162207078712939894 195560703773577734 156716134792364458))) (.seq (.seq (.w4 208507341525555034 202178144578899298 87936197848143698 76071573960986325) (.w4 266637864124092906 162207078679121650 161640684160618942 256494133923255922)) (.seq (.w4 75508027112095898 55245767229771454 492591949086902 151794389929624906) (.seq (.w4 208508557006544930 252977149471823698 197247539304011278 78328579220639198) (.w4 193448451647541686 50596151564373346 161923357302131138 193307585408209254))))) (.seq (.seq (.seq (.w4 210340918903510450 2644997946151430 77477183703028201 132787849705626082) (.w4 151791284809569886 208507543394261482 188383349612024338 134165547558572622)) (.seq (.w4 266634496869732014 3171505013067506 195554931262430110 33570836778126690) (.w4 155730813462053290 204005159233331150 233132343247670959 202174369382074338))) (.seq (.seq (.w4 151088343662565094 63687005679981066 154891898888458726 91699843215593954) (.w4 159530906035882826 34839908509651434 230884773863433586 248758370426491358)) (.seq (.w4 69454146206762158 492600536662982 71707942964101126 153619768395761646) (.seq (.w4 77479709000535422 66504551487703138 353559738650994 203863283612323502) (.w4 2643795038770854 0 0 0))))))))
def a17 : List (Nat × Nat) := [(2035,60452637286735497444818961),(1016,748663581277362718690571391737060270760075),(2168,321790327504060459818325629545795581411735468782043150),(2433,4523487433363145453551470701281297),(477,386129738759151977266888255332034602549636961029726222),(2080,667029874845996181002516586442356631363660),(624,37056287290324391504081856698704560145),(1467,79613963909267987588866136040169301468263526193271414995241123549330371084320),(1754,1287441954647965186270406110846077613381127701036008430029187926294559),(2396,55706456147479878124732451279774089547352107801492698250574087990204259671929465619169308),(18,2797400728721544717718103014081620367541939693511577043311153880218164690530138638180890965925869390305902499077439206115530373692734409212059328522)]
noncomputable def s18 := ReplayFast.carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s17,ReplayFast.get4 s17 0) p17).1 a17 = true := by
  simp only [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : ReplayFast.Good4 f s17) : ReplayFast.Good4 f s18 := ReplayFast.splice4 h ok17

def p18 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 197247539337429065 88175680850697238 162061608239695978 50596666840781238) (.w4 193307903172612446 162207078674142586 195560703773577734 156716134792364458)) (.seq (.w4 208507341525555034 202178144578899298 87936197848143702 3166776197709977) (.w4 160933320118313634 236235199549084138 352622546821255538 74948732069809894))) (.seq (.seq (.w4 122234221752158322 193311107249539178 162208788147148154 195560703773577734) (.w4 208507371595301290 286476090443107682 141656256072095346 210338195864751578)) (.seq (.w4 72698271209328994 198797743297335806 162346592107040366 286476090499207398) (.w4 156716134792364458 155730809212180082 87901013476054870 164874330751930055)))) (.seq (.seq (.seq (.w4 334470833735401474 127719367355470262 161360218506072414 143070409587363198) (.w4 75507975467371914 142078611337055710 133071244670997990 162207078712939894)) (.seq (.w4 14994510548898310 210336958943924670 120548021915423074 210056871357649394) (.w4 133105162138097478 142078306407622429 195417952012408294 210057064560268726))) (.seq (.seq (.w4 254390129167470311 72973558148040686 251577466847952902 162064129311577322) (.w4 226096194532479566 5985567606643122 298437926423955538 162207078679121622)) (.seq (.w4 156716134657495270 286476090429477194 161181484554195474 150240792991302502) (.seq (.w4 154886530425752630 72979768652136858 46518685790573038 152207776231661042) (.w4 161918938033623538 241897387989733734 72977333601374701 259876803039299602)))))) (.seq (.seq (.seq (.seq (.w4 241857375898772090 161923447793193474 161468465678979430 244538767152972866) (.w4 286475802865107898 155730813462053290 5947184494744082 3166759155730410)) (.seq (.w4 138697819273757798 61438001906911330 352338615040675898 162766871830795790) (.w4 193871892574834406 151932116781828274 210057098805972678 342489430488190306))) (.seq (.seq (.w4 233419028049891682 152212548052131874 286476090499339698 156716134792364458) (.w4 71283719633344114 39617699613844770 162208788147147230 161923357302132966)) (.seq (.w4 33530873218928998 138421408097308626 132648456587776046 122515718157437010) (.w4 195418957006312822 51729769527055798 202174184619315730 244499576610035490)))) (.seq (.seq (.seq (.w4 161923125510866962 145777596158251366 161355532579972325 156299643352846734) (.w4 199501409286691826 132648886035613082 122515357380186638 5422840867397042)) (.seq (.w4 193871879724536246 196545814583645566 233419028049891550 156716134794727938) (.w4 342489555030185394 208508947842535954 202178144578899298 197254488657792071))) (.seq (.seq (.w4 132648800185161254 136453157659936858 195419906193952174 120548021964445110) (.w4 72698271413668050 156716134785290750 352302143415719538 9642831075807630)) (.seq (.w4 134619219395544454 188518284413177622 43140728346318310 156294772873560134) (.seq (.w4 311944645275885006 3172282483675726 349385726142252134 208506267740865466) (.w4 193449577027016482 162345642985066714 286476090499339698 162764484002382250))))))) (.seq (.seq (.seq (.seq (.seq (.w4 202174184619315646 3309175951887431 110554234210691090 14993492677038610) (.w4 202174184619315646 152911575314762823 49617856799080723 162210308393603382)) (.seq (.w4 258641811902894426 161360368787984485 258610956690727298 213850615773728902) (.w4 156293892119272934 157134765252482402 307872591039634334 360922862995841594))) (.seq (.seq (.w4 161787288618992918 233419028049892722 161641650534420994 161923357302136782) (.w4 158410495135125862 73401958821366854 134900990876258814 14997285066313958)) (.seq (.w4 202174184619315646 147813665236390218 74704829616438 158543020463297038) (.w4 162060637552451058 161918937908580866 155730865169830246 124766087815566610)))) (.seq (.seq (.seq (.w4 134901248573112614 195420022094366826 156295816386254626 120545032653182330) (.w4 161642973524465446 202174279108992974 162622170004619559 160937653740053794)) (.seq (.w4 268888585861146398 143064581102833070 75507975456755450 157137574130683358) (.w4 193307710025831910 162345642985067898 159807875623622066 110559749051978234))) (.seq (.seq (.w4 120548021964443978 202178144578904762 349391571737546491 5988406560493790) (.w4 233417756837478402 286476090468405762 156716134792364458 110554131407771250)) (.seq (.w4 157559735231254858 161500848760989475 38105862566121962 68618968176988685) (.seq (.w4 211396153119210 310961110482616698 202732414543403110 269730459738381434) (.w4 233417756561834154 161918937908580866 126175275148972390 79451223507146110)))))) (.seq (.seq (.seq (.seq (.w4 75510204544785882 208508557041274558 162351449709811934 193308843955393010) (.w4 342488051900813086 315435488393105854 160934479954642922 122657263279999186)) (.seq (.w4 223989800957315170 136174276875719994 195559694494668150 159807875708293618) (.w4 342490847779164666 312795431008799814 190489262094067491 243836900691609062))) (.seq (.seq (.w4 161078979744958838 126179458623016438 142219284355026998 237360609737510422) (.w4 298434211600339314 211520737576258 6127043728572418 73396865923874986)) (.seq (.w4 241155939258405274 134907639485105450 162207078712939894 14994510508659206) (.seq (.w4 342489460509577662 120548021915421766 202178144578904762 147847035905806075) (.w4 223989800966098622 162627096376845362 241158524645869630 162346596430451198))))) (.seq (.seq (.seq (.w4 286476090499338470 342489460509573546 137014308052996502 159811534756581854) (.w4 326063121814984306 126034507798222373 193731069108620986 268889634029637018)) (.seq (.w4 160937499388612014 120545775644115034 342488051900815142 162346596430451134) (.w4 202178144578901430 161356666758145543 237077210578225198 357125252924641806))) (.seq (.seq (.w4 161502781530379730 79316035195838530 135745669324542454 233419028049891698) (.w4 156716134794727938 120827903633200562 135782661878125042 268883023936425373)) (.seq (.w4 208505009339307558 343302786686588282 16119371031448394 496139595619026) (.seq (.w4 295196987096502750 284084309104730170 203718912672731726 290557481995802262) (.w4 193168218014945042 135781442110166394 0 0))))))))
def a18 : List (Nat × Nat) := [(923,628946688234205632313603375250),(953,347130056003651429884621943474750078861458),(2370,45309372122786723088351968273148191028821470281772),(1035,39880896781361594893425726072180416529),(2482,4908939878285660659880311414415436),(68,1307299139450298812371778641925),(2433,60452637372337975225319441),(2064,5172613684756604790080434588606603),(964,104913069475682925331967819847152541602809445534585145489713627153)]
noncomputable def s19 := ReplayFast.carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s18,ReplayFast.get4 s18 0) p18).1 a18 = true := by
  simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : ReplayFast.Good4 f s18) : ReplayFast.Good4 f s19 := ReplayFast.splice4 h ok18

def p19 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 161923125511130897 286476090499338598 143591566383191666 272401912075063694) (.w4 158404739799259170 775448962897766 5138771609584906 160933423409995754)) (.seq (.w4 208793059831648242 152212543875652074 193170421506577842 161919878554261142) (.w4 148834281338376550 188242079558600802 161783959983166698 286476090468407518))) (.seq (.seq (.w4 143663961139254650 220746933087831309 60737084863086738 45816260976640098) (.w4 60769159586452658 147565964597075609 160937477718746594 132928870707824318)) (.seq (.w4 238626499810236254 162208788147146738 195560703777772026 269306018272579838) (.w4 143766091176154482 188383654436737158 223988649972142670 193452420300870150)))) (.seq (.seq (.seq (.w4 143663961139253010 79172995546812893 45815084147609826 223988649972012702) (.w4 289433768186156406 161923125511131650 202178144578900326 160902517776524806)) (.seq (.w4 3450458692985926 153193235212603830 203718912742330958 233419028049893018) (.w4 161923125511131650 202178144578900326 326762059238936830 161780163193282621))) (.seq (.seq (.w4 135745690645505094 161641959801034102 135786943882010574 151927203205814749) (.w4 142504843925590542 152916214052622314 161363147828663811 162626941741107202)) (.seq (.w4 198239393337249494 156716134785941950 134619099262685714 133915437590842798) (.seq (.w4 72484055744850 124629065480872226 79313861941725274 161642969118221830) (.w4 326727016475860942 162207078679122438 127019291195971186 197254230860040370)))))) (.seq (.seq (.seq (.seq (.w4 122514279386779094 208364271838895654 120967979681911286 161642969089381750) (.w4 348722763763621838 159245634429458997 90848572168540654 88878371885748482)) (.seq (.w4 109567474088872410 158122693573808654 221740805746790670 151790249609596442) (.w4 162767576210939938 156292741174726986 88037198312442242 90005345509902490))) (.seq (.seq (.w4 136449906402200278 132788124627443162 193449645795644966 202171822387040774) (.w4 161075174537333039 346715708278248014 155166703801536942 88742156938711278)) (.seq (.w4 50459111993969702 162631936840763394 135182547433883790 233417756739442134) (.seq (.w4 153056663744618530 120548017620455954 193309775776256346 92819120274083134) (.w4 133211685675274230 268883135623532922 199499442115644830 162346596432549670))))) (.seq (.seq (.seq (.w4 15696896507449842 342488820733380910 202174184619319246 110270998404697919) (.w4 110307728959276050 80429714972877 202174034361393374 50454868606654954)) (.seq (.w4 91130889139822815 161506707069668530 162624369241031690 193308835242777134) (.w4 153056801183306242 158120988575338826 286476090429476342 156299432701269618))) (.seq (.seq (.w4 45113110464469551 18936955403698182 298013420495639870 164879712302472118) (.w4 11894124050979098 193311888820469930 233419294299198842 39055132049871078)) (.seq (.w4 206252960489578639 269723579301298178 235917733556850918 71151907907376870) (.seq (.w4 233419294179132634 226102392320853971 70439115074896210 293228161357514226) (.w4 161364255661822354 121531457792580142 162203793030057790 155730998141587686))))))) (.seq (.seq (.seq (.seq (.seq (.w4 85643531340156258 126174536482363614 119699765813251466 136449906402201290) (.w4 132788124627443162 193449645795644966 152913701462675974 135751948377194942)) (.seq (.w4 156716134910338566 190076162592970354 283349935247001102 36385500645755422) (.w4 188241422461380602 8661525405831422 295450773512848586 249040738972407770))) (.seq (.seq (.w4 54960104701106598 153056650719724746 154747038318661882 252842712676866983) (.w4 22872013241653578 162207078764707842 22911196101806082 227784241292575377)) (.seq (.w4 235108530840312139 54965426150773326 66507570726109522 72130928601137802) (.w4 126877197398380814 15696419837908434 136449906332602618 90004602613469562)))) (.seq (.seq (.seq (.w4 132788124585364894 223989800979204482 155732393971484878 233417756739704182) (.w4 156716134794727938 153060761142891958 202173544669980166 138981337508325046)) (.seq (.w4 101691281482516994 15697158575164614 492776855241162 284080473568121310) (.w4 207244685694146406 193168218014947938 162208788147148154 156716134785290758))) (.seq (.seq (.w4 342493420469163446 188242079548909238 82688211663393358 115057824261183090) (.w4 241580573848839306 496637811820650 295203253453788710 289432548415316154)) (.seq (.w4 161923125511131650 161642973415149926 342489348877918158 164879712300635798) (.seq (.w4 84801875669915294 16114921455948214 153058188452893178 49755569711843530) (.w4 202174064288400746 101689395982402923 213852917899398342 58618917448290582)))))) (.seq (.seq (.seq (.seq (.w4 162623312529266674 161498495027583830 59322554341723966 774655379441254) (.w4 6122284754468870 60448806431948970 208794108092291794 289433768149321930)) (.seq (.w4 157566070158463490 135746274696299798 188382816993743354 82688211663393358) (.w4 138984796024015358 193311682812520118 348718215393251846 160933423217581485))) (.seq (.seq (.w4 203718912559752886 233415647881270938 161923125511004194 267298199314174310) (.w4 45810157839910590 289433768195593886 72129634601373926 337569601242468702)) (.seq (.w4 161501136306112874 269728071519895998 56224637386817714 193309535356655326) (.seq (.w4 152212543823484282 286476090463162874 157139575619921414 39061217051383018) (.w4 162626855901661030 78330713955310162 151790056277742006 3453005641885190))))) (.seq (.seq (.seq (.w4 161641955471856122 281934408476860366 256217499382679554 215122213926280558) (.w4 70379547853314 206820046303199410 66641788602588275 152215412895449534)) (.seq (.w4 210197849209640882 206820046426803954 267337080665609978 124766087758941578) (.w4 162768924795930730 209634392546414186 161642969118216546 3453005650272206))) (.seq (.seq (.w4 342489628008452602 162343216307049702 71283719563351666 72973554047062482) (.w4 152215752097071562 3453005650530834 342489628008452602 159498918231083310)) (.seq (.w4 215827705176857446 23297811747377422 493957764679026 294776849122918406) (.seq (.w4 203864559234915934 156576874774991066 195417681416099762 223988508244252498) (.w4 192515682 0 0 0))))))))
def a19 : List (Nat × Nat) := [(431,18943669397946887595014894172955017221),(2321,581892271101415465799544832017),(1408,212293189167627684530835400503881612382019637240639854025787047965),(783,40376213064431719454112511943107763575218313199645),(2103,103674521352737290158544469784238264928464623304491195026095874060),(2371,17677691698646082201243682271000579626583501843637963827167264),(1769,956073124460647783928916523053787346549821775703019798604545879492532393467969565),(1618,2576148302032574060463542218539015),(1483,318540520957798792492278072833138797936657),(2338,68792051972030319658762491761185267729),(346,31607403960761890608024188770216196124701933256748),(975,2698718240108258134420739185593207906567864462),(587,596754201698014229459582156817),(24,42014378526149767384653841),(1528,115457101809206640400670811),(1899,40047050280834707643409650487440580613),(1468,246509082048942354478865773345934891428275124950036306039768902663628691984786755425495515141)]
noncomputable def s20 := ReplayFast.carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s19,ReplayFast.get4 s19 0) p19).1 a19 = true := by
  simp only [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : ReplayFast.Good4 f s19) : ReplayFast.Good4 f s20 := ReplayFast.splice4 h ok19

def p20 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 193448610665535217 38212455204328822 161781705123369438 158127502965446258) (.w4 189932677548937566 72046121392126 233415351413445074 162769315671511554)) (.seq (.w4 193450513331195498 124766087790530274 193307877441607142 162347111797036466) (.w4 38251161449600626 298016405595824257 157140529128872718 72046104351974))) (.seq (.seq (.w4 246788053295272402 153621555078694786 49047725684621950 211121306927666) (.w4 206962823961970678 206679596773613754 120546570222506202 193450513331196434)) (.seq (.w4 75509384216646134 195419901902654938 188242560546968050 216104584708658931) (.w4 283522772197113858 159530768549217690 239190128305312270 161360450364050118)))) (.seq (.seq (.seq (.w4 155023535313584774 162207078674142962 157138372990669278 161783646505602802) (.w4 124766087801801802 161642969118217702 188242079547724294 71150446671664362)) (.seq (.w4 294782290842681346 275464766096479994 161223780206972834 73149968089562) (.w4 191482061005722030 239188285676263162 162627070717532478 72132182834352650))) (.seq (.seq (.w4 161502575194867722 188385286459294782 233419019453797606 156575264152952866) (.w4 120548056328902438 129835300333229906 193450513310224754 124766087806127842)) (.seq (.w4 124484595598952574 107456884213353086 129554877544204402 161923391651123702) (.seq (.w4 193313392210022758 210340918903510450 107494426603096366 150805147280022501) (.w4 231447762576539706 129835300278830966 82687228134756722 286476090468410886)))))) (.seq (.seq (.seq (.seq (.w4 156716134646747638 107461819240223234 193450801135948254 2499376766582854) (.w4 15698910914749193 160659932530802850 151785563743918754 209634899285712930)) (.seq (.w4 124766087806127858 195422998657308134 191619951074547366 107458104130870774) (.w4 82687228134756722 286476090468410886 160933423311689082 193307890351804922))) (.seq (.seq (.w4 221736780354393714 246648205889444826 192036305050207598 209635002364528514) (.w4 162769320012221794 193450513331195498 161642969118220474 3453005650272206)) (.seq (.w4 162204737926402526 107458104103478790 202174356344215386 211293279127427) (.w4 72129477095784894 151931081662861710 237079598637977302 191756891766196934)))) (.seq (.seq (.seq (.w4 213433033464422586 210197849209640774 134620203063775762 124766087801805022) (.w4 3453005650269670 342489628008452602 286476090499208566 286616849357412186)) (.seq (.w4 193450801135948254 269902597654517414 279860900166044969 265509408669633054) (.w4 151930978641317722 360081702305204250 15702415764166778 245521416928563502))) (.seq (.seq (.w4 8657097349598934 75056752427574 304916876212109322 269869925861889250) (.w4 195559385294246106 213434764230726014 210197849209640774 134620203063775762)) (.seq (.w4 134056097823398110 143766516317490570 74946786441889890 161781696565546450) (.seq (.w4 156716134793412706 195419902037922306 82689693504180722 204145952602788358) (.w4 231410788235416142 362610617636552878 159530768513697154 133634881762042042))))))) (.seq (.seq (.seq (.seq (.seq (.w4 239189213528004766 161364204176218706 204002161240769158 134055737019539410) (.w4 157137514001139810 213435236715008530 210057098844769898 3453005641881430)) (.seq (.w4 151791284803801566 161923434748647914 286476090499207526 82689693556348530) (.w4 61161075242994671 71143773406828206 41307786476717870 235394154624122882))) (.seq (.seq (.w4 16115552815358958 159530768513697154 162627096363995666 360365664093016286) (.w4 239191215122878058 134625378505136722 213013470889184622 94508897977570854)) (.seq (.w4 77480078407569090 75507949643303718 197247397534436830 193308835275542874) (.w4 162207078674142586 195418785178259974 202178144578901430 82688052755763582)))) (.seq (.seq (.seq (.w4 115759537036005654 296012624209054702 162626993258300426 196687939493761518) (.w4 210057747472786274 100418562445872482 204001293771677550 197252585855194774)) (.seq (.w4 233417756739704182 156716134794727938 153060761142891954 85501303460403034) (.w4 202174326400820742 45820938305444495 236545012583831190 129552820361171473))) (.seq (.seq (.w4 161923430522884598 82688052878840166 239224715702769574 209632442758273245) (.w4 360398155608298870 217375830506539809 326731075247213930 78331409684174486)) (.seq (.w4 115763084828021174 193167127027321534 162204587631908214 161642973415150086) (.seq (.w4 82689693425672142 342487957193953558 38782165411076007 158543084947966954) (.w4 101689396219022118 15978633551613126 6405739936022986 47645921198407690)))))) (.seq (.seq (.seq (.seq (.w4 290276036925392206 156292938897498310 156575100953501730 342487957193953558) (.w4 161919878554130342 164879656485458278 326729331465590430 286476090499338742)) (.seq (.w4 193168106277246810 41420865580634630 214415825017570334 160658755912408442) (.w4 16819880097284610 774071218670402 6403747046424578 269726130185240766))) (.seq (.seq (.w4 100420172948774082 213854803366842862 186694027313225786 45820023379794530) (.w4 360363276188325534 193449577061878122 152212548170619370 161642973379105274)) (.seq (.w4 210336984751218638 79169533823619426 210655336447806446 236514380781659153) (.w4 15696875228305054 161506449386281539 143774097123910522 75507975436046182)))) (.seq (.seq (.seq (.w4 134618364813053406 223989732265759090 210057098844769898 236514286440222050) (.w4 213010911138484662 233417756739704182 156716134794727938 286476090499339698)) (.seq (.w4 156576874942895730 213044652348737838 341782654838706669 75505673333573154) (.w4 159529750823240126 197248557206014658 129552820347021314 164880184763552246))) (.seq (.seq (.w4 189649557499352346 156573735201215718 193449576958990170 161923434748647914) (.w4 286476090499207526 70547190724105842 66781130284015486 153619931524826802)) (.seq (.w4 268601394429759966 121959769003599874 72693217056068022 124767595356819502) (.seq (.w4 213434420686557714 210057098844769898 193449577061880162 162345642985066714) (.w4 198809010 0 0 0))))))))
def a20 : List (Nat × Nat) := [(2560,599230384266442949284970340491),(587,72845160104106446784135185),(1516,54283892188227572160261379314283489705966667393297381917218272771662443544593)]
noncomputable def s21 := ReplayFast.carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s20,ReplayFast.get4 s20 0) p20).1 a20 = true := by
  simp only [s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : ReplayFast.Good4 f s20) : ReplayFast.Good4 f s21 := ReplayFast.splice4 h ok20

def p21 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 82688220106921905 208366604037329402 286476090429478694 213474037339723378) (.w4 327988718818107445 72692104645125346 202174352189624850 16116708236502243)) (.seq (.w4 291371795904403058 126036509122041434 268177579844636118 193170404115155450) (.w4 195418634883765622 208508947840046518 84796726957247842 332215764476463638))) (.seq (.seq (.w4 153617925715202526 248587728297989746 332078760281048826 337560706365196246) (.w4 155025854641279454 353048173670109582 193166998408076754 233417756739704182)) (.seq (.w4 120546411300196866 90848636524103886 162344212695156754 283245161769178738) (.w4 90852016799026714 248618955999977331 60307931757092918 115062004358512642)))) (.seq (.seq (.seq (.w4 353048173791479214 72699556503561442 84797109242892818 193308835241068722) (.w4 289433768147359098 153056663744745986 79310507570431274 327993645285844486)) (.seq (.w4 286473680991490378 115375725945754106 156291276594681317 157143913664155778) (.w4 344355808549868918 132789657886854657 156291594438643222 80876590274086))) (.seq (.seq (.w4 162765145113956878 15696677617999346 327993645194482102 155732393971488690) (.w4 162345642947843446 161642973415149798 162060637646823374 202174184619313454)) (.seq (.w4 96763656904415155 100419709151021438 193449577081145442 162623935227136383) (.seq (.w4 90852682624733454 48770408143718578 85502948418987694 74945016880892710) (.w4 59885160873269182 295202725273863594 47359657384805990 162207078712939894)))))) (.seq (.seq (.seq (.seq (.w4 188242603534914054 79171054318589162 44584769306954950 160654083081447229) (.w4 337560216681779726 210757066817735434 89300223501866862 193307710038153150)) (.seq (.w4 79170581869827450 54959464673905862 205694120763655930 84796726926704786) (.w4 5988715581084086 162200060597698562 161639528820319302 203722546122137550))) (.seq (.seq (.w4 213433338425315558 342490847779164666 124345361579282691 74946429960785674) (.w4 276763013270931546 120825523976080998 54827974427315815 57919345788651490)) (.seq (.w4 162765123894445810 210897310351691366 47506154372530182 286198691448030538) (.w4 205692707719419694 241576055542847194 5982891641997050 193449572628496386)))) (.seq (.seq (.seq (.w4 195559385228058658 46524191971152370 326728287669129726 156716134646747614) (.w4 164879712300634626 202175915491006110 78325138962153571 87754692419323030)) (.seq (.w4 156431236726200718 54405976428972114 156290537923353174 295203734648194806) (.w4 57350803569836546 302094721768424806 352077840713070 59883803443396622))) (.seq (.seq (.w4 5981547272011954 16116708263143442 164879712130241006 203442252277556294) (.w4 162060637526626806 161647457321552174 233419028049895374 152212548052131874)) (.seq (.w4 286512511785832954 83253476749289313 259178450937252110 195560703774362030) (.seq (.w4 93382001512224990 130259784710032030 152917807371192830 195839241057377479) (.w4 210338599598885338 238624996640493262 308996854501544458 135186266831917486))))))) (.seq (.seq (.seq (.seq (.seq (.w4 193166976670044686 154041826281591002 25267281888875006 24282128110129406) (.w4 76496792960180174 74946936738613854 75508409206381142 161920037321119678)) (.seq (.w4 203722546122264934 162345462587658742 78326582170293626 210475620959488362) (.w4 153058579371202394 72046153074051 162765132465510998 84795850854436082))) (.seq (.seq (.w4 16119143409456498 286471898579011786 75508409227744690 156716134691051454) (.w4 223988649972142670 193308843839787354 71294169190733426 161363147857920338)) (.seq (.w4 237217905273537926 223988649972142670 193308736459969810 162345642985067898) (.w4 156716134658543846 286476086044856798 116609982539601522 135183019806885250)))) (.seq (.seq (.seq (.w4 355292848213926854 159535944032394166 154041826229425522 79165621182333386) (.w4 286476086044856798 161919878509565362 186415537320694118 494400171999234)) (.seq (.w4 47639650557035854 203722546123841734 161783951416431106 213852917889698598) (.w4 193449847616116086 72981448011448667 116604541864579562 202174352189624630))) (.seq (.seq (.w4 84797083448288355 12176097188583262 193449577081151674 195416418643022342) (.w4 152207754909262946 6409811382698442 289432333531414542 295198335672059890)) (.seq (.w4 191198095049430246 203581727032549318 24282128187070102 156716134793945038) (.seq (.w4 34702516498044530 37091760649339870 218781345683669862 152638406883484050) (.w4 255659077532985414 138418594798577494 54257155837987486 75226474666334906)))))) (.seq (.seq (.seq (.seq (.w4 100278516415926682 210760825020818974 120825747461969666 205838577562359266) (.w4 29484665062628046 42434536775024862 211301669471778 47498917352636418)) (.seq (.w4 295198340011066690 164879802494948582 203582993913814982 193308835249329814) (.w4 289433768147359098 154041826163233282 162064000438043082 153052789682668250))) (.seq (.seq (.w4 161497008919480522 155591261422165966 75509404669678866 199499343384747482) (.w4 189790866168289502 162346596430452150 160935733877346814 202178144578765490)) (.seq (.w4 28820714494137619 40744557358817530 296896716117967790 158548569604162602) (.seq (.w4 77057990535221518 233415488945988966 202879276539515162 161781907159193258) (.w4 160934101916784286 57780429375603378 29486116622107594 634145523040262))))) (.seq (.seq (.seq (.w4 289432827620558162 225542805321875914 151786835037978930 6411512323051742) (.w4 162208964067917838 164878612805391574 156716134686594270 108583830992557682)) (.seq (.w4 161083249011662514 115767653657317814 193449577061878462 301216724167233754) (.w4 27132070792594158 154601043850367457 154601262707413291 161218106628577454))) (.seq (.seq (.w4 104500821691796082 47923419106314914 225539781664903390 44121415208338246) (.w4 492583356924086 200059797882602822 295202974422472242 121108562326919182)) (.seq (.w4 193308835282096474 152212548052129146 25267281879961882 46237992337346814) (.seq (.w4 202879276510548474 136451358144665254 187959947442459126 160934101916783090) (.w4 5675 0 0 0))))))))
def a21 : List (Nat × Nat) := [(2330,4868122486363055661249892842864657),(2012,2832524072428686450520887927529783952300720270),(607,40213893496144781344185898631647289390),(316,46953349565508259820196050805054861265775230304300),(921,104912968999142290571300944907977252130014060665962195366718341196),(2035,7379472325039008088081),(352,21595767963451669935360802717024118654185063357757521065459758),(2328,19184049042713544335471353839150000202948468581345600519807020),(1348,4746591463123973190278685055614993),(204,93696104730989123407757334),(2140,98613201812099972979419754991979235812608397728526631117276587725647323037700),(771,39548630384383958742185746694946250798),(192,3638184995963743426664345410877956670713625304698103535268057839229785337216594485684782839808004),(1098,4861894602104101270228418922361783749200764972),(1418,21376903655267339878311456695971688361122827960337)]
noncomputable def s22 := ReplayFast.carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s21,ReplayFast.get4 s21 0) p21).1 a21 = true := by
  simp only [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : ReplayFast.Good4 f s21) : ReplayFast.Good4 f s22 := ReplayFast.splice4 h ok21

def p22 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 202178144450975273 353138692363819 27101159913489366 301288706706182438) (.w4 51159058474010209 228072888841865094 42439162436853898 61291371640194594)) (.seq (.w4 44966523082311270 7247982798241802 151794574575206610 160656488234293738) (.w4 202597801562669774 16125057618482822 136449945056252410 187959947442459126))) (.seq (.seq (.w4 24282128060322302 161497399755481038 61018923851159154 29063646455202706) (.w4 293093608462031186 42432543922520910 351858805507618 43841069841055750)) (.seq (.w4 187678085998516714 202879272258442910 164884582810064550 37089041923249374) (.w4 32160378238960867 228072888841864622 42439162436853898 61292496887154210)))) (.seq (.seq (.seq (.w4 353215990269494 8936832658243598 151785645339902210 152216426473920114) (.w4 202597801577616598 347838932510250630 154459885418779214 361871536483795998)) (.seq (.w4 8805286542114870 105908153502598370 124486124598528114 254251268706603418) (.w4 233419096775530038 347838928200077594 162204737926398410 160934101916782374))) (.seq (.seq (.w4 75509895459701426 208508492616898834 203722451653300742 189789435992150606) (.w4 37089042052355446 28753392117027310 74099183179996478 5992387763570714)) (.seq (.w4 202737018667860022 347838932510250630 88710847652626890 242564619645167230) (.seq (.w4 153057917903900266 129868105291729098 55522419048523581 70388115643262) (.w4 154882879432099006 296894916614626394 84798298993002522 254248885153108406)))))) (.seq (.seq (.seq (.seq (.w4 160940441281430558 187819905815872178 347838932510246178 162204737926398410) (.w4 225815604399901126 199642735109278002 162347055991951854 203722451653301626)) (.seq (.w4 189789435992150606 116187078485186162 87330285260803303 90567062937340334) (.w4 193871828190040502 162628565369914399 37088994994756118 152214716952286618))) (.seq (.seq (.w4 16125057570902298 136449945056252410 30615362284884450 116183716550742446) (.w4 187959947442459126 25267281938682354 24282128060322302 37125682541040110)) (.seq (.w4 87189539144928821 84797100621503862 300971755266838966 159245599906533906) (.w4 41166628052865506 16125057471419606 161219743006790138 164880184724098278)))) (.seq (.seq (.seq (.w4 160654259027252446 160934101916779214 202178144578765490 96760555947590803) (.w4 161216049266102762 90004456453770470 75508349098200934 208506753155143954)) (.seq (.w4 164880184724100898 79170629113812190 154042135429846390 25689537302303198) (.w4 286476086045774294 357552906098284146 157845581296403890 156571463112393518))) (.seq (.seq (.w4 29486365690627682 212869374083466 47503869450059786 357694937416271178) (.w4 159812368211976390 202879272258442454 161781907025368742 161219704357066398)) (.seq (.w4 51309726154268387 228070866132472154 296744996350270706 153617921365053930) (.seq (.w4 136453277897658854 204009604533389522 164880184762242686 187960643212346658) (.w4 152212543875652074 156716134658543898 25689537302303198 159816160456937942))))))) (.seq (.seq (.seq (.seq (.seq (.w4 278207372127835762 272406417604940301 779023359739442 6689834674094082) (.w4 240315006172594346 3312362785415098 203442256425452986 193169038458950134)) (.seq (.w4 162207078712939894 161918972268319238 148833869076828518 130293899824534002) (.w4 350339012424834493 96761990524241946 136453200588246622 269306121271314642))) (.seq (.seq (.w4 492591952627234 233422133175715146 16119143409459234 24282128182350330) (.w4 159816160457331198 202174334906600230 51621218546684250 265644116178967597)) (.seq (.w4 42152829889610718 135178359864230686 72974447298548086 162764058594841066) (.w4 197952197437360830 201473997517819486 123218095691210202 203442260828428070)))) (.seq (.seq (.seq (.w4 193449422438598074 154042135400749546 160938100531200458 160652626940068530) (.w4 100421075143688910 120829101724339594 202177891175829110 212169545123259)) (.seq (.w4 350225658683000702 161357757624160002 193868843151068542 99576551283037690) (.w4 123218095691210202 202738534771266038 120824708012119710 278172578625556826))) (.seq (.seq (.w4 16119143409457642 24282128182350330 159816160457331198 122656442784355954) (.w4 14286167232519907 285064171509848134 268883741209857630 193449577032521950)) (.seq (.w4 161782619951010306 324193766391125618 57774622557931206 209639099622429202) (.seq (.w4 225963750667522318 216676279257335950 196966884627253622 154042135391049082) (.w4 208506821806196890 151933001513242950 70551523103994 159812368152076530)))))) (.seq (.seq (.seq (.seq (.w4 191198550205468902 160938255073218342 202597840232710834 278172376830514818) (.w4 286471941529734558 202174184619311562 29063204175910367 57496226858601602)) (.seq (.w4 161220984295203838 28641013280965547 61010708402340666 57774622340482866) (.w4 47501550167719942 197812568012293454 189793499189289158 115900871601361382))) (.seq (.seq (.w4 162207078712807954 202737083031163398 208368081550120582 162065434956992294) (.w4 159531670567719390 51728157798405746 151931884856610026 54964872130664786)) (.seq (.w4 347841758408802474 191198550337193250 16119087574884386 88036176047575546) (.seq (.w4 202740841123089822 79452542216640126 162065434956992294 286471898579010266) (.w4 633749471729266 293093509691548354 56547468740991466 20196218273857929))))) (.seq (.seq (.seq (.w4 223991918398083426 136451667244814834 202738534731942098 233419028049893022) (.w4 161918972277756418 162059958872904038 202174279224591066 218679361679330718)) (.seq (.w4 268879390407983465 161777749380894502 162207078799319422 267868180129059262) (.w4 75305814656278 189930010373069022 289432548415316674 161918972277756418))) (.seq (.seq (.w4 162059958872904038 122657598303830746 188242079618502966 164879703687632106) (.w4 285741841150187590 350058040134010134 156574405169317914 136451830651359578)) (.seq (.w4 206400247754852562 233419028049896130 161918972277756418 162059958872904038) (.seq (.w4 155026086754190042 164879703687634658 350058873328572486 129414341954439194) (.w4 267935141847699810 0 0 0))))))))
def a22 : List (Nat × Nat) := [(825,1064701279203835119287196180622),(562,579416391760863130972403892241),(1348,163141400352273308166309298032200488102405618410971143),(1913,673468700737102220180366393352),(1976,91056864290347437821765398649083625489),(401,344181789218251288238176329735),(1553,91056864290341997138982689677670227975),(2030,344181789218341369576572461070),(2224,745937832266481640562546378498605913874446),(1903,3673291951968646267885296291906526140282250981838135427233338839886506683211507318790)]
noncomputable def s23 := ReplayFast.carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s22,ReplayFast.get4 s22 0) p22).1 a22 = true := by
  simp only [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : ReplayFast.Good4 f s22) : ReplayFast.Good4 f s23 := ReplayFast.splice4 h ok22

def p23 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 136451830650445273 152066957250336550 233419028049896130 156716134794727938) (.w4 25689537302303198 155026086636232654 161642973408599778 202176074407679198)) (.seq (.w4 54254303959622339 162769191035539922 156293759090236526 161781907043851738) (.w4 193307580971286662 16119396812526970 24282128182350330 161645747805950462))) (.seq (.seq (.w4 219868798155035870 776253278852450 206393753625493910 156574405256221202) (.w4 136451830651359578 193449577032648914 187959848617316870 115902244778776178)) (.seq (.w4 60446753547683594 45818271166693546 313072198568186186 218640719887799526) (.w4 289430388125798710 156716134658544130 25689537302303198 278208999975755726)))) (.seq (.seq (.seq (.w4 213852058957979845 188236573361897474 45815084237657310 193449577071449758) (.w4 161923125511131650 27062991773569382 159530665574338858 10767317864882402)) (.seq (.w4 5981555864044774 70383776890886 357685784840832326 204000142844698866) (.w4 94088042669872770 354453100526506246 195560841257095666 208509480459243866))) (.seq (.seq (.w4 193168411293587234 152212543747462518 156716134658543898 25267281887564254) (.w4 95774199584333774 132787188309101466 162346596509485154 195560827210929778)) (.seq (.w4 161783478987461106 193449860352905806 161605011279254022 199500421479994590) (.seq (.w4 104500821507774122 159815907100659390 161501222312675530 148552130958300786) (.w4 127026709601781906 248307241130330290 313183675538538766 162767743707978214)))))) (.seq (.seq (.seq (.seq (.w4 271563298362036578 100279199351245582 161359905057998938 121249497484041106) (.w4 70731794288046 71425613235429666 188241160517386246 162205704360628594)) (.seq (.w4 187959848808026550 96902697871544910 43881081866228190 222581305077077505) (.w4 122517981643737178 129559185605338726 364585331970740670 233417894276431874))) (.seq (.seq (.w4 136025739723870726 121246087249856722 164879703687630254 79169632797004278) (.w4 162204737926398410 286476086046167550 34699222287619698 75293072753838)) (.seq (.w4 129979001286105246 162486045398733330 155027121711157658 271560077235128946) (.w4 138707547421870862 100418562462256542 124767595280795754 123219779232142822)))) (.seq (.seq (.seq (.w4 164879703687632306 162345325120263542 199214685863219482 162063369017300514) (.w4 160935742637408986 161781443245572786 161496759807844282 202174352118190586)) (.seq (.w4 66217891328919754 64248821682079730 162486350342849382 155027121711157658) (.w4 232438285119982194 352342759673634342 75790202052743014 193447485349234786))) (.seq (.seq (.w4 96903844739355142 121250257587212058 202174347802643886 159808588696426367) (.w4 251683330271022690 122514279386781186 136028681923403226 134620155811137746)) (.seq (.w4 157138175587844098 311845259694905834 142922658329730033 159499631127896134) (.seq (.w4 290704408462303902 156289597146726794 123219779388380646 233419023756890438) (.w4 25689537423151622 208364808618578390 286471898579011794 157142126830488950))))))) (.seq (.seq (.seq (.seq (.seq (.w4 156716134793937354 202734768083243522 255201767374919302 138521808210822574) (.w4 142082897832644658 74103250605117166 160657742332893122 24282128163078862)) (.seq (.w4 121254088647971326 162764316445839862 56224637386818406 16125057645748362) (.w4 157134743782104058 161505783538321610 255268789370950138 159810976486860869))) (.seq (.seq (.w4 30615371084662194 225531986299261150 56224637386817714 46241209428813470) (.w4 121246684390822386 193170923849451730 233417756739704182 154041826163105826)) (.seq (.w4 157138188345606602 160935733980105410 161497051870200498 290377961993478094) (.w4 51163014233656750 193449577027798442 51057293650366982 161360398777132841)))) (.seq (.seq (.seq (.w4 151226397896415390 232438285109367194 122656954120085030 75789502000074466) (.w4 197247397534828642 193449577076034990 16119143409586394 136025739766076958)) (.seq (.w4 4433374787211742 51022109215364530 187959848542211438 43844368523530830) (.w4 286476086046167550 199255269005529594 133637415788545385 133914548490016926))) (.seq (.seq (.w4 75226474666592406 99574833268853546 353344878617698 210338019798877758) (.w4 203576878029018842 51023419205687934 193308835275542874 162345642985066714)) (.seq (.w4 161918972270022886 96902556249297254 152067597199675162 120969834978940134) (.seq (.w4 164879703687630578 162061633801098878 202178144578765530 203865620096126747) (.w4 193311936248747754 161642969087808006 286194619829523678 188245596937847266)))))) (.seq (.seq (.seq (.seq (.w4 164879716639379826 350049836717380098 72973558334817726 364589334988001810) (.w4 123215797760098786 75305809282586 136031890240119166 188382061046206194)) (.seq (.w4 4719737589142758 96899098756585086 160938263662891378 161497008793518798) (.w4 162207078674142582 154043350871380474 100144383570452430 153482552620419702))) (.seq (.seq (.w4 193167148446715310 161501003232646522 136870164652168998 202178144432099806) (.w4 162765123959030451 99580343725920746 286475858534928890 298433846256144878)) (.seq (.w4 96902710899839346 280881513350369758 129412482340166309 68470580485524854) (.seq (.w4 364025152493916534 162765123681715722 76072699231938254 280844718271039578) (.w4 4153935605858994 188381305300254726 4438262587266278 202591758372634754))))) (.seq (.seq (.seq (.w4 156716134784897250 286757565438959566 62841094635586282 233417920046235650) (.w4 239994520982852098 122940267199798982 75226509162647262 5280716071309534)) (.seq (.w4 193308835112623918 152216426397898106 121250098745381370 70551547351538) (.w4 162207078679126306 136870164584531706 286471335976702430 345868367302919931))) (.seq (.seq (.w4 193166156364844230 79450944478975350 94226804617946727 123220354970880082) (.w4 159809335881302754 79449269389043302 154043084617355742 208507517617905614)) (.seq (.w4 26256292724673910 233417920046235650 133596979786224130 122375328744281614) (.seq (.w4 133810275316601202 20205306424656265 51722236230837982 150101494317254042) (.w4 138419531266986394 185043026 0 0))))))))
def a23 : List (Nat × Nat) := [(2590,40047760281557755495869201239367573580),(1764,703197092819403426235039326213),(2065,347127231252141425218022803432910584168590),(217,871548174630763209503598452753),(1147,7379562415179604262929),(1995,21594689081351233845966538722622369819400398577689484155150353),(2457,2654086800376499681026304230556356386070028334),(446,39050514736452732383806353296140369937),(950,10912533124896006749997707732271246),(1411,4497612502835776100532929165670551617847754941664876436106433542937695142431368054277205393661981)]
noncomputable def s24 := ReplayFast.carry4 6 s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s23,ReplayFast.get4 s23 0) p23).1 a23 = true := by
  simp only [s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : ReplayFast.Good4 f s23) : ReplayFast.Good4 f s24 := ReplayFast.splice4 h ok23

def p24 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 364585332114919129 121250098749837594 233422231915529754 162062978210402070) (.w4 161645747840549558 14993492606001110 198692319052108282 150103968393138705)) (.seq (.w4 266631383050293658 286475858502291294 54961689462116846 135889168488267778) (.w4 161641951145692914 153056968682577878 202174184619311530 331091167064529679))) (.seq (.seq (.w4 272824459608921838 122232830195994450 337987119308414362 243689248271310374) (.w4 193872034250559978 161923151143704078 155730959483605350 298433846256143734)) (.seq (.w4 123219779317864938 286473075272913406 162204750927565298 249607922655925874) (.w4 161360304404103614 201327938800263258 156716134794728838 162765518891191670)))) (.seq (.seq (.seq (.w4 161502167175865870 291438323883775354 133635113553434113 272824459728857210) (.w4 126034507612491602 122373541854776710 342774358576008602 193309002751217250)) (.seq (.w4 154041963601794426 43136403218567662 233422231915530162 162062978210402070) (.w4 161645747840549558 202174352118587350 164880193489638927 158122942897000938))) (.seq (.seq (.w4 157142513226941978 202174279108860394 352265834959254 159536626800730746) (.w4 352200338583657914 193445256181780458 161640705635455494 298433846256148438)) (.seq (.w4 153901393683747186 286473075272913406 14994957223794062 161924542773006782) (.seq (.w4 133881233606775142 307304384024350770 134620203082649566 142500579200765919) (.w4 162767601896854030 193590344630865886 135885805435950478 193445595470041598)))))) (.seq (.seq (.seq (.seq (.w4 154041963601793542 161640705640832974 202174352118587350 190349250508785403) (.w4 267755109832530342 97043272228606442 133639181126930842 135886153258049214)) (.seq (.w4 156716134823432702 121250274959888666 72484070688282 121953124833632546) (.w4 119841778893393766 75790811939801170 193304858142641630 286757565475919650))) (.seq (.seq (.w4 202174356418269554 277185994572596883 96901937811884814 59180859180124370) (.w4 161505010437132646 122656812151541110 62845308063516770 161642969132242294)) (.seq (.w4 162345642914029526 280810565818586738 25970943542362538 316592018887609542) (.w4 193449572736895186 286475858534928890 208507341530140986 233422231915528938)))) (.seq (.seq (.seq (.w4 94509030989433638 62845308063647850 161642969132242294 162345642914029526) (.w4 26288852908709490 54543948089991353 268602364886189466 151791284769590894)) (.seq (.w4 54961689463034362 158407166625120258 150805181755102810 193166903795980194) (.w4 119841783188622686 75509895308838994 193304858142641626 286757565475919650))) (.seq (.seq (.w4 162064172237001074 286475248528065206 333729914475319790 14990120947227046) (.w4 79313741717377374 162628311995716990 162065714126852286 200345941469102774)) (.seq (.w4 193449572711862670 286475858534928890 54961689462116846 233422231915530162) (.seq (.w4 124766087806127518 120404720256355662 62845308063647850 161642969132242294) (.w4 162345642914029526 150105908431263346 79451223494431230 286475858577266506))))))) (.seq (.seq (.seq (.seq (.seq (.w4 150104980800770542 96901276256083647 276905954016694750 121250313475004234) (.w4 100420430743407966 124906825235105898 62845308063518162 157142156895131058)) (.seq (.w4 162345642947712370 161505010437133938 7537930817607458 359524335890137966) (.w4 170930887414059746 172338309543826182 173464239516226346 175153140917277514))) (.seq (.seq (.w4 176419804083459686 178249455858422694 180079099043189714 181768004739732490) (.w4 183597639334433846 185286549326206066 183457765137650846 162487905221153958)) (.seq (.w4 193448919891513414 162346355896164386 185603530813936130 147710644887293833) (.w4 169101261410210970 167975327142449854 166849392874820254 166006612916376474)))) (.seq (.seq (.seq (.w4 322505011932369334 186693327037862518 165156900899984566 346993734471586794) (.w4 241021098699069174 54963553520522374 62276602748798154 253538587598194402)) (.seq (.w4 174587094301614370 142216411103044182 161362314314191246 96761702759992822) (.w4 349246066868295066 267474635401269734 79449827734922726 25544032527520214))) (.seq (.seq (.w4 151791276184765110 169663992436826146 154041963601795562 155730959484657614) (.w4 120546407044683554 162768804629122654 122656571633372478 93383375895728262)) (.seq (.w4 74946971133610946 133211685695590070 199499437820415890 193450040884794806) (.seq (.w4 301500063274308102 50462273297385450 118716939917394190 147708265474234418) (.w4 208366586862703106 73118002287548198 71290359643345418 9501320242864930)))))) (.seq (.seq (.seq (.seq (.w4 9539927821849014 295207471257165133 159219874205861186 63684656376129002) (.w4 205975608543872838 341504374421819914 30224296923566562 159249383749526037)) (.seq (.w4 28781698991457006 346813239511552486 285074698350166934 28927865501719130) (.w4 44122102616884058 47781826848555014 65937628811698374 162200245562966018))) (.seq (.seq (.w4 73118002149921262 156716134794990090 292206501370073574 204139733362214742) (.w4 189649570360666178 147007090496836838 270288577931447490 24141382227005962)) (.seq (.w4 160933775384580494 157280137014218230 193586839890628974 313919930752898446) (.seq (.w4 268887838591225682 123219826575743806 104783340173463934 138701336800726910) (.w4 119277708000693662 75507949684197466 132789864099024570 223987391542791774))))) (.seq (.seq (.seq (.w4 193449577064108358 156716134794727938 155730959606944026 202174369298454310) (.w4 32306999615065695 263391087804482290 64952337325137215 263392440742905774)) (.seq (.w4 162627109305520614 154889300517231935 54115666809128278 155168022339722174) (.w4 310645053633008054 119983027454289350 119277317111484090 139825991271386426))) (.seq (.seq (.w4 114914390628962466 193448640641572158 155171823461143046 187819905700663790) (.w4 202879276542788898 161929095513052838 161642741458473318 263430056204374530)) (.seq (.w4 208506637252892197 125894216807390603 121108949039128094 195701574450356410) (.seq (.w4 199956220601242998 133215826057955793 112525723126929422 193454593546067262) (.w4 357725874171613702 0 0 0))))))))
def a24 : List (Nat × Nat) := [(1015,2843673084563666018363297048013542547191578736),(1967,675195658828183268604164653138739593609350),(1116,581894387754766111304206090257),(919,4198966403824640070432227955408913),(519,704095516581948401416154685521565287608674364348886680957831727702147945321463836),(1890,10993699906952806853193254147735698),(2541,7850982870329827933017998470700036290475263799719516605495361869153911663482855621170623049475892174894971637331754095878151)]
noncomputable def s25 := ReplayFast.carry4 6 s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s24,ReplayFast.get4 s24 0) p24).1 a24 = true := by
  simp only [s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : ReplayFast.Good4 f s24) : ReplayFast.Good4 f s25 := ReplayFast.splice4 h ok24

def p25 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 286757599800010677 72320858261438 213084092433730 228071982713472326) (.w4 251854371970818082 47780392334984482 352267002253666 162206181159535946)) (.seq (.w4 14993213475460310 164880154654609914 202173351395398878 217935241408579379) (.w4 100279096281467658 149537015451682906 147673374260924730 148692191044766666))) (.seq (.seq (.w4 100315380120096058 62146199086106113 324193071577106118 77056006253122058) (.w4 77341857771227510 155730663080790106 191334026510014242 164878750205159070)) (.seq (.w4 137012895014261982 79450875730790258 161501235165991390 193448632255975706) (.w4 100384074995668342 85226966852636602 162482209910886870 100280041175323134)))) (.seq (.seq (.seq (.w4 137012508468119410 38637351998785746 156572433772119122 162346596430453522) (.w4 208366780251836698 286757599800006438 13864525999969922 47639650597144510)) (.seq (.w4 347837373457174966 152216426445216082 14996228529787102 6408338317051170) (.w4 204007998109450254 187959947427516930 61754742856946162 96761737295104781))) (.seq (.seq (.w4 160934531336572726 155171823461143046 161359024549467938 39798453495730706) (.w4 147848363050471545 136168100713666610 162064137779743734 39336787292787158)) (.seq (.w4 156571669146043062 359663690357342582 228070865930883562 151790051982121974) (.seq (.w4 286475858530738210 157138158280446266 202741103014777362 10766840967272062) (.w4 159527396897522802 47780392334989578 187678390861635782 187959947398681082)))))) (.seq (.seq (.seq (.seq (.w4 40081169650225650 150137812548919301 124060841402765789 199499085702828542) (.w4 216528420567190946 75226474666593978 268740976434678274 225536693472137662)) (.seq (.w4 295198339967156406 187674851772143270 162766854655907038 162345642947843446) (.w4 202174184619315430 208366780251836698 217901784695904038 159247790537904334))) (.seq (.seq (.w4 319830579004375494 250726148437117566 115056850331837814 193167079964740118) (.w4 161923434777744758 161501003232645478 160656651367683874 24422865598743254)) (.seq (.w4 151507537797652430 321343494972706162 157982699165386174 6405740009036042) (.w4 47358179864281090 295205877678802250 59744835630995110 286755503863174462)))) (.seq (.seq (.seq (.w4 124070913035408598 195560712408076786 193308835140408870 152212548052129146) (.w4 157139768936829210 72691091123409302 160938100531204626 286471937233453750)) (.seq (.w4 124344489463453298 187675831021637071 250447285005002086 162204587641743290) (.w4 85220245066682622 267020173196202422 259879586941175322 230884773863433938))) (.seq (.seq (.w4 164879703687628978 193306636154770874 162207078674142586 72691091124195658) (.w4 159534685479440862 162764483697381630 195736831796646394 347701669602730845)) (.seq (.w4 156013242037768782 195702313182237170 193449577024520618 161923434748645594) (.seq (.w4 157139764636094822 132788124585366034 156046746881166814 289151086339105989) (.w4 197251688320933598 90848636558317586 159530704170852146 155167781904651638))))))) (.seq (.seq (.seq (.seq (.seq (.w4 25548757035717102 286471902873979090 132647378516645490 132788124597029670) (.w4 124345627629129182 187963546588843715 15697180118815218 282853337088594426)) (.seq (.w4 4292688819329709 164879712455688206 4328156797538522 162626761366637869) (.w4 161355661569238174 95352601348351978 346709673841992322 341924509200227478))) (.seq (.seq (.w4 115056850327636446 154041826191937982 208366604041785658 25548756847104382) (.w4 286471902873979090 95633973119487286 100420246018264786 82968801757432318)) (.seq (.w4 300830176087182666 162765123784606142 155591261379826170 162344749677877470) (.w4 193307735767193202 161360167031578983 266353339841319158 151791607079577498)))) (.seq (.seq (.seq (.w4 160935536290370050 75508027148927670 120542137780997822 51725697871322982) (.w4 156716134795125094 72045188454002 202170942075508718 51721505927139734)) (.seq (.w4 186553444464926574 58728411222709482 204288279304278390 321660452932654314) (.w4 54957991592264794 186552503839956246 493927737001734 357830095872927534))) (.seq (.seq (.w4 155592129097434558 75509040618217318 193449576997785278 155730959491338754) (.w4 72691091124195698 160938100531204626 72732267094934198 159531915464479165)) (.seq (.w4 226804550782885734 77197250520485558 24422865592453202 202174356447368566) (.seq (.w4 208508947847913422 18929863295209842 88877573030089014 90850002400649118) (.w4 202174279031660338 51730339795143030 13871217647747498 47639654840992406)))))) (.seq (.seq (.seq (.seq (.w4 202879315294225742 286757664266983038 195559673014719702 124486352373224998) (.w4 193449576965540638 156716134794727938 157139768936829422 202170147350188562)) (.seq (.w4 164884578621622775 151791117294837718 362585566179823870 56092898081314078) (.w4 305189662258038086 202738534771267242 202174352189625514 39627883126096263))) (.seq (.seq (.w4 256081964299129322 158404795676301802 164880137479325874 305189387628618947) (.w4 774075526612522 66505998835058682 331091240115312222 72128381694973162)) (.seq (.w4 75510625430866074 121530873642946306 78324288592483878 85227160066397622) (.seq (.w4 162207078712937842 157139769009574406 121668304010940822 153056887015409746) (.w4 161923447530652074 317965842605740390 187684051592089846 153058854177412318))))) (.seq (.seq (.seq (.w4 162205858942091690 202174184619315718 87292885791740274 154886465840548110) (.w4 162483532737480466 151090723968583598 199785667407319450 265369530304765730)) (.seq (.w4 347840388526575838 289433768186156406 286475858530734598 162767700808111906) (.w4 138417997732319742 161499040372688978 159526400613615978 46237996703487614))) (.seq (.seq (.w4 492776776208890 353529560499534 162205682943329610 105456397014210162) (.w4 154886521601068038 295902680307664658 162486393187665530 288446320805613758)) (.seq (.w4 162207078718838326 154043350871380474 187819905699487694 161076115090347227) (.seq (.w4 359237363351228902 197534632205297626 187820790496564714 359804221595521454) (.w4 10060082 0 0 0))))))))
def a25 : List (Nat × Nat) := [(1066,149916210557185027705675952),(1156,512567628901434196246535700497),(2009,505139988665721907447228243985),(173,512567628901434189099710119953),(637,10912448934393500203351807845826577),(97,176903843433231456369695071102615041541495433409771606138463453191),(106,4198954015960548773496744233369617),(76,5951679751047358515530498501474675543320211933422757113372149937235370954287361650593395204385920235251707139686022616855442518544826375)]
noncomputable def s26 := ReplayFast.carry4 6 s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s25,ReplayFast.get4 s25 0) p25).1 a25 = true := by
  simp only [s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : ReplayFast.Good4 f s25) : ReplayFast.Good4 f s26 := ReplayFast.splice4 h ok25

def p26 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.w4 352885315404081 286763015882343754 151791284768675030 156716134794727938) (.seq (.w4 162064185117185830 105907534902002358 89722436025519438 159810005895678486) (.w4 204005159240139178 193306619159284075 164847428005467514 283239128260086122))) (.seq (.w4 162345561177264574 158404838625318514 52576336570192402 164881653732546214) (.seq (.w4 187674851620357526 160903870579414238 133356447620334254 162486393376804610) (.w4 123220371964233730 31600480719573502 82546159873625206 64254521227021502)))) (.seq (.seq (.w4 162486307561473858 70865394916591082 251854560957237206 193728990296867926) (.seq (.w4 157421291114008798 137719309722915306 150804090944036426 155167781904912130) (.w4 223984191753885474 162062978197296502 121952884234063166 72413503056841014))) (.seq (.w4 199499442115645286 193450040884794806 161497013215105542 8098253357129678) (.seq (.w4 162767773803418794 492776776208890 47639650612348238 295198327081862994) (.w4 71606422944158210 324049533754347949 13723569488334434 193309775711113726))))) (.seq (.seq (.seq (.w4 8098257557195558 327289953397311010 47639650610647442 295198339967157458) (.seq (.w4 138699004708198054 195560828309538914 162346596444606834 24422904354509298) (.w4 161927222909145618 202174270434513254 70019041788200279 151085315545863850))) (.seq (.w4 13723371952476682 24141382058837958 161360446286270942 327292079503377426) (.seq (.w4 71569842566404562 492591987099582 191197729868154186 233417756567085254) (.w4 15697175750971674 138699004628372798 195560828309538914 162346596444606834)))) (.seq (.seq (.w4 162204823849996786 286476086173827766 186131498216395258 157839061537363622) (.seq (.w4 70582017371079778 362614938552441066 70375246858214 162201619680527902) (.w4 161640765767487994 162064176521611106 109426886967723823 196684477796124814))) (.seq (.w4 133352096797103566 136449906278076886 159809838321311154 151083667432736190) (.seq (.w4 155167781894820362 193309775711113622 119279967150738786 72413180940322970) (.w4 199499442115645286 186134070906258102 158265106186049190 191197618342135650)))))) (.seq (.seq (.seq (.seq (.w4 187959848650609010 162204737926402486 233419294309029546 204039141067003258) (.seq (.w4 10630407260413101 249038475305749806 155167781894820142 72413077758218570) (.w4 257484064813944678 136449906278076886 123219349808815538 82973491814142462))) (.seq (.w4 90012058550340938 195560828309538914 161643840896309030 162345642916254942) (.seq (.w4 79311473972155770 161923447530656190 156575384458563942 97181586241328930) (.w4 161364255643080146 77480941725750650 97642802416913110 359518624652790713)))) (.seq (.seq (.w4 346716288196348878 268038148030932290 97611337447705118 160934054670834838) (.seq (.w4 85649196536368934 156572034344618190 286475858530735474 152916115277812206) (.w4 120547558122526130 75224932853681582 75508409248452282 93381657914838718))) (.seq (.w4 82967642144574110 201467744076762442 233419354465440994 158265531357797890) (.seq (.w4 199499433525186430 159531679130129846 162204737926402578 162346596444606834) (.w4 91137411921974898 79309528355901870 8946144451962874 352258249917646))))) (.seq (.seq (.seq (.w4 55100412465840134 158263349418067482 193309775711113726 138699004618672934) (.seq (.w4 195560828309538914 162346596444606834 162204823849996786 286476086173827766) (.w4 186131498216395258 190071782860854914 10493194765440314 39061621603113178))) (.seq (.w4 161360334470189278 277331546832571774 190070940984479254 233418804709627106) (.seq (.w4 152916209839837466 120547558122521022 146015889496411566 132788124642381194) (.w4 187959848650610214 156716134795121078 193450040884793858 259977805515264518)))) (.seq (.seq (.w4 206252797142958874 65943328138794718 79463461619482 24141377810403798) (.seq (.w4 156998580319227382 121531745570460126 277331546832572234 158263431112101398) (.w4 158404795668699626 123219349874612446 121952884234064382 132788124642379786))) (.seq (.w4 208507384511534630 187959848619677050 162763650610827702 156716134910333422) (.seq (.w4 164879716597306994 71284982188310974 50455474385131990 66504757588559259) (.w4 298442853027485842 233414569745909734 39628285776990614 9018632766910)))))))
def a26 : List (Nat × Nat) := [(2012,5152331273036336734582012632080523),(1133,512567628901434176452239261713),(1335,344185718522403028351077031953),(514,371170174266989067254206345778511778977333565970546705),(1096,131781917195880447467733140),(111,512567628901434176452239171591),(1171,626460229169039801200574562321),(358,1427417852832886906808802376201588535342497797),(1125,699643644322339147614520368401722934722607),(2099,950401478923438781704644439654001824141364578053309636802825118892038)]
noncomputable def s27 := ReplayFast.carry4 6 s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s26,ReplayFast.get4 s26 0) p26).1 a26 = true := by
  simp only [s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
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

def outDec (w : Nat) : Nat := (List.range 34).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
def outRef (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 36 then (if page < 18 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x27ec4fd49fa13f327e44fc49f813ef27dc4fb49f613eb27d44fa49f410a11e683cc87988f301e5e3cb87968f231e3c3c5076a8da61a7a33505470a8414f029d05398a6c14c8298852e0a59133824b03c407130c5e18042e4053c0a7411381fb03c907700e241b482d703ea050c0a001080126017c00c8014 else 0x286c50d4a1a1433286450c4a18142f285c50b4a16142b285450a4a141427284c5094a12142328445084a10141f283c5074a0e141b28345064a0c1417282c5054a0a141328245044a08140f281c5034a06140b28145024a041407280c5014a02140328045004a0013ff27fc4ff49fe13fb27f44fe49fc13f7) else (if page < 3 then 0x28ec51d4a3a147328e451c4a38146f28dc51b4a36146b28d451a4a34146728cc5194a32146328c45184a30145f28bc5174a2e145b28b45164a2c145728ac5154a2a145328a45144a28144f289c5134a26144b28945124a241447288c5114a22144328845104a20143f287c50f4a1e143b287450e4a1c1437 else 0x296c52d4a5a14b3296452c4a5814af295c52b4a5614ab295452a4a5414a7294c5294a5214a329445284a50149f293c5274a4e149b29345264a4c1497292c5254a4a149329245244a48148f291c5234a46148b29145224a441487290c5214a42148329045204a40147f28fc51f4a3e147b28f451e4a3c1477)) else (if page < 6 then (if page < 5 then 0x29ec53d4a7a14f329e453c4a7814ef29dc53b4a7614eb29d453a4a7414e729cc5394a7214e329c45384a7014df29bc5374a6e14db29b45364a6c14d729ac5354a6a14d329a45344a6814cf299c5334a6614cb29945324a6414c7298c5314a6214c329845304a6014bf297c52f4a5e14bb297452e4a5c14b7 else 0x2a6c54d4a9a15332a6454c4a98152f2a5c54b4a96152b2a5454a4a9415272a4c5494a9215232a445484a90151f2a3c5474a8e151b2a345464a8c15172a2c5454a8a15132a245444a88150f2a1c5434a86150b2a145424a8415072a0c5414a8215032a045404a8014ff29fc53f4a7e14fb29f453e4a7c14f7) else (if page < 7 then 0x2aec55d4aba15732ae455c4ab8156f2adc55b4ab6156b2ad455a4ab415672acc5594ab215632ac45584ab0155f2abc5574aae155b2ab45564aac15572aac5554aaa15532aa45544aa8154f2a9c5534aa6154b2a945524aa415472a8c5514aa215432a845504aa0153f2a7c54f4a9e153b2a7454e4a9c1537 else (if page < 8 then 0x2b6c56d4ada15b32b6456c4ad815af2b5c56b4ad615ab2b5456a4ad415a72b4c5694ad215a32b445684ad0159f2b3c5674ace159b2b345664acc15972b2c5654aca15932b245644ac8158f2b1c5634ac6158b2b145624ac415872b0c5614ac215832b045604ac0157f2afc55f4abe157b2af455e4abc1577 else 0x2bec57d4afa15f32be457c4af815ef2bdc57b4af615eb2bd457a4af415e72bcc5794af215e32bc45784af015df2bbc5774aee15db2bb45764aec15d72bac5754aea15d32ba45744ae815cf2b9c5734ae615cb2b945724ae415c72b8c5714ae215c32b845704ae015bf2b7c56f4ade15bb2b7456e4adc15b7)))) else (if page < 13 then (if page < 11 then (if page < 10 then 0x2c6c58d4b1a16332c6458c4b18162f2c5c58b4b16162b2c5458a4b1416272c4c5894b1216232c445884b10161f2c3c5874b0e161b2c345864b0c16172c2c5854b0a16132c245844b08160f2c1c5834b06160b2c145824b0416072c0c5814b0216032c045804b0015ff2bfc57f4afe15fb2bf457e4afc15f7 else 0x2cec59d4b3a16732ce459c4b38166f2cdc59b4b36166b2cd459a4b3416672ccc5994b3216632cc45984b30165f2cbc5974b2e165b2cb45964b2c16572cac5954b2a16532ca45944b28164f2c9c5934b26164b2c945924b2416472c8c5914b2216432c845904b20163f2c7c58f4b1e163b2c7458e4b1c1637) else (if page < 12 then 0x2d6c5ad4b5a16b32d645ac4b5816af2d5c5ab4b5616ab2d545aa4b5416a72d4c5a94b5216a32d445a84b50169f2d3c5a74b4e169b2d345a64b4c16972d2c5a54b4a16932d245a44b48168f2d1c5a34b46168b2d145a24b4416872d0c5a14b4216832d045a04b40167f2cfc59f4b3e167b2cf459e4b3c1677 else 0x2dec5bd4b7a16f32de45bc4b7816ef2ddc5bb4b7616eb2dd45ba4b7416e72dcc5b94b7216e32dc45b84b7016df2dbc5b74b6e16db2db45b64b6c16d72dac5b54b6a16d32da45b44b6816cf2d9c5b34b6616cb2d945b24b6416c72d8c5b14b6216c32d845b04b6016bf2d7c5af4b5e16bb2d745ae4b5c16b7)) else (if page < 15 then (if page < 14 then 0x2e6c5cd4b9a17332e645cc4b98172f2e5c5cb4b96172b2e545ca4b9417272e4c5c94b9217232e445c84b90171f2e3c5c74b8e171b2e345c64b8c17172e2c5c54b8a17132e245c44b88170f2e1c5c34b86170b2e145c24b8417072e0c5c14b8217032e045c04b8016ff2dfc5bf4b7e16fb2df45be4b7c16f7 else 0x2eec5dd4bba17732ee45dc4bb8176f2edc5db4bb6176b2ed45da4bb417672ecc5d94bb217632ec45d84bb0175f2ebc5d74bae175b2eb45d64bac17572eac5d54baa17532ea45d44ba8174f2e9c5d34ba6174b2e945d24ba417472e8c5d14ba217432e845d04ba0173f2e7c5cf4b9e173b2e745ce4b9c1737) else (if page < 16 then 0x2f6e5ed8bda97b42f665ec8bd897b02f5e5eb8bd697ac2f565ea8bd497a82f4e5e98bd297a42f465e88bd097a02f3e5e78bce979c2f365e68bcc97982f2e5e58bca97942f265e48bc897902f1e5e38bc6978c2f165e28bc497882f0c5e14bc217832f045e04bc0177f2efc5df4bbe177b2ef45de4bbc1777 else (if page < 17 then 0x2fee5fd8bfa97f42fe65fc8bf897f02fde5fb8bf697ec2fd65fa8bf497e82fce5f98bf297e42fc65f88bf097e02fbe5f78bee97dc2fb65f68bec97d82fae5f58bea97d42fa65f48be897d02f9e5f38be697cc2f965f28be497c82f8e5f18be297c42f865f08be097c02f7e5ef8bde97bc2f765ee8bdc97b8 else 0x306e60d8c1a9834306660c8c189830305e60b8c16982c305660a8c149828304e6098c12982430466088c109820303e6078c0e981c30366068c0c9818302e6058c0a981430266048c089810301e6038c06980c30166028c049808300e6018c02980430066008c0098002ffe5ff8bfe97fc2ff65fe8bfc97f8))))) else (if page < 27 then (if page < 22 then (if page < 20 then (if page < 19 then 0x30ee61d8c3a987430e661c8c38987030de61b8c36986c30d661a8c34986830ce6198c32986430c66188c30986030be6178c2e985c30b66168c2c985830ae6158c2a985430a66148c289850309e6138c26984c30966128c249848308e6118c22984430866108c209840307e60f8c1e983c307660e8c1c9838 else 0x316e62d8c5a98b4316662c8c5898b0315e62b8c5698ac315662a8c5498a8314e6298c5298a431466288c5098a0313e6278c4e989c31366268c4c9898312e6258c4a989431266248c489890311e6238c46988c31166228c449888310e6218c42988431066208c40988030fe61f8c3e987c30f661e8c3c9878) else (if page < 21 then 0x31f063dcc7b18f531e663c8c7898f031de63b8c7698ec31d663a8c7498e831ce6398c7298e431c66388c7098e031be6378c6e98dc31b66368c6c98d831ae6358c6a98d431a66348c6898d0319e6338c6698cc31966328c6498c8318e6318c6298c431866308c6098c0317e62f8c5e98bc317662e8c5c98b8 else 0x327064dcc9b1935326864ccc991931326064bcc97192d325864acc9519293250649cc9319253248648cc9119213240647cc8f191d3238646cc8d19193230645cc8b19153228644cc8919113220643cc87190d3218642cc8519093210641cc8319053208640cc811901320063fcc7f18fd31f863ecc7d18f9)) else (if page < 24 then (if page < 23 then 0x32f065dccbb197532e865cccb9197132e065bccb7196d32d865accb5196932d0659ccb3196532c8658ccb1196132c0657ccaf195d32b8656ccad195932b0655ccab195532a8654cca9195132a0653cca7194d3298652cca519493290651cca319453288650cca11941328064fcc9f193d327864ecc9d1939 else 0x337066dccdb19b5336866cccd919b1336066bccd719ad335866accd519a93350669ccd319a53348668ccd119a13340667cccf199d3338666cccd19993330665cccb19953328664ccc919913320663ccc7198d3318662ccc519893310661ccc319853308660ccc11981330065fccbf197d32f865eccbd1979) else (if page < 25 then 0x33f067dccfb19f533e867cccf919f133e067bccf719ed33d867accf519e933d0679ccf319e533c8678ccf119e133c0677ccef19dd33b8676cced19d933b0675cceb19d533a8674cce919d133a0673cce719cd3398672cce519c93390671cce319c53388670cce119c1338066fccdf19bd337866eccdd19b9 else (if page < 26 then 0x347068dcd1b1a35346868ccd191a31346068bcd171a2d345868acd151a293450689cd131a253448688cd111a213440687cd0f1a1d3438686cd0d1a193430685cd0b1a153428684cd091a113420683cd071a0d3418682cd051a093410681cd031a053408680cd011a01340067fccff19fd33f867eccfd19f9 else 0x34f069dcd3b1a7534e869ccd391a7134e069bcd371a6d34d869acd351a6934d0699cd331a6534c8698cd311a6134c0697cd2f1a5d34b8696cd2d1a5934b0695cd2b1a5534a8694cd291a5134a0693cd271a4d3498692cd251a493490691cd231a453488690cd211a41348068fcd1f1a3d347868ecd1d1a39)))) else (if page < 31 then (if page < 29 then (if page < 28 then 0x35726ae0d5b9ab6356a6ad0d599ab235626ac0d579aae355a6ab0d559aaa35526aa0d539aa6354a6a90d519aa235426a80d4f9a9e353a6a70d4d9a9a35326a60d4b9a96352a6a50d491a9135206a3cd471a8d35186a2cd451a8935106a1cd431a8535086a0cd411a81350069fcd3f1a7d34f869ecd3d1a79 else 0x35f26be0d7b9af635ea6bd0d799af235e26bc0d779aee35da6bb0d759aea35d26ba0d739ae635ca6b90d719ae235c26b80d6f9ade35ba6b70d6d9ada35b26b60d6b9ad635aa6b50d699ad235a26b40d679ace359a6b30d659aca35926b20d639ac6358a6b10d619ac235826b00d5f9abe357a6af0d5d9aba) else (if page < 30 then 0x36726ce0d9b9b36366a6cd0d999b3236626cc0d979b2e365a6cb0d959b2a36526ca0d939b26364a6c90d919b2236426c80d8f9b1e363a6c70d8d9b1a36326c60d8b9b16362a6c50d899b1236226c40d879b0e361a6c30d859b0a36126c20d839b06360a6c10d819b0236026c00d7f9afe35fa6bf0d7d9afa else 0x36f26de0dbb9b7636ea6dd0db99b7236e26dc0db79b6e36da6db0db59b6a36d26da0db39b6636ca6d90db19b6236c26d80daf9b5e36ba6d70dad9b5a36b26d60dab9b5636aa6d50da99b5236a26d40da79b4e369a6d30da59b4a36926d20da39b46368a6d10da19b4236826d00d9f9b3e367a6cf0d9d9b3a)) else (if page < 33 then (if page < 32 then 0x37746ee4ddc1bb7376c6ed4dda1bb337646ec4dd81baf375c6eb4dd61bab37546ea4dd39ba6374a6e90dd19ba237426e80dcf9b9e373a6e70dcd9b9a37326e60dcb9b96372a6e50dc99b9237226e40dc79b8e371a6e30dc59b8a37126e20dc39b86370a6e10dc19b8237026e00dbf9b7e36fa6df0dbd9b7a else 0x37f46fe4dfc1bf737ec6fd4dfa1bf337e46fc4df81bef37dc6fb4df61beb37d46fa4df41be737cc6f94df21be337c46f84df01bdf37bc6f74dee1bdb37b46f64dec1bd737ac6f54dea1bd337a46f44de81bcf379c6f34de61bcb37946f24de41bc7378c6f14de21bc337846f04de01bbf377c6ef4dde1bbb) else (if page < 34 then 0x387470e4e1c1c37386c70d4e1a1c33386470c4e181c2f385c70b4e161c2b385470a4e141c27384c7094e121c2338447084e101c1f383c7074e0e1c1b38347064e0c1c17382c7054e0a1c1338247044e081c0f381c7034e061c0b38147024e041c07380c7014e021c0338047004e001bff37fc6ff4dfe1bfb else (if page < 35 then 0x38fa71f0e3d9c7a38f271e0e3b9c7638ea71d0e399c7238e271c0e379c6e38da71b0e359c6a38d271a0e339c6638ca7190e309c6038be7178e2e9c5c38b67168e2c9c5838ae7158e2a9c5438a67148e289c50389e7138e269c4b38947124e241c47388c7114e221c4338847104e201c3f387c70f4e1e1c3b else 0x397a72f0e5d9cba397272e0e5b9cb6396a72d0e599cb2396272c0e579cae395a72b0e559caa395272a0e539ca6394a7290e519ca239427280e4f9c9e393a7270e4d9c9a39327260e4b9c96392a7250e499c9239227240e479c8e391a7230e459c8a39127220e439c86390a7210e419c8239027200e3f9c7e)))))) else (if page < 54 then (if page < 45 then (if page < 40 then (if page < 38 then (if page < 37 then 0x3a027400e7f9cfe39fa73f0e7d9cfa39f273e0e7b9cf639ea73d0e799cf239e273c0e779cee39da73b0e759cea39d273a0e739ce639ca7390e719ce239c27380e6f9cdd39b8736ce6d1cd939b0735ce6b1cd339a47344e681ccf399c7334e661ccb39947324e641cc7398c7314e621cc339847304e601cbe else 0x3a8a7510ea19d423a827500e9f9d3e3a7a74f0e9d9d3a3a7274e0e9b9d363a6a74d0e999d323a6274c0e979d2e3a5a74b0e959d293a507498e929d243a467488e909d203a3e7478e8e9d1c3a347464e8c1d173a2c7454e8a1d133a247444e881d0f3a1c7434e861d0b3a147424e841d073a0a7410e819d02) else (if page < 39 then 0x3b147624ec41d873b0c7614ec21d833b047604ec01d7f3afc75f4ebe1d7b3af475e4ebc1d773aec75d4eba1d733ae475c4eb81d6f3adc75b4eb61d6b3ad475a4eb41d673acc7594eb19d613ac0757ceaf1d5d3ab8756cead1d593ab07558eaa9d533aa47544ea81d4f3a9c7534ea61d4a3a927520ea39d46 else 0x3b98772cee51dc73b8c7714ee21dc33b847704ee01dbf3b7c76f4ede1dbb3b7476e4edc1db73b6c76d4eda1db33b6476c4ed81daf3b5c76b4ed61dab3b5476a4ed41da73b4c7694ed21da33b447684ed01d9f3b3c7674ece1d9b3b347664ecc1d973b2c7654eca1d933b247644ec81d8f3b1c7634ec61d8b)) else (if page < 42 then (if page < 41 then 0x3c18782cf051e093c10781cf031e053c08780cf011e013c0077fceff1dfd3bf877ecefd1df93bf077dcefb1df53be877ccef91df13be077bcef71ded3bd877acef51de93bd0779cef31de53bc8778cef11de13bc0777ceef1ddd3bb8776ceed1dd93bb0775ceeb1dd53ba8774cee91dd13ba0773cee71dcd else 0x3c98792cf251e493c90791cf231e453c88790cf211e413c8078fcf1f1e3d3c7878ecf1d1e393c7078dcf1b1e353c6878ccf191e313c6078bcf171e2d3c5878acf151e293c50789cf131e253c48788cf111e213c40787cf0f1e1d3c38786cf0d1e193c30785cf0b1e153c28784cf091e113c20783cf071e0d) else (if page < 43 then 0x3d1e7a38f469e8c3d167a28f449e883d0e7a18f429e843d067a08f409e803cfe79f8f3e9e7c3cf679e8f3c9e783cee79d8f3a9e743ce679c8f389e703cde79b8f369e6c3cd679a8f349e683cce7998f329e643cc67988f309e603cbe7978f2e9e5c3cb27960f2b9e553ca8794cf291e513ca0793cf271e4d else (if page < 44 then 0x3da27b40f679ece3d9a7b30f659eca3d927b1cf631ec53d887b0cf611ec13d807afcf5f1ebd3d787aecf5d1eb93d707adcf5b1eb53d687accf591eb13d607abcf571ead3d587aacf551ea93d507a9cf531ea53d487a8cf511ea13d407a78f4e9e9c3d367a68f4c9e983d2e7a58f4a9e943d267a48f489e90 else 0x3e287c4cf891f113e207c3cf871f0d3e187c2cf851f093e107c1cf831f053e087c0cf811f013e007bf8f7e9efc3df67be8f7c9ef83dee7bd8f7a9ef43de67bc8f789ef03dde7bb8f769eec3dd67ba8f749ee83dce7b98f721ee33dc47b84f701edf3dbc7b74f6e1edb3db27b60f6b9ed63daa7b50f699ed2)))) else (if page < 49 then (if page < 47 then (if page < 46 then 0x3eaa7d50fa99f523ea27d40fa79f4e3e9a7d30fa59f4a3e927d20fa39f463e8a7d10fa19f423e827d00f9f9f3e3e7a7cf0f9d9f3a3e727ce0f9b9f363e6a7cd0f999f323e627cc0f979f2e3e5a7cb0f959f2a3e527ca0f939f263e4a7c8cf911f213e407c7cf8f1f1d3e387c6cf8d1f193e307c5cf8b1f15 else 0x3f347e64fcc1f973f2c7e54fca1f933f247e44fc81f8f3f1c7e34fc61f8b3f147e24fc41f873f0c7e14fc21f833f047e04fc01f7f3efc7df0fbd9f7a3ef27de0fbb9f763eea7dd0fb99f723ee27dc0fb79f6e3eda7db0fb51f693ece7d98fb29f623ec27d80faf9f5e3eba7d70fad9f5a3eb27d60fab9f56) else (if page < 48 then 0x3fb87f6cfed1fd93fb07f5cfeb1fd43fa67f48fe89fd03f9e7f38fe69fcc3f967f28fe49fc83f8e7f18fe29fc43f867f08fe09fc03f7e7ef8fde9fbc3f767ee8fdc9fb83f6e7ed8fda9fb43f667ec8fd89fb03f5e7eb4fd61fab3f547ea4fd41fa73f4c7e94fd21fa33f447e84fd01f9f3f3c7e74fce1f9b else 0x403c807500e201b4034806500c2016402a8051009a01240228041007a00e401a8031005a00a40128021003a006400a8011001a00240028000fff9ffe3ffa7ff0ffd9ffa3ff27fe0ffb9ff63fea7fd0ff99ff23fe27fc0ff79fed3fd87facff51fe93fd07f9cff31fe53fc87f8cff11fe13fc07f7cfef1fdd)) else (if page < 51 then (if page < 50 then 0x40be817902ea05c40b6816902ca05840ae815902aa05440a68149028a050409e8139026a04c40968129024a048408e8119022a04440868109020a040407e80f901ea03c407680e901ca038406e80d901aa034406680c9018a030405e80b9016a02c405680a9014a028404c8095012202340448085010201f else 0x413e827904ea09c4136826904ca098412e825904aa09441268249048a090411e8239046a08c41168229044a088410e8219042a08441068209040a08040fe81f903ea07c40f681e903ca07840ee81d903aa07440e681c9038a07040de81b9036a06c40d681a9034a06840ce8199032a06440c68189030a060) else (if page < 52 then 0x41c4838507020df41bc837506e20db41b4836506c20d741ac835506a20d341a4834506820cf419c833506620cb41948325063a0c6418a8311061a0c24182830105fa0be417a82f105da0ba417282e105ba0b6416a82d1059a0b2416082bd05720ad415882ad05520a941508299052a0a441468289050a0a0 else (if page < 53 then 0x425284a1093a126424a8491091a1224240847d08f211b4232846108ba116422a8451089a11242228441087a10e421a8431085a10a42128421083a106420a8411081a1024202840107fa0fe41fa83f107da0fa41f283dd07b20f541e883cd07920f141e083b907620eb41d483a507420e741cc839507220e3 else 0x42e285c10b7a16e42da85b10b5a16a42d285a10b3a16642ca85910b1a16242c285810afa15e42ba85710ada15a42b285610aba15642aa85510a9a15242a0853d0a7214d429485250a3a146428a850d0a12141428084f509da13a427284e109ba136426a84d1099a132426284c1097a12e425a84b1095a12a))))) else (if page < 63 then (if page < 58 then (if page < 56 then (if page < 55 then 0x436886cd0d921b1436086bd0d721ad435886ad0d521a94350869d0d321a54348868d0d121a14340867d0cf219d4338866d0cd21994330865d0cb21954328864d0c921914320863d0c7218d4318862d0c4a187430c86150c22183430486050c0217f42fc85f50be217b42f485e50bc217642ea85d10b9a172 else 0x43ea87d10f9a1f243e287c10f7a1ee43da87b10f5a1ea43d287a10f3a1e643ca87910f1a1e243c287810efa1de43ba87710eda1da43b287610eba1d643aa874d0e921d143a0873d0e721cd4398872d0e521c94390871d0e321c54388870d0e121c1438086fd0df21bd437886ed0dd21b9437086dd0db21b5) else (if page < 57 then 0x446a88d1119a232446288c1117a22e445a88b1115a22a445288a1113a226444a8891111a2224442888110fa21e443a887110da21a4432886110ba216442a8851109a21244228841107a20e441a8831105a20a44128821103a206440a8811101a202440288010ffa1fe43fa87f10fda1fa43f287e10fba1f6 else 0x44ec89d513a227344e489c5138226f44dc89b5136226b44d489a5134226744cc8995132226344c4898112fa25e44ba897112da25a44b2896112ba25644aa8951129a25244a28941127a24e449a8931125a24a44928921123a246448a8911121a2424482890111fa23e447a88f111da23a447288e111ba236)) else (if page < 60 then (if page < 59 then 0x456c8ad515a22b345648ac515822af455c8ab515622ab45548aa515422a7454c8a9515222a345448a85150229f453c8a7514e229b45348a6514c2297452c8a5514a229345248a45148228f451c8a35146228b45148a251442287450c8a15142228345048a05140227f44fc89f513e227b44f489e513c2277 else 0x45ec8bd517a22f345e48bc517822ef45dc8bb517622eb45d48ba517422e745cc8b9517222e345c48b8517022df45bc8b7516e22db45b48b6516c22d745ac8b5516a22d345a48b4516822cf459c8b3516622cb45948b2516422c7458c8b1516222c345848b0516022bf457c8af515e22bb45748ae515c22b7) else (if page < 61 then 0x466c8cd519a233346648cc5198232f465c8cb5196232b46548ca51942327464c8c95192232346448c85190231f463c8c7518e231b46348c6518c2317462c8c5518a231346248c45188230f461c8c35186230b46148c251842307460c8c15182230346048c0518022ff45fc8bf517e22fb45f48be517c22f7 else (if page < 62 then 0x46ec8dd51ba237346e48dc51b8236f46dc8db51b6236b46d48da51b4236746cc8d951b2236346c48d851b0235f46bc8d751ae235b46b48d651ac235746ac8d551aa235346a48d451a8234f469c8d351a6234b46948d251a42347468c8d151a2234346848d051a0233f467c8cf519e233b46748ce519c2337 else 0x476c8ed51da23b347648ec51d823af475c8eb51d623ab47548ea51d423a7474c8e951d223a347448e851d0239f473c8e751ce239b47348e651cc2397472c8e551ca239347248e451c8238f471c8e351c6238b47148e251c42387470c8e151c2238347048e051c0237f46fc8df51be237b46f48de51bc2377)))) else (if page < 68 then (if page < 65 then (if page < 64 then 0x47f48fdd1fb23f547e88fcd1f923f147e08fbd1f6a3ec47d68fa91f4a3e847ce8f991f2a3e447c68f851f023df47bc8f751ee23db47b48f651ec23d747ac8f551ea23d347a48f451e823cf479c8f351e623cb47948f251e423c7478c8f151e223c347848f051e023bf477c8ef51de23bb47748ee51dc23b7 else 0x488c9115222244348849105220243f487c90f521e243b487490e521c2437486c90d521a2433486490c1217a42e485a90b1215a42a485290a1213a426484a9091211a4224842907d20ea41c4836906920ca418482c905520a241348249045208240f481c902520424054808900d200a40047fe8ff91fe23fb) else (if page < 66 then 0x491492252442487490c9215242248349049205240247f48fa91f123da47a48f291dd23aa47348e491c5238246f48dc91b5236246b48d491a5234246748cc9195232246348c49185230245f48bc917522e245b48b4916522c245748ac915522a245348a49145228244f489c9135226244b489491252242447 else (if page < 67 then 0x4996932926424c7498c931526224c34984930526024bf497c92f525e24bb497492e525c24b7496c92d525a24b3496492c525824af495c92b525624ab495492a525424a7494c929525224a349449285250249f493c927524e249b4934926524c2497492c925524a249349249245248248f491c9235246248b else 0x4a2c945528a25134a249445288250f4a1a943128525064a0a9411281a5014a0093fd27f24fd49f893e927ca4f849ee93d927aa4f449e693c527824ef49dc93b527624eb49d493a527424e749cc9391271a4e249c2937d26f24dd49b8936d26d24d949b0935d26b24d549a8934d26924d149a0933d26724cd))) else (if page < 70 then (if page < 69 then 0x4ab8956d2ac25564aaa954d2a8a54f4a9c95352a6254b4a9495252a425474a8c95152a225434a8495052a0253f4a7c94f529e253b4a7494e529c25374a6c94d529a25334a6494c5298252f4a5c94b5296252b4a5494a529425274a4c949529225234a449485290251f4a3c947528e251b4a34946528c2517 else 0x5108ba014eca9f05dc29a193392d55602eb2854c1ae7a4f5cbd59452291a5368bf154392ba357b2b51d594ab2b5504be5539aadfb5c90b3098152c3f4b1696292c4a5884b0e96192c2a5844b0696092c0a5804afc95f52bda57a4af295e12bba5764aea95c52b525694ace95912b1a5624ac295812af255d) else (if page < 71 then 0x5a00b2c1786ae634cf8c0114faa9644d42a3bd6c6a81258e6af053b42bbb5e26b7114e12d2f5244b5f16542ca35272b26d481ad5a5b28b5853a1264658b099753632c6c583ab0b1327a65e4c9c9d8169eaa47504a9f794eeabc45c4ea4096a4adca577cb27d6d1adee54d6a9194ef281f5770b6c97722832 else (if page < 72 then 0x57dea71978ca7a64c76bea54d829925ea6b85d737a9ef4eacaf1d72c2a5056b2bff55d3ae5f5aa0a569420289a523a9ee5688a78a5a08b76571ea9d15e56b9d15b0279d50b6a1c540f292c576ec0217da271e5e7eb4dd4b9acc94e68a029591273e5a82b92d3182d8757fcaf9d6cba7315cc0a201469a796 else 0xb8a952e275d5514999951fa7f9565ca9916e9a6a45ba0a9ed510ad5954a6b6994f729ad5f20a9c93682e0859b6c0556f2a7885ae0aced49828fa4d869d5d6f529904e66a159788aff7)))))))
  (v >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := outDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet) i)
noncomputable def outRhs (i : Nat) : Nat :=
  let r := outRef i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r)
  else if r<9719 then prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet) (r-5054)) else get4 s27 (r-9719)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg1 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg2 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg3 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg4 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg5 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg6 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg7 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg8 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg9 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg10 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg11 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg12 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg13 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg14 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg15 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg16 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg17 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg18 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg19 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg20 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg21 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg22 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg23 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg24 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg25 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg26 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg27 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg28 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg29 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg30 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg31 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg32 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg33 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg34 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg35 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg36 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg37 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg38 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg39 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg40 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg41 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg42 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg43 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg44 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg45 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg46 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg47 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg48 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg49 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg50 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg51 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg52 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg53 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg54 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg55 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg56 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg57 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg58 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg59 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg60 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg61 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg62 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg63 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg65 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg66 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg67 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg68 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg69 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg70 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg71 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg72 : ∀ i : Fin 39, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outEq (i : Nat) (hi : i<4647) : wantedMask i=outRhs i := by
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
      · by_cases he63_68 : i<4352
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
            · by_cases he66_67 : i<4288
              · have h := outPg66 ⟨i-4224,by omega⟩
                rw [show 4224+(i-4224)=i by omega] at h
                exact h
              · have h := outPg67 ⟨i-4288,by omega⟩
                rw [show 4288+(i-4288)=i by omega] at h
                exact h
        · by_cases he68_70 : i<4480
          · by_cases he68_69 : i<4416
            · have h := outPg68 ⟨i-4352,by omega⟩
              rw [show 4352+(i-4352)=i by omega] at h
              exact h
            · have h := outPg69 ⟨i-4416,by omega⟩
              rw [show 4416+(i-4416)=i by omega] at h
              exact h
          · by_cases he70_71 : i<4544
            · have h := outPg70 ⟨i-4480,by omega⟩
              rw [show 4480+(i-4480)=i by omega] at h
              exact h
            · by_cases he71_72 : i<4608
              · have h := outPg71 ⟨i-4544,by omega⟩
                rw [show 4544+(i-4544)=i by omega] at h
                exact h
              · have h := outPg72 ⟨i-4608,by omega⟩
                rw [show 4608+(i-4608)=i by omega] at h
                exact h

end CollectiveLeaf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  unfold OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1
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
