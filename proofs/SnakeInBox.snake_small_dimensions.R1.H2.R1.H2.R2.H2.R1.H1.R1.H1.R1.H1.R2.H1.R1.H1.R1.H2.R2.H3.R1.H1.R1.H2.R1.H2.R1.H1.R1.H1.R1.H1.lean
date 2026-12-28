import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
  let v : Nat := (if page < 28 then (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then 0x2bc0ae02b00ab029c0a602940a202840a0027c09a0254094024c0920244090023408b02280890220086021407f01bc06e01b0064018c061017c05e0174059015c0560154054014c04f012c04a01240470118045010c04200fc03d00f003b00c002e00ac024006c01a00640180058014 else (if page < 2 then 0x4cc13204c413004bc12e04b412c04a412704981250490123048811d047011b0468119046010d043010b042810904201050410103040810104000ff03cc0f103c00eb03a00e703980dd03700db03680d9035c0d603540d403480d103400cf03380cd032c0c803180c502f40b402cc0b2 else 0x7141c307081c107001bf06f81bd06c41ac06981a506901a3068019a0664198065c19506501930648191064018e063018b0618185061017f05f017905bc16e05b016b0590161057c15e055c151053814d053014a0514144050c142050013f04f813d04ec13a04e413804dc13604d4134)) else (if page < 5 then (if page < 4 then 0x97425b096825909602530948250093823d08ec23908e023708d023308bc22c089c226088021c086c2190860215084420d083020b08282050810203080420007fc1fe07f41fc07ec1fa07e41f807dc1f507d01f207c41f007b81ed07b01eb07a81e207801d8072c1ca07241c8071c1c6 else 0xb342cc0b2c2ca0b242c80b1c2c60b142c40b002bf0af82bc0ae82b80ad82b50ad02b30ac82b10ac02af0ab82ad0ab02ab0a9c2a60a942a40a8c2a20a842a00a7c29e0a742980a5c2960a542940a3c28d0a1c2860a1427109c026f09b826a09a4268099c26509902630988260097c25e) else (if page < 6 then 0xdb036b0da83690d883610d7c35e0d443500d3c34e0d343400cf833d0cd83340ccc3320cc43280c9c3260c943240c603170c583140c4c3040c0c3020c043000bf82fd0bf02fb0be82f90bd82f40bcc2ef0bb42ec0ba82e90ba02e70b982e50b842e00b702d70b582d50b502d30b442ce else 0xfdc3f60fd43f40fcc3f20fc43f00f8c3dd0f643d80f5c3d60f4c3d00f3c3ce0f343cc0f2c3ca0f203c70f183c40f083c10f003be0ef03b90ee03b70ed83b50ed03b30ec83b10ec03ae0eb43ac0eac3aa0e7439a0e643980e583940e283890e203870e183790de03760dd43710db836d))) else (if page < 10 then (if page < 8 then 0x121c48311f847d11f047b11e847911e047611d047311c845b1164458114c4521144450113c44e113444c112c44a11244481110443110844010f843b10e843910e043710d843510d043310c842f10b442c10ac420107c41e107041b105c416103040b102840910203fc0fec3fa0fe43f8 else (if page < 9 then 0x145c5131448511144050f143850d143050b142850914205071418505140c4fe13b84ed13b04eb13a84e913a04e713984e4138c4e213544cb13244c213044c012fc4be12f44bc12ec4ba12e44b812d44b412cc4b212c04af12b84ac12a049b12684961250493124848e123448b1224488 else 0x16945a21678590163c58516105831608581160057f15f857d15f057815d857515b456c15ac56a15a4568159c5661594564158c561158055f157855d153854d1530546150454014fc53e14f453c14ec53a14e453814dc52f14a852814905231488521147c51e147451c146c51a1464518)) else (if page < 12 then (if page < 11 then 0x1898624187861b18606171858615183460c1828608180460017fc5fe17f45fc17ec5fa17e45f817dc5f517d05f317c85f117bc5ee17b45eb17a45e4178c5df17785dd17645d8175c5d517445d017345c817145c4170c5c217045bf16ec5b616d45b416cc5b216c45ad16b05aa16a45a8 else 0x1a646961a546941a4c6921a4468e1a246851a0c68019f067719d467419cc67219bc66e19b466c19a06671994664198c662198465f197865d197065b19686591960657195865519506531948651193464c192c64a1924648190c63f18dc63618cc63218c463018bc62e18a862918a0627) else (if page < 13 then 0x1c6c71a1c647181c5c7161c547141c4c7121c4470f1c3070b1c287091c207071c046fe1bf46f21bc46f01bbc6ee1bb46ec1ba86e91ba06e71b986e51b906d81b4c6d11b306c81b186c41b046c01afc6be1af46bc1aec6ba1ae46b81adc6b41acc6b21ac46b01aac6aa1aa06a71a7469a else 0x1e987a51e5c7961e507921e447901e3c78e1e3478c1e2c7891e207871e187851e107821e047801dfc77e1df07791de07771dd07701db87661d887611d7c75c1d5c7561d547541d3c74c1d0c7421cfc73d1cf07381cd07321cc472f1ca87291ca07261c947241c887201c7c71e1c7471c)))) else (if page < 21 then (if page < 17 then (if page < 15 then 0x207481a2050811203880c201c80620088011ff87fd1ff07fb1fe87f91fe07f71fd87f41fc87f11fc07ef1fb87ed1fb07eb1fa87e61f787dc1f6c7da1f647d81f5c7d61f547d41f487d11f407cf1f387cd1f307cb1f287c91f1c7c61f147c41f0c7c11ef87bc1eec7b91edc7b31eb47a8 else (if page < 16 then 0x22a88a922a089c226889922608972254894224c891224088f223888d223088b222888922208862214884220c882220487421cc87221c487021bc85f215c8562154854214c851214084f21288492120847211884520e483620d483420ac82a20a0827209882520908232088821208081f else 0x25609572558955254c9522544950253c94e2534941250093e24f493824bc92e24b492c24ac92a246c91a2464918245891424488fa23e48f823d88f123c08ef23b88ed23b08eb23a88e823908e2236c8da23648d723588d523508d3233c8ce23308cb22f88bd22ec8b922d88ad22b08ab)) else (if page < 19 then (if page < 18 then 0x27989e527909e327889e127809df27789dd27709db27689d927609d727589d527509d027349b926dc9b626d49b026a89a926949a0267c99e267499c266c99a266099726589952650993261c97c25ec97925cc97225c497025bc96e25b496c25ac9662594964257895d257095b2568959 else 0x2970a5b2968a59294ca512940a4f2934a4c2928a492918a432908a412900a3f28f4a3c28eca3928e0a3728d8a3528d0a3328c8a3128c0a2f28b8a2c28aca2928a0a272878a1b285ca162850a122844a10283ca0e2834a0c2828a08281ca0628049ff27f89f927d49f427cc9f027b49eb) else (if page < 20 then 0x2c80b1d2c70b1b2c68b0e2c2cb092c14b032bfcafd2be0af62bccaf12b30ac32aeca8f2a38a8d2a30a8b2a28a892a1ca862a14a842a0ca822a04a8029fca7e29f4a7b29e8a7929e0a7729d8a7429cca7229c4a7029bca6e29b4a6c29aca6a29a4a68299ca662990a632988a612980a5e else 0x3cc0f2f3cb8f2d3ca0f253c8cf1e3c64f143c1cf063c0cef93be0ef73bd0ef33bc8ef13b9cee33b70eda3b54dda375cdcd3730dcb3728dc83718dc536ecdb336c4dab3698da135bcd643580d5f3578d5d3550d5234f4d38344ccf133c0cef33b8ce43378cd93350cab2cb0b232c88b21))) else (if page < 24 then (if page < 22 then 0x4115044410d04240fd03e40f503c40ed03840dd01a404d01240450034000ff53fd0ff13fc0fef3fb8fde3f74fda3f3cfce3f2cfca3f24fc83eb8fa43e8cfa23e7cf9e3e74f9c3e48f903e30f7e3df4f7a3dc0f6f3db8f6b3da8f693da0f613d6cf563d4cf513d0cf3f3cd4f343cccf32 else (if page < 23 then 0x47751d1473d1c5470d1b746d51a74695199465d18b462517e45d516c457914f4535143450513344c51264491119445d10d442910643f90f243990cf43150bd42e10b442cd0b042b50ac42a90a942990a542850a0421507d41f105e4169058415d056413d04e413504c41290494121047 else 0x4ee93b64ec53ab4e9139c4e4d38a4dfd37d4dcd3714d9d3644d713564d2133b4cc132c4c8931f4c5d30e4c192f94be12ef4ba12e54b752d54b2d2c24b052b94ac52b04a9d2a34a852984a4d28d4a1528349d127249912614961251491924148e121f484120f48211fe47f11ee47b11df)) else (if page < 26 then (if page < 25 then 0x50c542f50b942d50b142b50a942950a1427509942550914235089421508141f507941d507141b5069419505d41550514135049411504140f503940d503140b502940950214055011403500940150013ff4ff93fd4ff13fb4fdd3f64fd13f34fc93f14fb53ec4fad3ea4fa53e84f9d3e6 else 0x524148f523948b5229488520147d51e147751d947551cd47251c547051bd46e51b546c51ad46a519d4665195464518d462518145e517545c516945951614575159455514d451514144f513144b512944951214475119445510544050fd43e50f143b50e943950dd43650d543450cd432) else (if page < 27 then 0x53b94ed53b14e953894e0537d4de53754dc536d4da53654d653554d4534d4d253454d0533d4ce53354cc532d4ca53254c8531d4c653154c453054c052fd4b952e14b652d54b452cd4b252c54b052bd4ae52b54ac52ad4a9529d4a4528d4a2528549c526d49a5265498525d4965249491 else 0x57115c056e95b956dd5b556d15af56a55a8569d5a4568559d5671598565d5965655594564958f563958055f157855cd56a55a1562557d55d557155b5561554553954d552153f54f153b54e953054b552b54a95275499524548d51f547151a545150f543950b542950954054f853d14ef))))) else (if page < 42 then (if page < 35 then (if page < 31 then (if page < 29 then 0x5a156835a0167d59e567759d967359c967159bd66e59b166b59a1665598165e596965959556545945650593964b5929644590d63a58d162c589961f586d61a58656155849610583160a580d5fd57e15f557ad5e8579d5e657955e4578d5e157815db57655d857495d057395cc571d5c5 else (if page < 30 then 0x5cf973d5cad7295c8d71f5c7171a5c5170d5c2d7085c1d7065c0d7025bc56eb5ba96e95b956e45b816dd5b716d75b596d45b4d6d25b456d05b3d6ce5b316cb5b296c95b216c55b0d6bf5af96b85ad16b25aa16a75a8d69f5a7569b5a656975a596925a4168f5a3968d5a2d6895a1d686 else 0x5f797dd5f6d7d95f597d45f4d7d15f3d7ce5f317cb5f097c15f017bc5ee97b75ed57b35ec57b05ebd7a85e997a55e8579d5e697975e517905e3178a5e1d7865e117835dfd77c5ded7785ddd7755dcd7705dbd76e5db57695da17675d997655d8175b5d697535d3974d5d297485d0d741)) else (if page < 33 then (if page < 32 then 0x624d891623988c622d88a6225886620587b61e187561c186d619d86661958636151853614584860f983060bd82c609d826608581e606d81a60658186049811604180d602d8096021805600d80160017ff5ff17fb5fe57f85fd97f45fc97f15fc17ed5fb17e95fa17e75f897e15f817df else 0x650594064fd93d64ed93a64e593464cd92f649d9266495921648191f64759196459913643d90d643190b64098fb63e58f863d98f263c18ea63a58e363898e063798dd63718da63618d3633d8ce63318c8631d8c663118bc62ed8b962e18b762d18b262b18ab62958a1627d89d626d898) else (if page < 34 then 0x6819a04680da0167f59f867c99f167ad9ea67a59e367859de67499cd67119bf66f99bd66e99b866d19b366a19a4666d9966655994664d992664198c662d9886615984660197e65f597b65e997765d596f65b196a6595963658595f657995c65699566549951654194d65219456511943 else 0x6b41ace6b2dac26afdab66acdaaa6aa1aa76a89aa16a7da9b6a69a916a41a8e6a21a866a15a836a05a8069fda7a69d9a6f69b9a66698da60697da5e696da58695da566955a506935a486919a456901a3c68e5a3768d5a3368c9a3168bda2e68ada246885a1c686da166841a0d682da09))) else (if page < 38 then (if page < 36 then 0x6e55b926e39b8c6e2db8a6e1db786dd1b726dc1b6e6db1b6b6da5b676d85b5f6d69b556d41b4b6d1db466d15b426cfdb3a6cd9b356cbdb2e6ca5b256c79b1d6c65b156c4db126c35b0c6c2db0a6c25b076c05b006bf5af76bd1af06bbdaec6ba9ae96b91ae36b89ae16b7dade6b6dad8 else (if page < 37 then 0x7121c457105c3e70e1c3770d9c3570c5c2a709dc267095c237081c1f7079c1b7065c17704dc127041c0f7039c0d7025c006ff5bfb6fe9bf86fd9bf26fbdbee6fb5beb6fa1be76f91be36f7dbde6f71bdb6f69bd76f55bcb6f1dbc66ef5bb76ed9bb06ebdbaa6e9dba36e85b9e6e65b96 else 0x74a1d21747dd1e7461d177449d117441d0d7431d0a7425d08741dd06740dd0273fdcfe73f5cfb73e9cf973cdcea7395cdb7365cd77355cd1731dcc67315cc27301cb972e1cb672d1cb372c5caf72a9ca9729dca27279c9c7261c95722dc867209c8171fdc7671cdc7271adc65714dc52)) else (if page < 40 then (if page < 39 then 0x769dda67695da37685da07679d9c766dd9a765dd967655d94764dd92763dd8e762dd8a7625d867615d84760dd827605d7f75f5d7a75e5d7875ddd7475c9d7175b9d6c75a9d68758dd61757dd5d7565d587555d54754dd517539d467511d437501d3874ddd3574d1d3374c1d2e74a9d29 else 0x7a71e8e7a31e8879f9e7a79d9e7479bde6e79a5e657991e637985e607971e5a7965e557951e517939e4c7925e48791de457911e417901e3a78cde2f78b1e2b78a5e25788de227855e147841e097821e0377eddf677d5df477cdde77799de47789dd8774ddd1770ddc176fddb576d1db0) else (if page < 41 then 0x7d71f5b7d41f4c7d29f497d05f3e7cf5f3b7ce9f387cc5f2f7cb9f237c89f207c6df157c49f0f7c39f0c7c21f077c19f057c11efd7bf1ef97be1ef67bcdef07bb9eeb7ba1ee77b99ee57b8dee27b75ed87b55ed47b2dec97b1dec47afdebd7acdeb27ac5eb07ab1ea97aa1ea67a91e9d else 0x7fb5fec7fa9fe97fa1fe77f99fe57f91fe17f81fdb7f61fd77f59fd57f51fd27f45fcf7f39fcd7f31fc97f1dfc67f15fc47f09fc17f01fbe7ef5fbc7eddfb57ecdfb17ebdfad7ea5fa87e99fa47e85f9f7e71f9b7e69f957e51f8c7e2df887e19f847e0df827dfdf6e7dadf6a7d99f64)))) else (if page < 49 then (if page < 45 then (if page < 43 then 0x81f607c81ea07781da07381ca07081b606b81aa06981a2066818205f817a05b816a0598156051813e04d812e049811e046810e041810203f80ee03a80da03180b602c80ae0298096024808e022808601d8072017805a014804a00f803600b801a0017ff9ffc7fe9ff97fd1ff17fbdfee else (if page < 44 then 0x8466113844610f8436108841e103840610083f60fc83ee0fa83da0f383ca0f183c20ef83ba0e8839a0e383860de83720db83620d7835a0d583520d2833e0ce83320ca83260c182f20b782da0b582be0ae82b60ac82ae0aa829a09d8272095824e091823e08e823608c822e08a822607f else 0x86fa1b986de1b686d21b086ba1ad86b219e866e199865e194864e18f863a189861e185860e181860217f85f617b85ea17785ce17185b6169858a161858215f85621578556153854614e852e148851a142850213f84ee13784da13584ce13184ba12d84a2123848a121847a11c846e11a)) else (if page < 47 then (if page < 46 then 0x8a0227f89f627889de27589ce27189c226d89b226b89aa268899e266898a25b896a259895a2558952253893e24e892e24088d2224888a220887e21e887621c886a2198862217884a211884220f883620c88121fb87de1f487ce1f187ba1e987a21e287721d7873a1cc87261c8871e1c0 else 0x8dba36d8dae3678d923618d7235b8d5e3568d4a34c8d2e33d8cde32e8cb63278c4630f8c3a3098c223068c0e3028c022fc8be22f68bd62f38bca2ee8bb62e68b962dd8b6a2d68b562d08b362cb8b2a2c58b122bd8ade2b48abe2ae8ab62aa8a9a2a58a8629b8a4e28f8a362868a12281) else (if page < 48 then 0x91f647991e247791ae46a91a24609152450913644190ca42f90b642c90aa429907641a905a413903640b902a406900e4018ffe3fa8fde3f38fca3f18fbe3ec8fae3df8f6e3d98f5a3ca8f223c78f123bb8eea3b88ec63ab8e8e3a28e7239b8e623958e523908e1e3858e0637c8dce371 else 0x9416504940e50294024fc93ee4f893de4f093be4ee93b64ec93aa4e993a24e6938a4de93724da93624d6934e4d1932a4c993224c593124c293064c092fa4ba92e24b792d24b392c24af92b64aa92a24a6928e4a0927e49992624959252493924a490923a48c922e48a9226488920a47e))) else (if page < 52 then (if page < 50 then 0x96d65b396c65ac96ae5a1965e5959622586960e57f95e657895de57695d257295c256f95ba56d95b256795965629586560957e55e957655c956e558954e54e953654a9522545950e53c94ee53894da53494ca53094be52a948251f94725189452513944a511944250f943a50c942a509 else (if page < 51 then 0x9a0e67b99ea671998a660996e6589942646990e63e98f263b98ea63698d663498ce63298c662d98a6628989a625987261b9862616984660f983660c981a604980e60297f25f897da5f597ce5ef97a65e5977a5dc97565d3974a5d1973a5cb972a5c8970e5c096fe5bc96ee5ba96e65b6 else 0x9e2e78a9dfe77e9dee7769dd67729dae75d9d4e7529d467509d3274a9cee7379cd672c9ca67239c767189c5a70c9c1a6ff9bfa6f89bda6f39bc66f09bba6e89b926e39b866de9b566ca9b266c89b1a6c59b0a6bd9aea6b99ad26b39a7e69b9a566939a4a6909a326899a226879a1a684)) else (if page < 54 then (if page < 53 then 0xa1ee876a1d6873a1c2868a19e863a166854a14a850a13a84aa11e846a0fa83ca0ee839a0de82ea0a6824a08281ea07681aa04e810a03e80da02e805a00e8009ff67fc9fe67f89fd67e09f7a7d69f567d49f4e7d19f0e7c29eee7b79ed27b29eba7ad9ea67a89e9a79f9e5678f9e3a78d else 0xa69a9a5a68e9a1a65e988a606980a5fe979a5de958a54e951a52e94aa526945a50693fa4fa939a4da91da46a913a446906a3f68f9a3be8eda3928dfa37a8dca36e8d7a34e8d2a3468d0a32e8caa3268c3a30a8c1a2f28b5a2b28aaa2a28a7a29a8a5a28e8a1a272894a24688ca20687d) else (if page < 55 then 0xa90aa2ea8b6a2ca8aea28a89ea24a88ea22a882a1ea872a1ba86aa19a862a16a852a13a842a0da832a0ba82aa05a812a03a806a00a7da9f4a7c29efa7ae9eaa7a69e6a7969e1a7829dea7769dca7669d3a74a9d1a7429cfa72a9bea6f69bba6e69b7a6da9b5a6ca9aea6b69aba6a69a7 else 0xaa4ea90aa2ea82))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def rhs (i : Nat) : Nat :=
  let r := refAt i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r) else prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet) (r-5054))

noncomputable def seedValue (i : Nat) : Nat := rhs (if i<3524 then i else 0)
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
theorem inPg0 : ∀ i : Fin 64, refAt (0+i.val)<10900 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg1 : ∀ i : Fin 64, refAt (64+i.val)<10900 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg2 : ∀ i : Fin 64, refAt (128+i.val)<10900 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg3 : ∀ i : Fin 64, refAt (192+i.val)<10900 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg4 : ∀ i : Fin 64, refAt (256+i.val)<10900 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg5 : ∀ i : Fin 64, refAt (320+i.val)<10900 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg6 : ∀ i : Fin 64, refAt (384+i.val)<10900 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg7 : ∀ i : Fin 64, refAt (448+i.val)<10900 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg8 : ∀ i : Fin 64, refAt (512+i.val)<10900 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg9 : ∀ i : Fin 64, refAt (576+i.val)<10900 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg10 : ∀ i : Fin 64, refAt (640+i.val)<10900 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg11 : ∀ i : Fin 64, refAt (704+i.val)<10900 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg12 : ∀ i : Fin 64, refAt (768+i.val)<10900 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg13 : ∀ i : Fin 64, refAt (832+i.val)<10900 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg14 : ∀ i : Fin 64, refAt (896+i.val)<10900 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg15 : ∀ i : Fin 64, refAt (960+i.val)<10900 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg16 : ∀ i : Fin 64, refAt (1024+i.val)<10900 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg17 : ∀ i : Fin 64, refAt (1088+i.val)<10900 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg18 : ∀ i : Fin 64, refAt (1152+i.val)<10900 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg19 : ∀ i : Fin 64, refAt (1216+i.val)<10900 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg20 : ∀ i : Fin 64, refAt (1280+i.val)<10900 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg21 : ∀ i : Fin 64, refAt (1344+i.val)<10900 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg22 : ∀ i : Fin 64, refAt (1408+i.val)<10900 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg23 : ∀ i : Fin 64, refAt (1472+i.val)<10900 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg24 : ∀ i : Fin 64, refAt (1536+i.val)<10900 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg25 : ∀ i : Fin 64, refAt (1600+i.val)<10900 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg26 : ∀ i : Fin 64, refAt (1664+i.val)<10900 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg27 : ∀ i : Fin 64, refAt (1728+i.val)<10900 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg28 : ∀ i : Fin 64, refAt (1792+i.val)<10900 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg29 : ∀ i : Fin 64, refAt (1856+i.val)<10900 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg30 : ∀ i : Fin 64, refAt (1920+i.val)<10900 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg31 : ∀ i : Fin 64, refAt (1984+i.val)<10900 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg32 : ∀ i : Fin 64, refAt (2048+i.val)<10900 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg33 : ∀ i : Fin 64, refAt (2112+i.val)<10900 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg34 : ∀ i : Fin 64, refAt (2176+i.val)<10900 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg35 : ∀ i : Fin 64, refAt (2240+i.val)<10900 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg36 : ∀ i : Fin 64, refAt (2304+i.val)<10900 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg37 : ∀ i : Fin 64, refAt (2368+i.val)<10900 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg38 : ∀ i : Fin 64, refAt (2432+i.val)<10900 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg39 : ∀ i : Fin 64, refAt (2496+i.val)<10900 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg40 : ∀ i : Fin 64, refAt (2560+i.val)<10900 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg41 : ∀ i : Fin 64, refAt (2624+i.val)<10900 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg42 : ∀ i : Fin 64, refAt (2688+i.val)<10900 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg43 : ∀ i : Fin 64, refAt (2752+i.val)<10900 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg44 : ∀ i : Fin 64, refAt (2816+i.val)<10900 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg45 : ∀ i : Fin 64, refAt (2880+i.val)<10900 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg46 : ∀ i : Fin 64, refAt (2944+i.val)<10900 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg47 : ∀ i : Fin 64, refAt (3008+i.val)<10900 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg48 : ∀ i : Fin 64, refAt (3072+i.val)<10900 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg49 : ∀ i : Fin 64, refAt (3136+i.val)<10900 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg50 : ∀ i : Fin 64, refAt (3200+i.val)<10900 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg51 : ∀ i : Fin 64, refAt (3264+i.val)<10900 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg52 : ∀ i : Fin 64, refAt (3328+i.val)<10900 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg53 : ∀ i : Fin 64, refAt (3392+i.val)<10900 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg54 : ∀ i : Fin 64, refAt (3456+i.val)<10900 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg55 : ∀ i : Fin 4, refAt (3520+i.val)<10900 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inEq (i : Nat) (hi : i<3524) : refAt i<10900 := by
  by_cases he0_28 : i<1792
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
      · by_cases he21_24 : i<1536
        · by_cases he21_22 : i<1408
          · have h := inPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
          · by_cases he22_23 : i<1472
            · have h := inPg22 ⟨i-1408,by omega⟩
              rw [show 1408+(i-1408)=i by omega] at h
              exact h
            · have h := inPg23 ⟨i-1472,by omega⟩
              rw [show 1472+(i-1472)=i by omega] at h
              exact h
        · by_cases he24_26 : i<1664
          · by_cases he24_25 : i<1600
            · have h := inPg24 ⟨i-1536,by omega⟩
              rw [show 1536+(i-1536)=i by omega] at h
              exact h
            · have h := inPg25 ⟨i-1600,by omega⟩
              rw [show 1600+(i-1600)=i by omega] at h
              exact h
          · by_cases he26_27 : i<1728
            · have h := inPg26 ⟨i-1664,by omega⟩
              rw [show 1664+(i-1664)=i by omega] at h
              exact h
            · have h := inPg27 ⟨i-1728,by omega⟩
              rw [show 1728+(i-1728)=i by omega] at h
              exact h
  · by_cases he28_42 : i<2688
    · by_cases he28_35 : i<2240
      · by_cases he28_31 : i<1984
        · by_cases he28_29 : i<1856
          · have h := inPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
          · by_cases he29_30 : i<1920
            · have h := inPg29 ⟨i-1856,by omega⟩
              rw [show 1856+(i-1856)=i by omega] at h
              exact h
            · have h := inPg30 ⟨i-1920,by omega⟩
              rw [show 1920+(i-1920)=i by omega] at h
              exact h
        · by_cases he31_33 : i<2112
          · by_cases he31_32 : i<2048
            · have h := inPg31 ⟨i-1984,by omega⟩
              rw [show 1984+(i-1984)=i by omega] at h
              exact h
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
        · by_cases he38_40 : i<2560
          · by_cases he38_39 : i<2496
            · have h := inPg38 ⟨i-2432,by omega⟩
              rw [show 2432+(i-2432)=i by omega] at h
              exact h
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
    · by_cases he42_49 : i<3136
      · by_cases he42_45 : i<2880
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
        · by_cases he45_47 : i<3008
          · by_cases he45_46 : i<2944
            · have h := inPg45 ⟨i-2880,by omega⟩
              rw [show 2880+(i-2880)=i by omega] at h
              exact h
            · have h := inPg46 ⟨i-2944,by omega⟩
              rw [show 2944+(i-2944)=i by omega] at h
              exact h
          · by_cases he47_48 : i<3072
            · have h := inPg47 ⟨i-3008,by omega⟩
              rw [show 3008+(i-3008)=i by omega] at h
              exact h
            · have h := inPg48 ⟨i-3072,by omega⟩
              rw [show 3072+(i-3072)=i by omega] at h
              exact h
      · by_cases he49_52 : i<3328
        · by_cases he49_50 : i<3200
          · have h := inPg49 ⟨i-3136,by omega⟩
            rw [show 3136+(i-3136)=i by omega] at h
            exact h
          · by_cases he50_51 : i<3264
            · have h := inPg50 ⟨i-3200,by omega⟩
              rw [show 3200+(i-3200)=i by omega] at h
              exact h
            · have h := inPg51 ⟨i-3264,by omega⟩
              rw [show 3264+(i-3264)=i by omega] at h
              exact h
        · by_cases he52_54 : i<3456
          · by_cases he52_53 : i<3392
            · have h := inPg52 ⟨i-3328,by omega⟩
              rw [show 3328+(i-3328)=i by omega] at h
              exact h
            · have h := inPg53 ⟨i-3392,by omega⟩
              rw [show 3392+(i-3392)=i by omega] at h
              exact h
          · by_cases he54_55 : i<3520
            · have h := inPg54 ⟨i-3456,by omega⟩
              rw [show 3456+(i-3456)=i by omega] at h
              exact h
            · have h := inPg55 ⟨i-3520,by omega⟩
              rw [show 3520+(i-3520)=i by omega] at h
              exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedOk (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 5846, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet) j))) (i : Nat) (iok : i<3524) : Sat f (rhs i) := by
  have e := inEq i iok
  unfold rhs
  split
  · exact hr _ (by assumption)
  · exact hi _ (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem seedInit (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 5846, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet) j))) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  split
  · exact seedOk f hr hi _ (by assumption)
  · exact seedOk f hr hi 0 (by decide)

def p0 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 172760011086313229 216812704546101554 144188127487006746 226811650315716938) (.w4 173610715083905666 172620579333804938 492237441596896734 29208515898717858)) (.seq (.w4 176148100171901466 97896115304867866 385412173886724690 432139828985794550) (.w4 225820178917830714 27515851929622810 63835924980761242 70383792358090))) (.seq (.seq (.w4 171489056923517346 238766468523038210 174028585375045650 41874670810112618) (.w4 483760956408534098 15552993605268526 66653651422347270 216385570231627134)) (.seq (.w4 288491473684595878 288441484992652173 30622019712654238 188945564976756402) (.w4 89165069645318554 216248474632262446 309980999126030342 85792755732123490)))) (.seq (.seq (.seq (.w4 492517895123306834 238908812288400754 262736513448744450 179807262267348217) (.w4 198236769082881230 183037197760664414 70885458677602 11200976221056726)) (.seq (.w4 262692481323312866 198243782991090542 183037197760664410 494918488814892510) (.w4 59050064849737134 76134751077746 375995316407571310 198236769310291378))) (.seq (.seq (.w4 265229256682445102 494735474023142482 262697996234981378 289547298161505714) (.w4 198662133951569030 198099261259980414 179797971956207930 291692040754116362)) (.seq (.w4 309979637562285298 138420690824535410 152072905840734290 229899921106866058) (.seq (.w4 444244803783825814 431996278237891294 444287873331436170 485203737505378137) (.w4 328282602237243227 179801296274654454 421590796675264346 27105523748635814)))))) (.seq (.seq (.seq (.seq (.w4 265229256633418134 435234907003098194 140672460587604274 239055807451695442) (.w4 483651403311822574 313893341994359086 294467591461613870 81141220272705786)) (.seq (.w4 44978579168626938 299987305948976654 76890805690635102 198516272655698202) (.w4 296046244225424730 221457191945051746 393440245281919842 30624626886258818))) (.seq (.seq (.w4 424399383234423018 41869473945031990 83248769377309482 140671391097752002) (.w4 431996278237892986 219480162943048330 138420639276926402 175020357556443146)) (.seq (.w4 435236053806691762 309979903892199730 469295216588731870 291684404068422122) (.w4 309979637824827558 226952482288243550 226813222302717442 431996278237892834)))) (.seq (.seq (.seq (.w4 469339146439694986 198088760455665069 237079542624757122 442972608684569686) (.w4 424399662566151478 309979556062232890 216536099866219358 226813222302724186)) (.seq (.w4 198235678388589450 341646018297705950 174304292035829178 68756324768255838) (.w4 188950070628914686 171495276165011914 179799879036116210 491666989194615362))) (.seq (.seq (.w4 466064448811244502 198234024833385718 174453576644237614 50455255027093342) (.w4 175997570385778698 192859767728705598 186690745847721670 99158947382367026)) (.seq (.w4 90433485097211390 188945427905974382 88740361702019314 299140192474308942) (.seq (.w4 18512466783704110 198233998668530142 138420690816407854 281658856242221118) (.w4 195278498853879870 299995595233367030 354320845588599670 84238673377691906))))))) (.seq (.seq (.seq (.seq (.seq (.w4 83954204759361878 1625776520366414 51868462810597586 216528850097345374) (.w4 435236053758455898 483648843536210226 257454864679770414 145316943707318506)) (.seq (.w4 147990393622569294 237079538631906222 138420643803115478 435518765579698658) (.w4 260720661960659822 375985786180277558 144198508429512930 139967725067503962))) (.seq (.seq (.w4 83811736348461850 226813222362361846 309980367775412306 147995864293946846) (.w4 43981837534959118 368531121935978334 299143490925433846 198092673157242862)) (.seq (.w4 219493403867950830 175012437788919234 191055605189776218 152071127863079870) (.w4 145605883347937110 239055807451695442 226952482370565554 422755037835761154)))) (.seq (.seq (.seq (.w4 161366777208444429 262272480907302410 341653531282055266 191059097262953722) (.w4 424399481876722622 483653838560897470 226952482288245038 145595983362725378)) (.seq (.w4 83954204754120930 84093219964520782 424443887629971446 177407994611969053) (.w4 268186225675149450 18789410507529714 174592196795642230 174449436269684206))) (.seq (.seq (.w4 138420690865305010 164598542304358482 83811736393945314 293135810994450422) (.w4 445510582192248237 179796576152391790 198514687963508894 191052504122336598)) (.seq (.w4 494776197624443930 309979637692568658 226952482288243594 226813222302717442) (.seq (.w4 83954183290556458 83530252825069902 49047214630449142 485205442578941918) (.w4 76918451435118731 481538803391600138 368385587714793454 212693224593502)))))) (.seq (.seq (.seq (.seq (.w4 483510464020559370 191064006357363298 469290398324306922 174449702882188658) (.w4 226813222302715742 83811736393945670 77617160989782006 72437201837498)) (.seq (.w4 435236053757800222 449591865859184946 188946127851427326 341618790409118314) (.w4 293093991093964862 226813222302061818 198235678388588382 431996278237892490))) (.seq (.seq (.w4 420989957837888138 179797353334244198 174307844225179630 421066187828957022) (.w4 327431180872782553 172481207546351830 251294849693193010 138420690876437338)) (.seq (.w4 157419521573196522 239055807451695442 435235396607607554 255199920950024498) (.seq (.w4 172474666046915390 299986584256976182 365572633456094530 251291997403422702) (.w4 265232812743005174 421021782480728402 267767835688243494 309979628992009726))))) (.seq (.seq (.seq (.w4 435234907003097950 483649719709538610 140671391097755950 239055807451695442) (.w4 424393898333765818 388485417708494986 360246866282626 407659189968250830)) (.seq (.w4 2331203362035210 41877406703358710 183044202810650458 138420690942759770) (.w4 175013116442652754 83954183360165298 49054310096111950 424393898355262854))) (.seq (.seq (.w4 485201435824948074 474076731642394351 176137633343538346 169631922740335450) (.w4 163611846536401298 198520623444206610 173741668511847854 340694739683578706)) (.seq (.w4 198653969280999349 177402080528372270 340667999133439498 18801307547668350) (.seq (.w4 336159555016397814 494767878162032470 293100583614350186 70568505837198) (.w4 170367172928155422 395285062 0 0))))))))
def a0 : List (Nat × Nat) := [(2566,2497965250100764594045153938024600769596334085),(1866,304927398693940990484027575821669021261829),(3030,10465911544133296349030501325086724),(2230,5395462648389048957218437038432260),(1877,5753914887955357963728566901578620137160319021),(2420,210650096384358141229150573934609581098696508525284346081522982957),(3015,15129443627236239780462449751642749507329861026753437937770556041193857055)]
noncomputable def s1 := ReplayFast.carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s0,ReplayFast.get4 s0 0) p0).1 a0 = true := by
  simp only [s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : ReplayFast.Good4 f s0) : ReplayFast.Good4 f s1 := ReplayFast.splice4 h ok0

def p1 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 175009624501071645 435245442796293982 226946121497385610 485201950932538202) (.w4 283515814514175775 343052706842874770 193982618208769550 366141922714918878)) (.seq (.w4 466621102088848610 198657018719446230 34274992296364322 385411568218997550) (.w4 172615356277663938 177125291117058578 133216473721845214 68897063074206162))) (.seq (.seq (.w4 174587004100085662 254394462811530874 37226167513846970 87196956651488298) (.w4 171911406981682222 174027223713523698 171634751009403066 70863303302777618)) (.seq (.w4 234825767123495106 152915763205451414 164183815834112650 395134386712021314) (.w4 424399920011745582 485201950799103346 195286796572468439 44685494771979574)))) (.seq (.seq (.seq (.w4 485198515164616194 181772548826236883 171911406907491370 459309585886156294) (.w4 468595756238443162 198234024565483930 231021525796985358 171634265601938314)) (.seq (.w4 485207087734526030 360640937382685083 177404717621253638 195284537694950174) (.w4 191059792658368422 437630721361914266 225115735229532578 226807922334704854))) (.seq (.seq (.w4 231035183764805938 64105936709944690 385411563923898990 172615356277663938) (.w4 485199653126871570 381199107584862619 309979903954595366 367114174759508490)) (.seq (.w4 380807625431122690 99157671747324689 365427832835216174 171916243309106606) (.seq (.w4 68614789100809278 198657705993636098 398082108418230690 171633849156708762) (.w4 176421599378483782 385411576809194866 172615356277663938 152918443119942162)))))) (.seq (.seq (.seq (.seq (.w4 380806483254515158 43982615082505797 478302356611073270 219033869373216234) (.w4 474076731405838938 385420764098270730 234827661467527362 176419709614634266)) (.seq (.w4 49751529078719338 352718092413123 385424345806079910 177404781925176238) (.w4 150664474336366994 84517871995130506 443536769462372690 265936668027204230))) (.seq (.seq (.w4 200493898959890582 234827661340907010 175999279541459246 183033585566287838) (.w4 40608724807648422 367115020607492346 485198515242079702 198374736472740567)) (.seq (.w4 163757656363310430 119139294055567914 405550167436101970 309979629014298810) (.w4 196686698170358290 179799299296671002 9079524356850154 218928924964618258)))) (.seq (.seq (.seq (.w4 485198515015193482 163753120871655359 164878617157902786 139684536398188086) (.w4 138840476592574354 25832753126778814 4716808516866854 49052398594102062)) (.seq (.w4 161078537382856670 198514893844977070 402725809830692010 478302356681065322) (.w4 28651282341499986 218928924964356106 197391489440223958 414265807300494047))) (.seq (.seq (.w4 85503116018125122 437636467947014474 225113849699437002 146866619498961198) (.w4 87193477690757602 265479444136660042 443396001984484066 25831159938886918)) (.seq (.w4 173745813278234114 183033585443083626 40608724807648422 367115020607492346) (.seq (.w4 386259378028484054 179797512448973326 30757165055290550 198616570093576810) (.w4 25830742995056350 197398924047880918 42016198363256238 437628705945921730))))))) (.seq (.seq (.seq (.seq (.seq (.w4 46948152399042118 169659555502557138 183035063058109802 41870641922901146) (.w4 174027954154705738 478302356611080810 39452885771818474 41453149610247062)) (.seq (.w4 146869651714155738 183035153232498938 42012642524959447 307865916667532810) (.w4 18507467364963374 11897903531098646 431993860358222950 83393080371907346))) (.seq (.seq (.w4 60459127262489022 63836410686679754 70886295929958 309980367727962306) (.w4 196687806348073482 485193429739189530 139548240277973187 464646821569966958)) (.seq (.w4 71002065255344438 322783008007062314 150671122793440218 139686658115571774) (.w4 84525293973082766 84233931716236370 359806214524048238 433696153620657618)))) (.seq (.seq (.seq (.w4 200632446217433078 234685811480670350 172629126097344818 81993758274032534) (.w4 234546190536213354 192859716189099530 369509318940099586 391463868718324274)) (.seq (.w4 433684251919719354 75507829394845790 633342489200534 179797482222059522) (.w4 183035063249338374 27655764877967886 402734627570909954 361356526217933970))) (.seq (.seq (.w4 234545074238076066 478302356611078670 42011078885185002 485198549218822426) (.w4 419621416595009379 49190254071711758 27795660577112086 338974661428186386)) (.seq (.w4 227363446175368026 280844263269405882 83953448789418942 234685811456946190) (.seq (.w4 42024736903600434 218923839864903178 485195263585618378 336158356513785871) (.w4 27516560588079846 55522629226266634 468737979682325830 172629126132607934)))))) (.seq (.seq (.seq (.seq (.w4 218783050837329066 110552241370738131 43991917819270574 86769968044508406) (.w4 412718025799567682 196686689622889230 195246390860789018 110555342430612730)) (.seq (.w4 172766681255454794 323769162607302910 148555344916846894 101406709880529418) (.w4 83953032187152838 197398924047888398 485207044890498562 433830263989117939))) (.seq (.seq (.w4 44267899704387206 88041179716453598 272266135627958954 225114919267668734) (.w4 83390004920650146 432840707480039518 198515465422181230 198234776485565910)) (.seq (.w4 173037778347341278 34272406830124430 195273267590013246 234681100072715498) (.seq (.w4 216952144770970906 43704948441454618 374018995770299786 123360134605507038) (.w4 432145043076352354 310120602996777482 171911415422584126 272262158072622694))))) (.seq (.seq (.seq (.w4 83952954896223066 175020362244229442 226803700278046162 416940115869631658) (.w4 478302356603738366 272306662679844330 83963159759761421 374013408022825290)) (.seq (.w4 88882593907946010 30623156897297886 110560710294209066 83953031067962050) (.w4 175012614123234950 468731451287873962 191052032095093994 198231709515449662))) (.seq (.seq (.w4 86489867617506126 478302356781601782 415784315741214186 110554573602885938) (.w4 198665269386611146 44977969565603126 346997737452537078 195286019165850010)) (.seq (.w4 174030213136067830 42016164411151830 483054554257495562 493055817876974) (.seq (.w4 55526177244523718 391333181392094530 54547800935181014 433682572677415682) (.w4 198235429128710590 253598218 0 0))))))))
def a1 : List (Nat × Nat) := [(3015,4543772320359065986921835419729985),(500,319902647468248127519747265310345954582559),(2608,39050616146024870046961788128699359277),(3299,23021260280076182797821075533448713075672526086148),(3032,2810212436532859067801470317055560803942768671),(515,1000500648890122961412006454888221504162865727724174327629645430330353882958651397),(2932,41873217406136997743885590001828986885),(2657,22107821732244870587935965978975263686300978470922),(2969,23878683284359227042308101),(335,2698708707549422679191402539787254634183221258),(2465,1434583461769318087730155578576216785749771850582604357637),(1934,6957748988163503584391700520584292723538031720337935026782303496584929285)]
noncomputable def s2 := ReplayFast.carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s1,ReplayFast.get4 s1 0) p1).1 a1 = true := by
  simp only [s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : ReplayFast.Good4 f s1) : ReplayFast.Good4 f s2 := ReplayFast.splice4 h ok1

def p2 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 478302356610948665 198511509533693418 221605530523514334 41869739942818694) (.w4 200635886315312210 2364519423344770 388518088068761729 177127928319510374)) (.seq (.w4 49765298798533130 91844801801193630 228349600753192258 198521546863617206) (.w4 100000911322453506 92115243859775022 171635326393977154 73965918943619375))) (.seq (.seq (.w4 177404987969967622 468974753857083542 419609631571640958 169519243237987234) (.w4 493420944233982 391885570064058542 221457192062222338 83811736422259214)) (.seq (.w4 234826621983469558 177123895273788242 213380478217834 485207087716578202) (.w4 55101155745768359 407376434905553102 213337922413478 478303516251992986)))) (.seq (.seq (.seq (.w4 370914933062603698 109710638168740622 175014465195283238 444528271582108030) (.w4 482813188959974886 375282343299454478 44685494771976146 226804511961711854)) (.seq (.w4 437356341693716786 83955007866080478 84374703537195342 431996286828089346) (.w4 197391493758129730 16868121290281806 16824123642291301 41869955130890987))) (.seq (.seq (.w4 175301884407911506 146161222674354794 426799668594545578 437348670910179522) (.w4 83955008001353878 84374703537195342 431996286828089346 174451515057575490)) (.seq (.w4 478302356806374214 407414651501352450 346686099764098221 191063898802815826) (.seq (.w4 87478015182185730 437208015256884306 231168714269332342 177406529917890598) (.w4 100001151969865870 83811736419110446 144188131731640506 200493735642597722)))))) (.seq (.seq (.seq (.seq (.w4 444524654974933738 198657014720435670 316779709194900730 48770794769162577) (.w4 68892497372588290 191051142590038866 443401916366531514 316736767896398814)) (.seq (.w4 177414200701425154 84374703511777422 431996269647695686 234831655502681666) (.w4 174027228148341482 331935423558694366 370363987268011170 395125173732188426))) (.seq (.seq (.w4 83952899072660318 196694205792454990 485197793426748698 41599247365742859) (.w4 127019227700069538 242143910741481854 173749511486904746 127732617504692526)) (.seq (.w4 150662039015592586 84235787053238626 173605810469538134 198243348978020698) (.seq (.w4 256890183854528014 396673990403885042 176001453080248338 60459986614167814) (.w4 316735058541216082 375288944658293002 177406525630257674 83811736419119246))))) (.seq (.seq (.seq (.w4 431996295418286266 365565765749380674 198093338697865746 478302356806374214) (.w4 407414651501352450 470838188886663045 36804534730042070 322787195990900738)) (.seq (.w4 229617470875832590 234545074229418378 171777026039945742 217804021614973778) (.w4 213380478206286 177405662134350746 196683300893298634 365565963328369946))) (.seq (.seq (.w4 171912324874607122 194012325006220562 482663260362187490 87187237237896602) (.w4 177272260598370250 166989301362012302 242425565777693010 150670818012631902)) (.seq (.w4 200493735642859874 418065839682689330 177405649394537994 195286830757516370) (.seq (.w4 196687806469964110 444569348426773786 192885415829249557 270855062494450874) (.w4 18799435039975298 11053478854857718 113652688340325846 200493735642335570))))))) (.seq (.seq (.seq (.seq (.seq (.w4 198374800726366954 167694775816098474 485197905356723710 191061283357110619) (.w4 472531393694204950 359803929854281062 174449604061102614 174027146804401622)) (.seq (.w4 314210544514217438 14013488455947054 171207590553134226 277196886576791554) (.w4 477040667014665098 181776255282394362 438891341609505602 234831655660885506))) (.seq (.seq (.w4 95352206091946482 150662021835197470 83672635236354402 171776223120918854) (.w4 196684980200346450 485198536381904154 181765127250158739 329404185378755666)) (.seq (.w4 171775428334268602 478302356576866250 30189678691464670 186701362956408058) (.w4 418074275123242130 83954715832816562 174451515038304590 84517459865834322)))) (.seq (.seq (.seq (.w4 198375539509627230 83391383675939022 196686758559811902 198093132498547994) (.w4 271003117761705438 83954715830717730 83248769271007566 482777855203938574)) (.seq (.w4 18802875488088710 183034990258099190 42152151402091770 198522985563620522) (.w4 198234797860917918 196687565822563166 100007332252431642 83811736419109826))) (.seq (.seq (.w4 431996295418286266 485197801992033858 75740040310379 42868981302243366) (.w4 188945380438775214 42904556636017422 433696123353245993 485195478336213774)) (.seq (.w4 99011625621959795 173614108158528258 171777502636344514 87473586892903250) (.seq (.w4 226946121591231290 163612327506152218 450432889212441158 146865335235581442) (.w4 365570949776741898 296723557393570322 232994303252832510 191062447007929126)))))) (.seq (.seq (.seq (.seq (.w4 437355491395842518 83392264149734914 156010914004273470 84374703537197706) (.w4 374153179114049538 188944770450264926 83955969992102806 179793780066289998)) (.seq (.w4 322646238279611870 366247876349329970 485192665056614414 4445426546278567) (.w4 432140481849663282 231167155264494214 198234016047762526 153760982606879022))) (.seq (.seq (.w4 94622973632124426 241860580175713030 270721746639329938 106471588692433302) (.w4 367548146504247594 450435328958608334 95354070169882626 164595724698454386)) (.seq (.w4 84515432401144602 84374690590165314 226804512024103230 87473586886218742) (.seq (.w4 198514919698273106 234834851140907523 494254549806175 29917150944638026) (.w4 476894972960508186 91135514747671318 83952456750016230 150110372044934254))))) (.seq (.seq (.seq (.w4 88326486049624242 231167382859483834 153760394389565522 450016122899730690) (.w4 174450166489224026 485197978006788742 228641753155547639 153805697522539146)) (.seq (.w4 129129590188613389 458993847107523342 273252628395952410 43853736046561530) (.w4 235249860976907054 89863490526872714 432983128590720214 136729023426660738))) (.seq (.seq (.w4 114925888212906326 170651074569244370 141139323570559618 498068036452525) (.w4 55526267222166010 171922616991287674 444383960403348166 305898138772779074)) (.seq (.w4 306463171823081530 218501073366489594 150804627845486038 114915691930651010) (.seq (.w4 353793668430900714 171913584620671989 310120267743693634 70265934923633506) (.w4 3026794512593690 12891 0 0))))))))
def a2 : List (Nat × Nat) := [(1934,343043510318952522924356872173700780498949),(16,20463253209504643437393242039396288550149569110020),(2281,866180444981841518788656416524049302853958925693682179717180831293444),(119,4543769842963992831525965223157764),(3371,1906769355829011681675196231819275),(2894,1575585025794582223541135893467723099131589331759652921348),(3046,7849889275650782254747395283886124),(2970,2865992883247885136523751523371133593828188164),(2658,159215372581636295505463433242166776232397508762803214375360757764),(41,673482905652448246611725918220),(3200,2372494679666480472515270461422813255411483279182027882561),(2839,5128600219891649478673),(3197,37222846524659588900679388174035255312),(1092,73148424788384808164720717),(3192,40213568965212326766091130865179525259),(3261,37783101173930729463472135),(2960,116706820108995020722934617573016438360029020219768704935106546642810153549831),(1002,1563326559324524807989146444533144020743928372490043506718),(2513,3432968125660069068860029774194672780118604461197683441694),(638,309816427087577122822802056732711690455233372103098375),(3222,1240305658170307994859683693396587962144706170160463696872793666985991)]
noncomputable def s3 := ReplayFast.carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s2,ReplayFast.get4 s2 0) p2).1 a2 = true := by
  simp only [s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : ReplayFast.Good4 f s2) : ReplayFast.Good4 f s3 := ReplayFast.splice4 h ok2

def p3 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 356710294805099097 198098002882135270 195278850865434558 447770941508105806) (.w4 27374087938050554 71144305756013266 174584865042269294 398930647857432342)) (.seq (.w4 353749047967427638 83671007444929374 225113119572954338 191063761489171186) (.w4 196687308100147262 303476006192095854 388377252098016878 200628464612481082))) (.seq (.seq (.w4 368917404725483586 108019460539223186 240595063630144426 238908756577946130) (.w4 116750514927376658 316357496560359706 100711749779007733 462114839507045514)) (.seq (.w4 114915679191901098 116750515061066538 225398378517697326 485199395475233050) (.w4 395685825801921311 191053251441665410 176986313433125770 353890468475114138)))) (.seq (.seq (.seq (.w4 68758846738601486 399489406036947702 112665635905932566 113650544948225574) (.w4 83956841949239738 218360263049685698 219768316352214298 3031622171169646)) (.seq (.w4 343660569274553426 192881640506459497 167551959358707206 447624075323839410) (.w4 144190584210133170 152069426783783250 153056646727667934 267617735099618826))) (.seq (.seq (.w4 198234162004305738 174027146521942662 229198041426363526 475034428971620726) (.w4 415532062455697938 83670981736862066 175297335822978966 141796629581861110)) (.seq (.w4 427361235537703658 230752416131651086 3027194057926182 183035063040672902) (.seq (.w4 96056293343040338 218219525316354662 238909173340641342 200628468907319814) (.w4 226101653592676418 219768316343818514 49329364065260398 64105936740484690)))))) (.seq (.seq (.seq (.seq (.w4 398922358510912146 309883572064032214 200622653549653349 172346134060308546) (.w4 399488181826686766 141797682074820330 327288630664696502 172622778272519630)) (.seq (.w4 235257308435649266 32158630116137222 376549212726432058 352370142945898) (.w4 635017575073566 171495289279285030 218501073365570870 28048837071017430))) (.seq (.seq (.w4 45247826651065366 3031441694463406 235249861204449342 352370205066030) (.w4 635017575073566 171495289279285030 218501073365570870 491807318785963211)) (.seq (.w4 195274646272945510 218354297105615542 218501073366489594 373637357936258122) (.w4 196409153092788825 385138623124937138 179799032900694034 198665475536529786)))) (.seq (.seq (.seq (.w4 191060596101556686 218360872689014274 234126164392876674 218501073366620666) (.w4 17252495096484618 55663633002463338 196692814121336850 157281892720424414)) (.seq (.w4 485205704930560330 97751555536493619 152783211693673626 176419172691942450) (.w4 218360262827648086 116749037520098774 476162776733914102 161502326294519478))) (.seq (.seq (.w4 167135854470569294 147005316824903698 83389515287039794 332646881482837218) (.w4 175294604522492230 408924998300668750 174032197487498670 2749867952385558)) (.seq (.w4 238767812821193486 233983219354245766 171495297684544030 220472179879123206) (.seq (.w4 352370225255278 172761269544486686 485198257387283046 368521687030869527) (.w4 423458725018015810 218368543694988909 366270818897048858 54114519909214830))))))) (.seq (.seq (.seq (.seq (.seq (.w4 487141963253880898 198656378784646374 153066589536067302 79882854984912514) (.w4 54114519909211634 330524549133701702 175994769739157298 449029998602557810)) (.seq (.w4 238767198659745346 485198493767243242 102818482841105443 96197627690816698) (.w4 183043433946358906 5142160337082398 83248769381503738 431996278237891806))) (.seq (.seq (.w4 366275144007622686 54114519909214830 449029998602556406 238767198659745346) (.w4 485198493767243242 173886580902376483 240879313293090946 208649702560700214)) (.seq (.w4 208086735449691942 207242349150279442 206679420671170382 206116492192061282) (.w4 205553563712952182 204990635233843086 204709177436608414 204146240367695786)))) (.seq (.seq (.seq (.w4 203583303298652090 236374815972333438 211886480113211342 202742237042518938) (.w4 203020009763178094 435806833312214866 263957830375904686 356566336115383618)) (.seq (.w4 205131884069458702 109999651009540306 208790560328069594 385698489414129622) (.w4 238909173098550786 71144408990946794 217234143708120442 4862085717760034))) (.seq (.seq (.w4 478296511101872298 87895584798085882 144188788878150366 201471871494588762) (.w4 200770258630809170 83391139014056418 143345480739916094 289299090794547538)) (.seq (.w4 218501068881723586 179798143775213058 198622192205772258 31319397715488742) (.seq (.w4 176279118037031395 230323932970819702 220334423104625958 356571434241561458) (.w4 54118875203048206 310120542596170618 485207087735184666 116463533956575059)))))) (.seq (.seq (.seq (.seq (.w4 181775671088714938 200483638190606926 478302378089584706 92866365131002870) (.w4 292957123117260033 198512703495540802 173885240957933070 191053577882241614)) (.seq (.w4 366269461823429650 382180881092903058 83811736358818374 83248769231948146) (.w4 431996269647694422 200482203606261790 262128913069447234 310117995941533162))) (.seq (.seq (.w4 485197977932082946 188941317558938575 52719196867996622 191051975827064806) (.w4 4862085717760030 478296511336229034 164604155866452730 83953143862071198)) (.seq (.w4 6834596892838222 179798186590798714 426273474959447618 52285259134862981) (.w4 188945315892242686 132648048536263974 175015066543396270 417089031110597050)))) (.seq (.seq (.seq (.w4 174027928246228482 310116865945175514 217516417770657078 423419911373920298) (.w4 269728613116215442 85079043768920686 150662021835197470 83671278026688866)) (.seq (.w4 83954286360856902 6834596892838222 54120232396063610 485197978108892670) (.w4 41878132477171755 188949228888724298 230752815447355494 83952963460077610))) (.seq (.seq (.w4 432000349991274830 310120272169861258 423420396970122738 198228909121143562) (.w4 197391614033860162 31320093426267418 217278304715740670 177402080537417229)) (.seq (.w4 263959118715499178 188945453330929162 385833592101875690 435946132162026006) (.seq (.w4 198235794111279578 54120228117615510 238773606887915598 83954935213659626) (.w4 84374703537195342 330524557723897858 396726066 0))))))))
def a3 : List (Nat × Nat) := [(2513,3432968124746608220282021684530006224504054802054797180958),(2156,23097912555249139418250720325188927500),(2247,1658213633265059870796172789908007558104503032069543980345832342126608),(804,1373265678278745651861341805301419743271513291889635016718),(2201,37222521988765399088495150734586216461),(1804,2698718240773196712771414738466712444858056804),(2949,2497961165880742176781886608580063342815846413),(3008,10035537725191448944657),(1656,1373265679832126428828790785445640538417858862801561460747),(659,95901754559981323964963264708198136042995436851160048582010416343385920225289),(1543,87069302056875666272098019642941382688),(3026,122135154213943453612374456278772110521869523220445320507979178242525255311364)]
noncomputable def s4 := ReplayFast.carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s3,ReplayFast.get4 s3 0) p3).1 a3 = true := by
  simp only [s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : ReplayFast.Good4 f s3) : ReplayFast.Good4 f s4 := ReplayFast.splice4 h ok3

def p4 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 431996261057507145 218501068881734722 431408586425307994 230325513435415782) (.w4 366275144079973670 174022254414339114 105908080412131406 83811736397090770)) (.seq (.w4 51441203595522038 175018841641528010 408220241355544634 441853344356964418) (.w4 353533850234698 174315544987244574 198234338120893306 51489543711167978))) (.seq (.seq (.w4 69173229368978469 132932388354730154 97187248132787898 310123055015466414) (.w4 102258243183252306 431996278237891522 234972998780655170 425955492720224982)) (.seq (.w4 183034590455999554 55386251574711786 353800281856058 485197875008837662) (.w4 431712583069631927 441850685531302122 353533850234698 217240478955153558)))) (.seq (.seq (.seq (.w4 174317975776996690 31319475085187138 398688927208772598 198516289833480853) (.w4 146165874142942098 161786781713633494 183034590588900166 105908080422752298)) (.seq (.w4 296328152748724058 327465243988530646 341924229813706385 40754792648610730) (.w4 1483007415096750 77757902605583742 211121266439078 6544497225957378))) (.seq (.seq (.w4 2047301551326074 83811736431039570 174450720515370998 226944408026165022) (.w4 465257759214998998 24417956814725629 44830849746666630 232571175733765210)) (.seq (.w4 288166069918044482 2046034402157058 83954204791215186 216390006929557838) (.seq (.w4 226952482288112478 424398416748549634 470746521259414258 7262177665418645) (.w4 31328455839789186 470746521246700534 327432722574811133 138278875264524514)))))) (.seq (.seq (.seq (.seq (.w4 465744573310244310 440839213194354022 177402080305549010 465770724220546630) (.w4 188954283721426710 470707707634715702 31320140822020154 196687561486832630)) (.seq (.w4 175999567364035426 365530505433518886 70568709922290 268225275362095194) (.w4 262551847035155089 437911728176829962 152069976560308438 174449702583473666))) (.seq (.seq (.w4 228072438055505754 174590225411150578 485197733280027502 183030347009818682) (.w4 239055807451697602 176000413407457054 196686126960284514 296188002439116254)) (.seq (.w4 83814055941177402 176000413407457270 239047964946535414 198615844244099938) (.seq (.w4 40748405817149698 126466976512415242 367966175701832526 31319402046109262) (.w4 138279923271406582 105908080416731218 226946254596802898 105954951443847814))))) (.seq (.seq (.seq (.w4 401011238444807777 188945908720150762 373450299339119914 489842787578486070) (.w4 14427102336066154 211121344811050 6969067829264386 150386190373945534)) (.seq (.w4 435237737381568542 228213175532060730 179793097188774754 174449457819620434) (.w4 485198493450574470 173886516259749947 116323818462584830 157982626137180482))) (.seq (.seq (.w4 110139705543827614 277047511998993250 2749657418761038 234126271712013450) (.w4 55520954195057146 385833514396090858 170650872908028442 293831617131780154)) (.seq (.w4 110129719710659901 83395038852193591 83671046099241498 171071625148041594) (.seq (.w4 24006051051320798 418206229271876498 337879852512907634 155028173863854833) (.w4 44966119466541054 234126271978739214 44691726027430394 418211756894786354))))))) (.seq (.seq (.seq (.seq (.seq (.w4 188952316757084482 139125984545676598 233988227216251310 55520954215373314) (.w4 309974844529644298 55380212462457694 218506107068164822 196687299486356210)) (.seq (.w4 338943295997024562 256642573329829170 119277618139701154 54537754636126750) (.w4 150096533556627778 68475842931921074 174449487880718174 172762446153325190))) (.seq (.seq (.w4 450999342771058142 44685520681771630 386828259256898342 234264689935196666) (.w4 381583856235385646 42012642486457166 264521355942106634 90849684553274082)) (.seq (.w4 188941016726704978 119175530761491966 231164960468701077 83671016095027858) (.w4 147994263082045350 306039047939233294 54537939280410046 401453687681385842)))) (.seq (.seq (.seq (.w4 226941839294147426 198234024790529494 238907210258125650 30753836456939378) (.w4 235249886713287930 81990119364343262 176001264005355018 83673021835057578)) (.seq (.w4 198655481240031130 176280995034502658 462961926423295454 97041468652459530) (.w4 434108985795354846 83670998854995846 174308587106799518 485195873464026502))) (.seq (.seq (.w4 139696102990984967 90989331224534358 40608351308548470 83671046179984198) (.w4 85357778753757910 230183169486172210 299989882954784026 51025476591499014)) (.seq (.w4 110831298218099046 64399154100895762 68200032975259422 198234093425330434) (.seq (.w4 170651495560450898 188941016649638390 176276343551497526 484068753769175634) (.w4 171071740870198798 152921568903542238 257621168767701926 32874996125739814)))))) (.seq (.seq (.seq (.seq (.w4 44126900034929774 263390220194874534 64252249221045522 258185995530995486) (.w4 81148792503737262 171073708025516974 171492012011620814 91132731438475794)) (.seq (.w4 84234670363053278 83954204903149570 238768070737072126 138562107151815990) (.w4 81985644360611294 198662542353835602 83954204903158166 432139828954861566))) (.seq (.seq (.w4 70870665244127290 174450166323545614 191056408379071106 176277932722690350) (.w4 152917338360755678 267617679248527230 175294127533394038 416099539277520042)) (.seq (.w4 177261484496457630 219200762052938058 110835168112881754 198242009167500170) (.seq (.w4 88317981813183326 138561376814044470 51868999495518618 69644679328630346) (.w4 147988031084634109 68194367776952498 69600029147468682 198234132080033794))))) (.seq (.seq (.seq (.w4 485196719582550662 284822008482406907 188916291617368437 172477144262454230) (.w4 69635243281549078 171785049123400213 390630864247654086 79448178415437030)) (.seq (.w4 76075417883061630 345547585885378062 309982021168730902 61155672198419918) (.w4 69605917607269458 170650898661578238 409765295555679066 91129063618315806))) (.seq (.seq (.w4 373452884688832902 284788370115594650 231165913874370462 198236043266823050) (.w4 485197832260751202 172479167192008635 230183169793920894 373452884688832442)) (.seq (.w4 139967725254415886 175999283812174162 198234093504239706 88317981813314398) (.seq (.w4 86487415151991090 219389366934767042 198090490949863617 100712587499345358) (.w4 93819766 0 0 0))))))))
def a4 : List (Nat × Nat) := [(2832,304926234625467953982017011958207792816160),(1905,279806488733489986774516244490),(752,8835023994491340495560036747657100930040595842279284398497760732068192288),(3480,5760548501971704662288509962543133),(14,167636706416577220896762081459661938112537207239090208),(2087,12103656079376563879156742712308783624954636810085835513004061),(1869,4888627752075699028366939716173963),(2223,11249841497275548599212954584442253170541684630006928893853728),(2849,180358530273700655417689738956451367114462676549902368),(486,179609784660358731795936397382228313175854640150208519),(2174,11450806837012910382377007558393571460165475386040120179540013),(2023,1143933673401298068737826873489),(2653,4908922542591564972960515424878731),(434,116255280094212469827105586926026521843332285104435741167609139521077780111389),(1558,46953238080839409226684132882819561642147890069576),(715,6071548066904738309605392973191636377299775246667102193958257089748345657355510702096)]
noncomputable def s5 := ReplayFast.carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s4,ReplayFast.get4 s4 0) p4).1 a4 = true := by
  simp only [s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : ReplayFast.Good4 f s4) : ReplayFast.Good4 f s5 := ReplayFast.splice4 h ok4

def p5 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 299993520722619953 170649425244131250 434391001683137454 140669900736497994) (.w4 226811650315848018 300031947923592706 19504093342406213 245944346964071674)) (.seq (.w4 170659132021877266 83952529669566522 198235674090737662 235360217174317698) (.w4 60595827458252462 299987443614818922 220889813882312150 409206421683770222))) (.seq (.seq (.w4 50456337417056346 300031947860148706 196404931114377021 490827267035693934) (.w4 267760031596618746 299994654500262754 179794862520603566 434389640240239498)) (.seq (.w4 113654981646420298 226811650315848018 490871982133417474 349384081193514657) (.w4 132232729583228414 89162471402320482 115910578180395330 226811650315848018)))) (.seq (.seq (.seq (.w4 490590507156706818 453844149767059025 198096186189357717 489279154663796682) (.w4 291683343211496586 86776226193151226 196409853066941522 14285561635878518)) (.seq (.w4 434391577286611698 144047381426278626 238767198667485178 160517167198746078) (.w4 40891475424518478 43993369657290710 291683678215934886 188951208753837682))) (.seq (.seq (.w4 89163944280134386 85792755672355722 432138853972250850 238766489971267886) (.w4 39618369639486954 86773437718705630 458601423173129298 361349546790032246)) (.seq (.w4 176983454102656522 493081025466540366 40615669806608342 89163944575304930) (.seq (.w4 152069474053722434 144047381410680714 16966153970069498 175993812087932490) (.w4 198234093324152890 489279146203616090 152920276289041886 398791611456856251)))))) (.seq (.seq (.seq (.seq (.w4 80573154999206398 228214008719418442 309987016630145890 170647582786530170) (.w4 143906635607509478 152075852161812870 198241940179716434 198655708827293998)) (.seq (.w4 479153476467144158 170649691695810970 143906635607509478 432138853972248966) (.w4 485199777728239106 170786245926886687 258192343574582354 174308621621468078))) (.seq (.seq (.w4 183003285642876334 267758837894030218 309987016630147414 70379493335570) (.w4 218646844701486402 262276247615510662 170647582786523994 143906635607509478)) (.seq (.w4 152075852161812870 198241940179716434 155450515377953070 46374408185427422) (.seq (.w4 407658365016932362 46414927939971674 211873224010765 344174234316767234) (.w4 46385107986749642 42728875474229790 321238550759150398 378945662642754746))))) (.seq (.seq (.seq (.w4 172899270943118198 375000413087011058 309984980465688674 485900230998831698) (.w4 294780727655863214 85784139995745266 144188118846475486 432139665725919230)) (.seq (.w4 238766421251797098 174310300890372746 195276643229569930 97333636662670814) (.w4 30757135137836690 485197767633212926 41872050803481887 84659593148313590))) (.seq (.seq (.w4 83391134721970050 151790035012229518 152915741696143750 446117460758829706) (.w4 337149836969977925 84233953103646542 196404750885260850 446073527432709310)) (.seq (.w4 239047367863112182 110697084991641090 123053363619108270 119419489156534722) (.seq (.w4 124764039327066102 18372287570715254 88177523304104798 172907225463591982) (.w4 27375165924649146 309974328840618706 488853622219806742 86777149375318710))))))) (.seq (.seq (.seq (.seq (.seq (.w4 174308651559363062 234827656986956682 366882254852918930 124773578197241621) (.w4 327856863562763534 144199062633392394 99716047488748534 84515415193882394)) (.seq (.w4 83530265659509074 432007033170889054 439600917414488250 231027508659695730) (.w4 196403170240695370 83953447977465310 237923976530043870 226804512287693054))) (.seq (.seq (.w4 366882254852918346 327855398769336941 122202745346142330 375280264468434242) (.w4 241866833446766922 439608463820131882 409200370184958066 198095434625780130)) (.seq (.w4 155308536638150158 192884733189624722 42433175408284754 226804511985173694) (.w4 195278636164780890 446073493252543306 173180660259259135 99713822904224510)))) (.seq (.seq (.seq (.w4 354388529580602 96485901345951270 173747350795267438 83391972241089963) (.w4 196409518424791806 173745800442484226 146865528515925482 339297707137242194)) (.seq (.w4 367122734327862781 436640619870752994 485199412629418302 88879772288981759) (.w4 364875062175666962 352618987980686 409200370275387166 243130881092946338))) (.seq (.seq (.w4 198234338269397754 231025906663494446 234825767280120714 26957287486854634) (.w4 102110066589869483 88878681291694962 403570233630888722 186697252986989775)) (.seq (.w4 79873797054604158 414442781240393738 168959170996277681 334223727303005702) (.seq (.w4 375280281644502417 42297501814694782 198094077534348714 320820019074766074) (.w4 150529032504681450 83671896571972834 127863901636331866 231027628918771238)))))) (.seq (.seq (.seq (.seq (.w4 195277270300036170 478303735302003046 60456103682314090 200627914839501874) (.w4 364864375980628498 409196203751047890 172760638035138026 375250682144297714)) (.seq (.w4 186698034403685726 30892808628802550 196401121743405066 241725971666506586) (.w4 200627914856143578 198652818155837970 327851353042916842 30904168055149462))) (.seq (.seq (.w4 156012602280149871 228781996571692254 485199777742133970 354281412540107) (.w4 409203200312153482 493501373924581894 196405214622977094 198652818155840598)) (.seq (.w4 327850670143116778 74804411666502550 198380358549318634 60740078368265138) (.seq (.w4 299704499547091870 423982354729080334 183033585525661786 323490883040128258) (.w4 171073093785425418 68334009945754890 234826622000638658 226946499488457830))))) (.seq (.seq (.seq (.w4 92116837320037866 164173323235428722 83954866454464834 238766391462277134) (.w4 176424429812913614 291371658775565826 467746628488336226 56799647998352962)) (.seq (.w4 352816596977186 79730224547299334 60730685553453966 172760573511407118) (.w4 88175620764145738 435655440056649622 323487425591187814 171785173789119918))) (.seq (.seq (.w4 234826622000633294 238767172905018470 327291955027842562 411835535694173078) (.w4 80015028124058770 265643863008420662 200628451691402766 176424446963554834)) (.seq (.w4 27094395373532867 41167289683347270 75653562213401266 192890728937988919) (.seq (.w4 77627683732132706 196404548771055582 359132652069262078 349702694844573393) (.w4 183030948662812225 395438886956381342 0 0))))))))
def a5 : List (Nat × Nat) := [(2782,1373279150493052277481989773800675111116403627850262446097),(2131,46953238057698878398940750893943960145871520727099),(3487,11249902800839084257132460226731704456821354739161823623733260),(3224,1961761928923388153309140862255075832073096395687201185809),(3485,212282894555254918759801527042311332506167677604500821929573359621),(3476,3150978467447792075200862883100349979794850878185149825055),(2094,1213257711839471932408119910575),(764,319902647711641996037243378109522033311802),(1863,808896318785588732678865315846449308156808808126715993666321478049802),(3169,2620642488226042165085385503574531679602556973),(191,21468303278520161560900770438741065495015674298413),(1727,12706294625867670840801542630575761067780659755156982827851821),(2410,21468303278520161560900770437671046246301948026908),(190,5132031528644841020081576504115339),(2867,37222440720459261786115705690535469061),(2374,83746495738741548607778676650944495688),(2944,180204344432975545655711033736154437760521838513471319365155921951),(219,62263849030123172510441477),(3506,344405969339219944532203741254599230759051),(2177,12756621779429432532430376172355200699233749343379466263986207),(2298,2497976138305454655062596868138654846608211999),(572,2497976138305556094354363709179501445256839199),(3504,203241407616329265959194881715909108854113227492962066832661372959),(2253,38882454450288699329143190161602224133),(2551,525608501552159844281630438903222223573696441538505222594272967040887579337101328269521043500),(2484,335271037736869505542621715869308828878662796506701963),(2809,523573952374154887664700197717189776289887399204615545431854023267001434479074008249060098079)]
noncomputable def s6 := ReplayFast.carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s5,ReplayFast.get4 s5 0) p5).1 a5 = true := by
  simp only [s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : ReplayFast.Good4 f s5) : ReplayFast.Good4 f s6 := ReplayFast.splice4 h ok5

def p6 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 359091703737428965 198379168721603634 177269335731540654 75655400170010306) (.w4 166994902080882518 99716047550616070 136025593630755350 68330595442822294)) (.seq (.w4 493789231478419470 171775376794654126 241582880454023474 218924325157542614) (.w4 238767172905145926 196402749454879130 485197875151833546 108019559325672427))) (.seq (.seq (.w4 432852248277616978 425529036900079954 117452355533212822 326444750193014238) (.w4 280715882203384338 83390232575815774 239190231420967958 117450654787639654)) (.seq (.w4 196405214809885130 374341341728803226 86486650767484305 374265408056659210) (.w4 302799259633912346 239189411097284158 302837884317666374 26957115583960585)))) (.seq (.seq (.seq (.w4 364872682737829042 414401545223340810 138850174879860510 196687621606806410) (.w4 217094192344151322 238767172905145926 115762577921348422 414301073178430886)) (.seq (.w4 139546260059138093 326453311201677074 139686443429465646 83389524228907098) (.w4 432853210494213502 318703562492162142 107315867608355150 172761316496968218))) (.seq (.seq (.w4 228775760423885454 88174675871340850 131241081749835018 196689880759473614) (.w4 198095301455983898 168962786523592158 192889642281014790 198511518112882874)) (.seq (.w4 27384576488843030 96475559175455442 493367753451308830 164318072302538602) (.seq (.w4 414263350471889118 239331398406051330 217094192344144178 88174675930715718) (.w4 196403170159825734 197398924047884702 414310788430240386 170647162171107717)))))) (.seq (.seq (.seq (.seq (.w4 77315122682989638 81418829759187122 198374899667632146 134906591609563730) (.w4 277473684353389334 156012602064450382 90850882867629278 493639285252630246)) (.seq (.w4 403851594097963022 183035161837111154 173744348652047930 228492584601726462) (.w4 241724008786499942 218783351501689706 171073583435683918 110554595054651850))) (.seq (.seq (.w4 309983558885510802 196683279416899270 198236038944339226 71448240567774) (.w4 45812271095948974 181763598119796974 198375410593501982 318703562266446754)) (.seq (.w4 115912223318816094 83952684353922790 172768562430544194 305900307771496806) (.w4 117448125048231494 493364725217299526 196684980225640858 485199777700853018)))) (.seq (.seq (.seq (.w4 364862903181810383 27374422948516642 83386972867592914 281135620714858270) (.w4 176418781942715274 131246948674252286 196685912210607174 234826621955683610)) (.seq (.w4 88177257209730538 432249252990094602 83389944789935150 447759851920755018) (.w4 198092355068567350 138840915004569298 170651186323067694 197398924047878554))) (.seq (.seq (.w4 196402749232192130 16938603069251998 8374381206505686 60729611532960062) (.w4 280847243906716718 171914009662002702 488293442786632750 234826622081634250)) (.seq (.w4 88186633084144026 16440827803536650 241864746318766701 175157726975210974) (.seq (.w4 153347660962010638 404551484674479626 325882900800148562 198092355379331538) (.w4 115900442223125482 83389523883135346 488863419385982990 174873310973597186))))))) (.seq (.seq (.seq (.seq (.seq (.w4 200627970683509262 478302356472928786 117448125051901418 485201731908998606) (.w4 481955531036079687 404555457235460622 171914039799649674 488298661007527582)) (.seq (.w4 200623928990053958 234825836000649718 197398924047880138 35691948557441666) (.w4 70379541170242 79730211736715270 451849146077877294 131664028618134922))) (.seq (.seq (.w4 177405627872908802 90111286581331210 369651641226303818 152070393158374142) (.w4 175996569399396850 375252610276724978 171920592949452966 114923439990051578)) (.seq (.w4 80164991362334738 134624382295160466 198375548184889022 169382732118822322) (.w4 362478564650587058 84377495428337962 436229028963354946 478302356524840502)))) (.seq (.seq (.seq (.w4 238771021160977918 228494294039337690 117450706289498770 91132765899527630) (.w4 485197445496376542 395134356675933751 485199541478430186 432001015692440171)) (.seq (.w4 485198540643971206 181763009981624455 483655273088095086 452132364906072538) (.w4 198516281334501106 328416343008677622 157142569335726194 154613469056928278))) (.seq (.seq (.w4 117451483657867506 132228932818508078 142220615846794670 174025935466865766) (.w4 77912383140115934 324341484109760730 169383625462978054 441293078753252274)) (.seq (.w4 142221294491742198 433690032950547310 435236706649053706 441332386194594098) (.seq (.w4 325882900966085713 441289646977131210 197397721492293310 300276666753160046) (.w4 198656924386004938 132226875655525770 174027953935814302 485197810633346314)))))) (.seq (.seq (.seq (.seq (.w4 176698139634479359 395268097329531074 8374346825930254 176419168279003574) (.w4 181777492459332258 104782249257935466 313363083966483334 174308690164527358)) (.seq (.w4 83671969656412518 218923784030591782 59041040678202302 55520954538721282) (.w4 73114815270553822 218788200352645126 435236706648921666 198241987453196594))) (.seq (.seq (.w4 15179271430935294 41880988522067265 87189539233797370 249612038283399974) (.w4 174306972200673994 485198609507228254 348825344863019723 171494395656738222)) (.seq (.w4 175012652833387978 484538795095693330 15451705402403365 31179240176686265) (.seq (.w4 18515571845825662 211746008766021922 212731167035430794 213153349436118890) (.w4 213716277915096918 213997735712331586 214560668486276914 215124370059499302))))) (.seq (.seq (.seq (.w4 215405080532424482 215686529739593486 215967987536697086 216108707870217966) (.w4 367542228011259614 165441756033652230 375287622092535018 198240522900805538)) (.seq (.w4 239471354270913370 213294585146054502 172762192777648206 196400507370804734) (.w4 477173221495117230 237505711057736694 216953454898649698 198235420468392122))) (.seq (.seq (.w4 10344405332727274 225115731155419138 271558469870400990 207950838332326422) (.w4 203723740139689654 202738543360415382 202316318224094846 87474828159161970)) (.seq (.w4 350230825690271806 234686378431027818 14298249146472306 72170535322994) (.seq (.w4 201190383742691774 216390041108158478 123219332699198926 109296242620436510) (.w4 111775946 0 0 0))))))))
def a6 : List (Nat × Nat) := [(2298,304928727820490070198070857206263529865247),(3505,2698695096254745841653770699167668335335792736),(1715,2687558337941123182233638605753439086806040648),(2151,37222745095274969003680364387256303680),(2050,1025082060307162529490447106078),(3473,37222745095275875698045075359137333312),(2626,3359417319804095763379314973173113501891774589071520833674),(2089,4884198073549555528945631144749857664731250742),(3469,745936171035792386578489364927524771463199),(3226,21742457497786570166927979819976813956880789143624),(3105,1332091189939287878076981837896),(2133,319902647447953336402038267454369504690248),(3135,304928561768437312864808654968546352955464),(107,318541517980269582547594338102446413054024),(2226,11872351837240232098111586580536291936046473467389183899993416303068643393),(3442,767085509826688766004836993888306550723343929517232096814068082763220968448196613),(109,408376062745915940060441530850024297414661),(2607,20463253236734544457837755494577065203788371189788),(852,122364765844385620779230077254906225355987139338379716994407186771215517407413502244398659022223086845015015396823170013005602821)]
noncomputable def s7 := ReplayFast.carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s6,ReplayFast.get4 s6 0) p6).1 a6 = true := by
  simp only [s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : ReplayFast.Good4 f s6) : ReplayFast.Good4 f s7 := ReplayFast.splice4 h ok6

def p7 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 55520954209078609 197391485144345302 265645357379557450 172758799670519874) (.w4 244533939520608906 218500953292347698 485339278264440386 96349595582445022)) (.seq (.w4 310129665150489366 111404788263892450 239048647884610146 72170508190102) (.w4 198094008647887294 115770167084780382 226946662556569934 218500953052360742))) (.seq (.seq (.w4 485198540776085058 171925451646078047 116747233795583158 114634204238517042) (.w4 239048647884479082 172761943684749326 84234511532365310 83673193611342186)) (.seq (.w4 196693875129654054 198235622335387714 172477190824375774 126854473812620770) (.w4 195278185148517054 24283274954474662 474076254932636454 127874819541500342)))) (.seq (.seq (.seq (.w4 176005464544577882 218500953099802114 200492026167362306 485198536454379774) (.w4 388366939583460835 292106719503385830 172484892429194130 218783029381896810)) (.seq (.w4 115909345582455306 79869300343900498 150530505623666698 395133686388951386) (.w4 239471998498450114 239049493955549490 218500953099671042 363786030149080642))) (.seq (.seq (.w4 41875362353189969 367119796451083394 217094192361190562 436649531627602690) (.w4 395126616941991382 485199786316600810 171925443056152699 292113166548805274)) (.seq (.w4 109989909931824118 172900598250811514 102250185745566042 395123060908035294) (.seq (.w4 198102826413537002 237642509953078786 218923779735624342 226805757670398478) (.w4 6550961328429362 225115731155419138 485383220048106286 172899571815355641)))))) (.seq (.seq (.seq (.seq (.w4 198240505670480490 234686442877164178 226946121535395306 67765927627789782) (.w4 225115731155419138 478415766529446806 429465692307666214 237642552889519562)) (.seq (.w4 216816711739316298 412481201083848718 328702787299909633 476050612868678742) (.w4 388367506520999246 153621031068042470 186693657894128686 31043682398049530))) (.seq (.seq (.w4 412436486021120182 39899462422701722 55389764412838902 385834949022650742) (.w4 244536726887663946 454094877438980458 218783042247268358 226946362049370190)) (.seq (.w4 198235420468392122 14285055006676458 200492026167362306 454139497611204862) (.w4 237920222423092429 231129665506843234 150241471857896410 115760121155750226)))) (.seq (.seq (.seq (.w4 125052788846999006 320539785349895530 72837704057301702 244252318534407090) (.w4 14291475962070282 225121086629546294 234544983972976078 218783720834144782)) (.seq (.w4 176737219387004430 8662822563290993 488997950531381190 478442677429013374) (.w4 239329491568502006 226805083378489346 56224942481544662 196406035150209026))) (.seq (.seq (.w4 55380212479624302 55239470690009342 195285117218269910 239048647881726474) (.w4 200487233168808010 325605642361353694 175299148224860950 485198609487829006)) (.seq (.w4 244710656037257463 177404769124292105 181734779981862986 8378023226969582) (.seq (.w4 314066887441063578 128289687614457114 313359179882633218 218500953099671858) (.w4 69037731849771670 493459550579646 79868909057279530 234550799048572938))))))) (.seq (.seq (.seq (.seq (.seq (.w4 200487228911457770 283274677739005030 222448135212837685 394006360792438970) (.w4 388371058803020682 218923839873029634 218500953107012106 239048647667553858)) (.seq (.w4 222485591795369242 244252318437673261 82970807557888178 245662670015889410) (.w4 196405227524130074 218500953031512874 222477654823212610 272398282994291897))) (.seq (.seq (.w4 83388918309781514 218924033343957706 226805757670398478 72872952980379094) (.w4 109150334166701241 450576409839086514 198230975157973030 196687565815093502)) (.seq (.w4 72881641682442306 155870202392420401 83389515314172274 226952435334322982) (.w4 393622377600586538 304486082480116817 83388918313713674 176004605503548106)))) (.seq (.seq (.seq (.w4 234686442863793666 218500953111074282 195250617108600386 385140147783274046) (.w4 198371712643050906 222446748287437038 218783733719829790 226946362049370190)) (.seq (.w4 45950934032913878 197396621946721806 379223156159617674 375980202294842678) (.w4 402911051898623554 156292809898927137 18371570263200814 171076693106955030))) (.seq (.seq (.w4 216672658508814998 218500953099802642 200492026167361722 225114923656745878) (.w4 183035870625702907 142229373212234518 14290342153629946 171781578542876174)) (.seq (.w4 327853363043172486 174031372973704886 385411568218998250 395133686388951386) (.seq (.w4 239471998498450114 239049493955549490 218500953099671042 463428171904652866) (.w4 311250844779615313 69455353038975858 385132794954317958 327854904981526018)))))) (.seq (.seq (.seq (.seq (.w4 174031372973704886 83391757322227482 218500953099677830 354281130891518) (.w4 200487233342736158 485199786290780686 362476340092766135 69460013195661806)) (.seq (.w4 310265798347789206 437062815001940818 432138858267480246 234686443012828126) (.w4 225115636527340182 196687561500990090 485199794883598402 131100760837883831))) (.seq (.seq (.w4 183034650905873986 17944590515110502 179792332673848086 69457573419093286) (.w4 195286603191619354 172474554358235818 218923788325689358 6550961328429358)) (.seq (.w4 4720824390975490 176420272294139370 225114923640366182 360082749159355870) (.seq (.w4 84237346136982670 183034650970894846 175997531510346638 26393525385888266) (.w4 6275941529232398 118715702998537206 216671412945489182 196687565813520402))))) (.seq (.seq (.seq (.w4 67765927430395970 176420560184475650 485199361067263078 253116383571118755) (.w4 450301368827577894 176146201776034670 175994344621544970 430024209868456686)) (.seq (.w4 218783050837333506 27098634628307466 200492026167363462 176421736839184518) (.w4 172621399430079590 119426136608847326 106611978290406806 450573639585172910))) (.seq (.seq (.w4 237783247428202858 157142323491354078 402582130372711946 340097511844950898) (.w4 375282472088702406 183038623408924678 171914039726511150 179797839058898890)) (.seq (.w4 172615334801507130 234545645238031874 14291523187972402 176420560184475650) (.seq (.w4 4717628794807398 310261623720056298 402547325319189330 356845487514780158) (.w4 83955222836355534 402619363385620202 0 0))))))))
def a7 : List (Nat × Nat) := [(3448,4868332962467376138346403847733320),(3226,40047537128005254792954421250110267434),(820,15865285375365760761991),(2226,8742317771674531374789489704648783),(1255,101329508763143710316813375429193483920674718617294583435670290635812438884369),(61,68793066151936156234602296899652935697),(1738,129966536213590544997523591),(1745,34896217565102742509813123116985451004151137288197),(2012,184307760212423514308539066483859880041099421251527811571856433166),(2862,285869723094424177249020515379595474037906821666299921),(177,4543754985570779198456383626649643),(2416,2698708711204495399267611857497613908768251958),(680,4543754985570779198456383626649642),(2860,15185661858903548541581400311816553595116145647308670335749812304558039045)]
noncomputable def s8 := ReplayFast.carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s7,ReplayFast.get4 s7 0) p7).1 a7 = true := by
  simp only [s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : ReplayFast.Good4 f s7) : ReplayFast.Good4 f s8 := ReplayFast.splice4 h ok7

def p8 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 432138858267487409 425525283085954014 437062814998269502 188943443435133182) (.w4 197391489480207042 226946508044442250 485198609489401302 132648641387736243)) (.seq (.w4 110280108169175666 174028774362784458 234686443012822266 239470886120658410) (.w4 200487220282071346 116609574715897310 310124523969385262 281095567267795794))) (.seq (.seq (.w4 433405241369267254 87472311354461302 271558470900847698 4716086707032854) (.w4 216953454958679350 375980202302058682 393994965926744322 92116837320037806)) (.seq (.w4 437062814954883858 97895209065066830 64105936699329822 150529633870490314) (.w4 395133686388951386 385135754314193554 313357784035301454 239470860339452210)))) (.seq (.seq (.seq (.w4 174029165214898826 196687510237415762 485198540753147970 87475305000771383) (.w4 320533707971176510 271562379190014782 16264717040025842 216812700206563462)) (.seq (.w4 14298249142016022 60451993606356994 118154505397666134 226948762950116454) (.w4 200487220282071342 198236047573456362 225114923572992610 323037258648064846))) (.seq (.seq (.w4 281132670067085610 84235980580525578 144199109605392642 134196182296887314) (.w4 171780109756862834 83951868221534202 402591643793557826 437072294309079754)) (.seq (.w4 237642509953084098 226948762936219726 200487220282071342 225116907849324010) (.seq (.w4 485198257260664322 325742163369438387 112242925341840226 304488225499843766) (.w4 198372013428642898 69039277926849350 194012690115004094 131663955645633966)))))) (.seq (.seq (.seq (.seq (.w4 216812712927628946 82965185330747414 84235551101616130 157136659292041578) (.w4 79875450696042818 175018841474269194 198241038266347558 218783720834144778)) (.seq (.w4 218500953031512982 174031909587719746 485197797713058046 336582995733947287) (.w4 113369813045681226 83953320280131906 239471762286645426 385833514396091502))) (.seq (.seq (.w4 402584956700922734 234545074009085398 200487228911457770 191058010404627558) (.w4 142220717836711390 60735723360824506 450573613884053006 226946662556569934)) (.seq (.w4 385833514396092638 198234123608986478 196685328137132554 327851584935499842) (.w4 173886933066257234 402589367406364594 290039586250626538 114496004949483381)))) (.seq (.seq (.seq (.w4 320538479666335386 445084877615083558 198235678358180746 225114923656745230) (.w4 188946196501435862 17958951853995486 45256394922071122 195281041237934778)) (.seq (.w4 113375520875414410 83953320280131906 239471762286645426 385833518691189554) (.w4 196686011237077870 218783583395977282 327851584913086018 4720472063152978))) (.seq (.seq (.w4 197396613350229938 198482820517010058 294358509854105838 186693211326977550) (.w4 347556460938726934 183029651468395874 216953454898651598 375980202302046394)) (.seq (.w4 83390292703252018 55380212479635974 218783583374355158 191053256012270878) (.seq (.w4 128287518700672490 327855755438265594 445084877615076178 402584956700924210) (.w4 218500953073064190 383976346292786754 8379943072763374 216675969759780722))))))) (.seq (.seq (.seq (.seq (.seq (.w4 375980202294843410 226952782885490470 171771794607636970 320534940761656606) (.w4 366415817164000830 186688950684293122 4723998182284954 385833518691189554)) (.seq (.w4 196686011237077870 234545074015246402 402581700898527306 485198321745729002) (.w4 135885874139670703 186699460410802698 136454287282871962 28787742417946970))) (.seq (.seq (.w4 175018841474400270 218500953052360742 200487228907263490 225114923656744222) (.w4 191053255718151062 128289515821673650 304535547504565322 173462723582170473)) (.seq (.w4 375288446451133090 217094196522583322 136456468965688270 385833522986288042) (.w4 239048647881593710 327857030928996426 445084877615076178 198235622552574258)))) (.seq (.seq (.seq (.w4 485198609489401302 349808291185863111 128293703514526710 191051284388322378) (.w4 226952950388431150 175018841474269194 198241038266347558 218783720834144778)) (.seq (.w4 218500953031512982 174031909587719746 254855214115133694 154887668337939357) (.w4 362615625728856978 172755728893021394 176418047576972362 197391249049986150))) (.seq (.seq (.w4 188945389066721942 136448119642468390 402584956711536986 200487220282071346) (.w4 320579621210756610 154887668289442717 375980202294842878 237638768974306090)) (.seq (.w4 313363083970550378 218500953099671858 239049932042212930 8695812162918654) (.seq (.w4 245099582433081001 8660739522770214 15132838716314614 310259824216183598) (.w4 136449751935296110 84233940231981918 433696153364011814 237641015456502666)))))) (.seq (.seq (.seq (.seq (.w4 72170496268902 226805388411218366 197390445802755542 198235622371302038) (.w4 403401113278026578 308710788286714646 12601303140476926 55383609724707010)) (.seq (.w4 150389781055867218 445089361570498906 237920244051816486 218783029382027874) (.w4 226805388411214346 197390445802755542 198235622371302038 310119086792708906))) (.seq (.seq (.w4 485197802121007918 102401132555315199 239330969162942810 485199416950987362) (.w4 168257077300081959 365709483969819934 176007324209842514 171911024782161190)) (.seq (.w4 186694323783402998 117449005407343606 132087405229314866 239330148698497650) (.w4 217094192387004418 239048647881726030 6550961328429358 225115731155419138)))) (.seq (.seq (.seq (.w4 163716915681760082 173746015137239118 335589733126575626 388365230129087598) (.w4 172479854493237258 60448707759112534 115058203285725526 394006360496346542)) (.seq (.w4 242847254440120562 237922095298978718 234545705369541218 226805388411214350) (.w4 197390445802755542 402585635124484758 132092138057306926 320861096187466578))) (.seq (.seq (.w4 78890859318675757 391322439714679582 132228829757642254 82970055939788446) (.w4 176426727757512706 385133447734436966 226946508078389326 385833514396092638)) (.seq (.w4 196690430758425454 234545074015246402 200487228911457770 125473016822609374) (.seq (.w4 173745675694313238 30329725725512890 290562455408679462 176278431052797454) (.w4 115486175339421890 77302070 0 0))))))))
def a8 : List (Nat × Nat) := [(2107,691493817120522009268257423190403821862984),(2860,67707225465317669164613676),(3401,2698708710540185669707462811031408756038287439),(938,67707225465317669164613662),(2279,581899525689594068864602996808),(589,10495393371248983423787517456806526895363681667959093405007387276211619819527940002409317488393554150303236846998512359014408)]
noncomputable def s9 := ReplayFast.carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s8,ReplayFast.get4 s8 0) p8).1 a8 = true := by
  simp only [s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : ReplayFast.Good4 f s8) : ReplayFast.Good4 f s9 := ReplayFast.splice4 h ok8

def p9 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 111675212103747893 136450022297896490 84235976120675030 231173077815726958) (.w4 117595962302738794 217094192387003182 234686919599396938 375980202313973946)) (.seq (.w4 196687561527730890 239470860314941506 402584853402425994 225114923474429030) (.w4 24983825957631454 52964767196319402 186695071249924890 171914460828729806))) (.seq (.seq (.w4 142217893038076750 179800819525817854 44685997558671554 237499753611602458) (.w4 6557687282473570 375980202339533458 385140422821217086 196687565834360322)) (.seq (.w4 83952645917579330 53269665685649130 633595782692874 218917895787579174) (.w4 239048647881725506 41882142782109150 87195151900710918 171489038909289714)))) (.seq (.seq (.seq (.w4 367259722219857062 237640834731945562 216953454919490150 200492026167361942) (.w4 172626815404677374 179768166244622958 330105025684120930 197391583986911918)) (.seq (.w4 6550909807434378 225115731155419138 144715095600996974 148562285721490074) (.w4 181773175802762102 171911428596510782 367263759823869450 53278603357000786))) (.seq (.seq (.w4 148973618669092874 64108737090752534 385421670059411794 385141475272242922) (.w4 237642552864473770 218783046563469926 197391489494751310 196687565822565002)) (.seq (.w4 195274156351100994 375980202313987810 402585579276932674 102247556351112670) (.seq (.w4 198242288016101514 218500953099671806 28184455242782274 179795248786903886) (.w4 237641298964711854 310117991362927206 83671553192953778 218500953099803430)))))) (.seq (.seq (.seq (.seq (.w4 55520954215377886 183030875443112662 172629624155210918 494346387317135386) (.w4 225121086629544706 191063426379219774 218783720834144778 179758584172582466)) (.seq (.w4 53279273477940578 395134081470106398 197390377168602738 196687565813127818) (.w4 494346387121313858 41874988693132810 27097234746442486 217094445938442242))) (.seq (.seq (.w4 191052031834789906 53319130989270478 224133128562745405 218783093599438770) (.w4 172629624483939854 239048647667548930 6556579145394714 225115731155419138)) (.seq (.w4 385139340707010787 494623528629901538 239470886058787646 239048647881726030) (.w4 27098634628307250 200492026167363462 191063426379225342 29907576803407326)))) (.seq (.seq (.seq (.w4 53305687371089830 87331951699112781 271556580990556387 490129579794177754) (.w4 64387420623667542 216255174977849014 23158478910855246 29908818703614086)) (.seq (.w4 379222649402889726 188951552122224826 225115662494545642 218500953111074282) (.w4 191058388420990530 401362939691996622 376830683287990593 234685089951724542))) (.seq (.seq (.w4 445084877615073246 283662367107127602 224266551374184582 55520954215368170) (.w4 176005464293059286 224130495576087050 70568813335542 438904952274627006)) (.seq (.w4 218500953098098178 191058388420990530 239048648038094286 443654706417314958) (.seq (.w4 376830683287982138 164735392854520830 64253589483489626 29906860421092782) (.w4 28782442222650614 175018841474400270 218783583375274022 379222649402889726))))))) (.seq (.seq (.seq (.seq (.seq (.w4 188951552122224826 225115662494545642 237641367472379350 402585579245214302) (.w4 485204738426869226 482523708235618535 16264596780682162 171917686275908318)) (.seq (.w4 8945487473616506 211984569401702 55242193631641610 83671673136809510) (.w4 175014529353984726 401318319305732458 87334451444384594 4726278690903030))) (.seq (.seq (.w4 216250403131429650 226946357739722758 198235420468392122 70568682788330) (.w4 196406034986772926 494627668996336818 171925867248596446 179801562637345174)) (.seq (.w4 174592054867470778 438896461169629790 14290904732997078 225121086629545614) (.w4 494627669193332174 191063164267866650 12597699572859698 234550799048572938)))) (.seq (.seq (.seq (.w4 200487228911457770 81137568750876126 244397857816652574 414828980695008478) (.w4 480412662816637310 216813357379949650 14292017129920534 379226626684026882)) (.seq (.w4 83671553192953778 431865041350368038 198234754776504978 55520954215373054) (.w4 55380212479623526 492384394879904470 218500781464688078 197391485168064586))) (.seq (.seq (.w4 179768922158865034 322370528034357410 492384394699680646 70568662079502) (.w4 191063426379229630 379226626794525946 395134081470106398 218783729458687986)) (.seq (.w4 226946495158753582 198234870732887510 302354336828037374 195278850818247094) (.seq (.w4 336725910760391210 198094854762987646 84232265194747562 69314907794112526) (.w4 431865007138614238 216672615598201438 226805620251367442 218500953297197362)))))) (.seq (.seq (.seq (.seq (.w4 6551588394309122 225115731155419138 188945908910069198 485204064183203562) (.w4 94930341575830495 94967042025392774 94930431720760841 195274603001615142)) (.seq (.w4 330105364631980470 171911437048293110 4443507034620466 237783238849795062) (.w4 234545701072738318 72084589713714 191063426379229630 153205944125039214))) (.seq (.seq (.w4 436218390386119930 443536756595036298 352717956389166 433265729117423390) (.w4 239330148777661294 218924471227061718 239048647881725506 10063028286109150)) (.seq (.w4 100982885599384326 445236305529474370 20340370349298446 237923971831108654) (.w4 20618357926205454 402585579417436162 97896235479927354 432138862562708914)))) (.seq (.seq (.seq (.w4 310122307781993638 226811998152231770 9086959294421246 176003991016243218) (.w4 196687943753084954 234686442877163586 197391485168064514 144376285801683594)) (.seq (.w4 173746487690727549 470141416423501922 216813404563119982 49751138276677654) (.w4 83391972280041474 330105012446244974 237783281799598218 443536756595040878))) (.seq (.seq (.w4 218500953099670382 485199361089803842 40463164158554431 99718057750500714) (.w4 43846649368742210 443539780210857390 218783583439884294 171067123876824638)) (.seq (.w4 117873344213358086 72531324378662 174591694224697790 237649738441890126) (.seq (.w4 197391197627292254 198241974547978890 218500953111468690 379232257211962946) (.w4 402585579435266926 311922995682546998 144365883582518022 0))))))))
def a9 : List (Nat × Nat) := [(2860,8265042171059285786696),(2966,1297380808355672257946110369797),(1927,8113478886481838547797352725086238),(3514,67707225379749276244574253),(378,747768376170842903174374047775),(1592,120901474215439486573199496),(2694,67707225379749276244574239),(2807,554657590310906070996760461360),(674,6021506132165178662384759263886035149558317080),(3373,554657590310946624834286190640),(69,693273020766069837900669943816),(1025,14246043680274942422469647409614194318666209076978730179559607563681136648)]
noncomputable def s10 := ReplayFast.carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s9,ReplayFast.get4 s9 0) p9).1 a9 = true := by
  simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : ReplayFast.Good4 f s9) : ReplayFast.Good4 f s10 := ReplayFast.splice4 h ok9

def p10 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 307728572273856517 117873344030520486 237785218861437794 218783046542235650) (.w4 70863041247910410 402585579417436162 64387420258380314 175020288990587594)) (.seq (.w4 218924471246466014 198090117405940238 494627669260572898 196687509961388218) (.w4 237501763838613570 485199786290779446 110282534710708135 358253236055252698))) (.seq (.seq (.w4 173741715755304094 183034650820027042 68896247296625530 633596165163442) (.w4 83398723724052262 175020289232933770 239472140213103582 216953454898649090)) (.seq (.w4 197391489494751310 218500953099672202 71075279601850 196406034986772926) (.w4 494627668996336818 379267153998455406 29772024162358261 494627669171569490)))) (.seq (.seq (.seq (.w4 438897109709559094 198234870732887510 196406460185647358 351471788983528626) (.w4 181768386861270034 103375746259031470 31886505517059770 225121086629545330)) (.seq (.w4 494627175272093134 197397790153446142 239048742355932630 31927032546268674) (.w4 433684256304605909 398500631540989958 60740078251477186 132367673166599694))) (.seq (.seq (.w4 218923839873029634 239048647881726474 494628021209208278 366939671318434638) (.w4 31878894571566502 485338474924934022 87334451670750718 196694034053405278)) (.seq (.w4 225115662272501826 402585579289908714 485197767633090282 176001530192364423) (.seq (.w4 198237512317736298 172901272253831474 153615915754006170 174584985330456062) (.w4 70568662081538 179792337004603838 87469704276804486 239048648113198162)))))) (.seq (.seq (.seq (.seq (.w4 218500953263379918 304743047314216514 109713163714498858 183031773270054318) (.w4 313359270097008038 198236060446562610 153620245367821102 218500952917612030)) (.seq (.w4 6550909874148194 6410425870516226 402585579096839158 200487164486948330) (.w4 132371073866905054 150944755260759595 476046649453779550 388365109928331458))) (.seq (.seq (.w4 385835155258279462 304913109391323678 411732893444026886 375284804315710690) (.w4 288306073022441662 234545705369534586 226805388411214350 198236060438828502)) (.seq (.w4 347697241809818414 70568661948434 197391197405260222 31320136331500170) (.w4 31741790473753786 288350736542668238 313355542004445801 218500953099671858)))) (.seq (.seq (.seq (.w4 239049932042212930 402585579251898622 336857580761888490 355668463662298) (.w4 385835155124856214 385133477753849770 239471706640691718 234545142728955978)) (.seq (.w4 450621060452784654 450574425630510277 287045959642581966 133073254692099466) (.w4 454094812734099154 198093712402752110 179802752119800690 237642509891208070))) (.seq (.seq (.w4 218923839865296910 34269778349070858 226948763067809794 200487220282071342) (.w4 225116907849324010 172767552893031938 271800244426979050 153198341849024950)) (.seq (.w4 450576315290288690 31882528257025378 216671412944964558 6550961328429074) (.seq (.w4 171775410999333674 234543098305653534 218783720834144782 195282024858458190) (.w4 71415029370554 196405283390433726 166715929861139634 130255344059353738))))))) (.seq (.seq (.seq (.seq (.seq (.w4 183034650883197366 336719687210828338 237783290389403138 234545701072738318) (.w4 196687561538999786 72084589713474 196406034986772926 445976723155266738)) (.seq (.w4 186701741038443377 81140468514620298 445932218883315198 132651042309346666) (.w4 438901331441288142 239048647872812546 237641367472379350 494625976786295390))) (.seq (.seq (.w4 116756553865434574 287039994168677366 71414692255150 196406034986772926) (.w4 355270215119219890 116755209610007318 429475192653943890 216672658508813826)) (.seq (.w4 6550961328429078 200492026167361830 494634188761667838 485301608422245254) (.w4 133078747119465066 454095624562880898 60706651991518386 133214078079797506)))) (.seq (.seq (.seq (.w4 116747233760975074 31749912516702126 196694034053405278 239048647847778370) (.w4 200492026167361722 402593443335313662 60694011893987050 133214095257569538)) (.seq (.w4 60778505634919018 117729569873933133 429496564643705679 483228125658425769) (.w4 171924944721618618 172896943305725438 196694034053405278 454089942302267458))) (.seq (.seq (.w4 188953184377190122 6556579145384838 197391197568696322 348867856347241098) (.w4 77036927921701 196406034986772926 494634189001659214 309984963208615162)) (.seq (.w4 171921685115348667 100135464028545830 194011088099803574 198523462681438914) (.seq (.w4 198102482799363774 348823450574861134 237503971665056758 216953450624916066) (.w4 438896783289423950 197390377083278806 27092282194598538 225115731155419138)))))) (.seq (.seq (.seq (.seq (.w4 188955173154526670 233670061643989894 271559029109098754 237642497289433934) (.w4 198235420468392122 71865762911722 196406034986772926 195278507130164474)) (.seq (.w4 348821938850172602 485207586142499434 179793075842888947 216672658508821746) (.w4 375980202294843410 402585579276932674 94906806123566330 350942265320343874))) (.seq (.seq (.w4 30611007549281326 218783682218498654 226805757670398474 56225453582652886) (.w4 192881696482067586 34273626603069406 194013497848168450 494635760861646534)) (.seq (.w4 171923127962900034 81147953746130162 20350669601838590 476894225817474038) (.seq (.w4 438897109709558542 197390377083278806 71865559489162 196406034986772926) (.w4 171771073228772174 133495570174907822 494634189001664186 249462894754379230))))) (.seq (.seq (.seq (.w4 172899597293786622 225121086629545330 133495570175301002 476894565286220790) (.w4 348821913077220482 402585579527942762 239048647692719354 283105399141930562)) (.seq (.w4 249470660844926274 476894565286220790 348821913077220482 494635760566342906) (.w4 70805058295246 375987357922825686 239048742336272450 454139497634928894))) (.seq (.seq (.w4 197399087420223569 58908103071050686 13310694471963506 14285681904258974) (.w4 375982757794351442 226812320381218806 216811686578690354 59089367840659478)) (.seq (.w4 434396920158693905 485196719711523630 97053528917838635 172760513352382134) (.seq (.w4 361210779548227590 183035153269073947 198655760576321543 142228527302904130) (.w4 198092694389982326 405400393714302994 405441152662438578 0))))))))
def a10 : List (Nat × Nat) := [(3514,8265042160613925322824),(1930,129966425515111704230731911),(487,1049848417838428382808761229352),(3283,990424876772889287804176154760),(3051,82209870612117146860396549),(3226,1008916276754251848),(419,167635427502247639509377870783337166697339351155867653),(714,2698686929644093179177199051100788056206172170),(2566,304927398693940990484027314599696024313861),(1537,754963671836732260845029618612107124581701716696712535750034099380229),(2880,2019403418414186386961479550148085749887376344277960423171149323302118559497613564082933480005637)]
noncomputable def s11 := ReplayFast.carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s10,ReplayFast.get4 s10 0) p10).1 a10 = true := by
  simp only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : ReplayFast.Good4 f s10) : ReplayFast.Good4 f s11 := ReplayFast.splice4 h ok10

def p11 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 234551490863901953 86485877592888810 198235429079025294 183034371545830166) (.w4 463810779560130014 294894377651864806 302248374271285722 439034668972978646)) (.seq (.w4 150663881910326798 310118592647729802 4576530398251354 84374690512048890) (.w4 463097442399881550 200632446230397254 454095555858608270 174310305174065966))) (.seq (.seq (.w4 335425967259325254 148411901692811722 424408656195948242 226946121473660418) (.w4 310093528593011014 147998515281202898 485197239352234862 309989086528311407)) (.seq (.w4 198239414698446538 349421207024374574 110833325577804201 349389505846251418) (.w4 447480966782193506 238908812302554638 447524835629271514 81135164230019417)))) (.seq (.seq (.seq (.w4 348119557077932122 350374054084549846 150099093356613534 171071728007581874) (.w4 141373515200271194 259772242952522138 310128273443195257 435512159876363874)) (.seq (.w4 231166695583453506 226804512109042902 88742277285484850 86488394283290546) (.w4 259781026215432034 432279591531383517 434397822101827578 170646844017286358))) (.seq (.seq (.w4 173606613386204674 485198514879273602 372323587522993367 424408656195946830) (.w4 197397983508770806 454095556020351118 485198076921321774 110694778695232859)) (.seq (.w4 435234730883485530 172761316812862898 483694370216286510 155447526182953661) (.seq (.w4 138559431330434034 88739301153114522 172760578106136066 171779653774185902) (.w4 175010036868918470 47186476815684442 83395038580543162 186692618496979038)))))) (.seq (.seq (.seq (.seq (.w4 417780172661265918 218788058567869202 110555419742902466 170646843970366834) (.w4 171071728245872130 234544983781741402 485207250943941138 173749399589795251)) (.seq (.w4 14284866061413978 375991961909266206 83811736369436750 183034474885623798) (.w4 44553660016473566 192886648787239946 267198297274652170 188949048393279966))) (.seq (.seq (.w4 113648062397748050 244960653069325194 172757824687377630 84374703537199410) (.w4 293980235777512962 375277661864793273 41881950853989722 409346141332767594)) (.seq (.w4 110695405610406738 197391493789850046 154606176200364822 448324502718191118) (.seq (.w4 357126962517843334 259874927070878362 155453014921783522 150666407134438522) (.w4 244959648022464866 115900021229424314 137576167017744722 454102689658374474))))) (.seq (.seq (.seq (.w4 186661210797576978 48214042327064366 30752419341215310 265928696271541498) (.w4 103374161416098862 198095177050690326 239614033048050906 155315056326022634)) (.seq (.w4 175995607486107970 88457559666137514 226944510884647698 102249322356609882) (.w4 84517459597920594 83530252825069918 485198450795032566 177408600187113791))) (.seq (.seq (.w4 83393007259291946 83954715866499390 228353539358132558 179807115947841867) (.w4 367119504449800630 394993292548708682 137576205779011538 454102689658374474)) (.seq (.w4 485205442762711658 87330959692966875 83952645658579758 87377603198650702) (.seq (.w4 455223319666432817 83952645658579758 89629403012335950 132363678825784253) (.w4 483223444370306058 89582072240872818 198090680063296362 433689625199448942))))))) (.seq (.seq (.seq (.seq (.seq (.w4 198235716850625498 83953448871860530 84374703537195342 197393787506733046) (.w4 2293950000869150 183037197510980618 16959358259536490 145312953686228994)) (.seq (.w4 227648301471432942 119420751921616266 477032893323480410 228208571409697534) (.w4 226807922312163946 196685104754922350 96762428644472090 388056646497014246))) (.seq (.seq (.w4 8382614373210254 335735199249270130 120261332814598706 477032893068161394) (.w4 117173620676957370 226805620209682862 478302356528632590 129413040517878698)) (.seq (.w4 179792208382569435 129411997001133018 173603095737995750 164736638456373442) (.w4 92537954581942318 4576526103021906 16832301505393002 309988622678042774)))) (.seq (.seq (.seq (.w4 228776907118025234 196687565953249898 175014035538916634 485198514825270054) (.w4 68339799849481227 389083190098862730 775677595551870 354588301633978370)) (.seq (.w4 4581130447947254 221168965494679391 48352061229303154 163895752464601122) (.w4 120261332711182890 186702836191924994 87190449891248894 119421679812154358))) (.seq (.seq (.w4 300548310262685146 127864455762873446 84233948814838558 432007303345015118) (.w4 174028027167703518 266069489731838570 226950403818068326 196685104754923010)) (.seq (.w4 41453076735145242 172479132983954110 195278185161884522 468727487200035970) (.seq (.w4 71425114369275358 386265811458393642 71466621788821578 87190282387529921) (.w4 84236873679571742 445087553243777358 16832301539602422 228351039541548614)))))) (.seq (.seq (.seq (.seq (.w4 309988175999210350 478302356603738642 367119006312895978 63796236707103594) (.w4 245810511055227094 200622228138699158 389914836408703506 374578784627791158)) (.seq (.w4 228359809985087470 234689221682604226 197398924047882770 228396566289126182) (.w4 69326319372545217 399342840155286506 28640085323350026 478303516060091190))) (.seq (.seq (.w4 29209709859117074 67775950831190150 69325468704244482 4716069538963518) (.w4 217094192345986330 355538963674372174 64105936708765582 216811369034231150)) (.seq (.w4 4441113285335066 332073129746305814 478302356562841678 177400972092417915) (.seq (.w4 480134516611421046 164878406862713730 100278503516211522 198228960728786810) (.w4 198514709188121482 485207087734527058 198651100468524367 139555378231448418))))) (.seq (.seq (.seq (.w4 99716773407696094 473938833234135362 146874221380044326 223989770950743122) (.w4 354884293755212686 198241502312473614 216670631545869782 218923839865559058)) (.seq (.w4 197386442853647166 41880253396006366 246199704887432010 198099983051852066) (.w4 277891868275576778 181769666809894282 171911428315358374 417934619980272630))) (.seq (.seq (.w4 29208301109975566 83953032236435378 478302356556296206 485197733297198570) (.w4 183033053159667019 216812124950181194 228347456845611838 172760530622423658)) (.seq (.w4 27106683398301563 175007068983864370 196686689843751278 485197759066223898) (.seq (.w4 324751756552611463 216811368807344810 111678591465789466 99725720118692178) (.w4 83392302806272534 409201130288650522 71707745351054494 218317127882))))))))
def a11 : List (Nat × Nat) := [(3295,1272640746695022017683793461274),(3107,167635427502249003794768060371608837644560186002874372),(2902,167635427502249003796086607660676286130825139302391853),(335,329432215277029135643371020828688702857226),(3436,1373269422098423839096710499337533642923355435033898098720),(1103,2497962527010574993432253831694610391963803706),(1618,289610984386429543802011140318863073264059725755711560),(620,38385637062279737957319797619689603206),(636,4685746706263497553719739039170694),(1621,2497962527010798102418610261547372684910329921),(1910,517466077046188059769629390937864437398065071704338800593533232899663968459940813853803413518),(2806,517458368414327142066102890477394472618332954847412649639601679109222056752638577395179446286),(507,304926234949909741454512492804751004876805),(2661,344181486433403071219930341418),(1622,37222562553583699808034653009984626733),(205,2297213610587170404675811541955121791604350981),(483,344181184755350480427134828549),(3426,1011097152917556832275274206766327339260558362065390056696539636908037),(3411,1388549160374382969538326253496295988466384428534028940206713931669516),(2526,304927232438957668826792580069047381893125),(2465,221332115067421027106450700001109848197980035023624230677229420549),(2730,37781846664719431476002821),(50,300162026131202211828198094827617848353280205114190432559293464626427641293196174020970306897166245117957)]
noncomputable def s12 := ReplayFast.carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s11,ReplayFast.get4 s11 0) p11).1 a11 = true := by
  simp only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : ReplayFast.Good4 f s11) : ReplayFast.Good4 f s12 := ReplayFast.splice4 h ok11

def p12 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 55100674465409469 633342320116518 27655764743225346 478302356576994050) (.w4 198521078720959274 197389590927977130 482243047968191966 409206116745287970)) (.seq (.w4 197391489335765438 245799301335812782 27806483892081446 99689196674679614) (.w4 110986162172269186 198516843932358946 183032039400090282 195278528804357286))) (.seq (.seq (.w4 355574155561346918 480172995038478522 181762601520799521 100004119728296950) (.w4 480139125004372306 146871438240972986 195278850877622958 354874879064081562)) (.seq (.w4 384289770031487818 196694497715758970 485197754771256602 47922542935058299) (.w4 30624755674323786 290271080637728990 198090121750185510 175009246825491158)))) (.seq (.seq (.seq (.w4 234545074209495466 478302356603738638 6550969937106958 150662039015592314) (.w4 454102689659160930 71195878953870 485198553612102078 195274504518928367)) (.seq (.w4 71429646300022658 196686689602974166 218923788325696794 83811736419108742) (.w4 144188131731640506 454102689658898778 71195878953870 485197754748185022))) (.seq (.seq (.w4 454946397514543575 454971815027611138 438058731953396729 358682676932326018) (.w4 175011806348644298 198100038788519098 66644477132079962 198511509675390114)) (.seq (.w4 196687561500996054 217094192387011866 83811736358816478 144188097370851698) (.seq (.w4 454102689658898778 375980202313984550 216715354755502890 75787148253922389) (.w4 195275221489746262 70451137041729410 290278124380556362 228359681133712374)))))) (.seq (.seq (.seq (.seq (.w4 291824557458137706 157419478616058406 83668636568455046 83527701564557666) (.w4 438901331519277406 234693619729117174 197398924047882546 191057821424751398)) (.seq (.w4 248450246700377978 175007563099216438 84807905829422774 154602735947558710) (.w4 449177448807865186 116183613584255378 83952525421776890 91130077146843458))) (.seq (.seq (.w4 181765242992396822 236092383035853322 170650254256308954 172760586484521262) (.w4 142218824805321114 200635650044138486 172483251807918610 165301360901600734)) (.seq (.w4 328414436059190194 435657553239940322 151929664333877638 226238065967958338) (.seq (.w4 452684908076403222 86488458825632266 485196831279090122 489978706384826947) (.w4 452687378041743218 25693011936351418 172475748337386250 341087544415169902))))) (.seq (.seq (.seq (.w4 32863425495238230 498166824239598 200627910726202430 198234776258681362) (.w4 177124174546539346 175012553631535942 470600436364806250 470566416265326649)) (.seq (.w4 86488506095965038 485198536438910226 348125570252190783 485196083925685082) (.w4 234832441664251559 200598048727177742 283551746133667150 432983167284622273))) (.seq (.seq (.w4 157278938645989698 141804283243604646 198657010164771546 179797529486756114) (.w4 2895991646664154 351783602287614074 222999291242940518 41171120721040898)) (.seq (.w4 77618926045037314 197387048502631042 351823343602833938 97046592380412521) (.seq (.w4 454804422982701834 269027790131237670 226939726163684034 398229163857346570) (.w4 235247979747939182 485199657441761926 255373500804936319 155035106214351862))))))) (.seq (.seq (.seq (.seq (.seq (.w4 57779669064816126 67354641594656166 196685444100860982 446362200813668674) (.w4 89167934567428166 235248735699933830 177124178743466514 52425541199660178)) (.seq (.w4 169775332124985502 156580478535668658 117309895733088634 385132726515206482) (.w4 434390486348405162 198236043138506170 196687565795825742 249289448950274114))) (.seq (.seq (.w4 88890651378784578 171911445757760558 290276556934557614 83952559797635462) (.w4 435666104546298178 398087739154047442 226947371332082190 196685903623034366)) (.seq (.w4 245807925901209186 67775836117342286 14285561615418758 172619737300271290) (.w4 174023160790979498 434392280754271710 198240677706273646 69706292095026966)))) (.seq (.seq (.seq (.w4 66786748211082714 339147542064599978 488434781407355649 171920117103930802) (.w4 491952621762721342 221034885097661042 172621197591384942 196405167270463586)) (.seq (.w4 198630795025261654 291578240938352734 26109155615507537 27516547685361822) (.w4 492583357317730 172616271129806426 57246229828146090 191056446901789433))) (.seq (.seq (.w4 154746011941540466 248057376089511438 2900131580675674 172616090851416258) (.w4 196682403130967914 196399905920062278 309421355480097878 218078762060551630)) (.seq (.w4 339116784907302170 29205041091250358 40330904698552342 176002638082540658) (.seq (.w4 66785206049649946 12033796174582598 157142934364660475 198664586379989274) (.w4 218083555265549302 174311632517805338 339116784700601822 78468290359401654)))))) (.seq (.seq (.seq (.seq (.w4 365566504385185738 40321369871155222 341078645499823218 51172673667011466) (.w4 77899932043674290 26115142999409126 173600059256944286 218508434908321018)) (.seq (.w4 166989984309382366 238909173300136274 440303887701579242 175012386338714906) (.w4 57775043384772014 77899068920018398 422320129451831010 192884638475160933))) (.seq (.seq (.w4 186697102527373954 317442151989456998 154749104209076506 198651052887708342) (.w4 191051873127564006 312241131156349762 176420435445220970 218508434908324950)) (.seq (.w4 154041791765220310 434811032329720178 136877294378752642 478302378282912066) (.seq (.w4 354453130478683566 175012386338713826 317835447662221366 314622578820718334) (.w4 314668646798007814 487447321228024597 273106342472777730 218074119065901990))))) (.seq (.seq (.seq (.w4 2891786634867994 171632387717044602 226100021443627775 273527442804381962) (.w4 117590206749544210 200488152284727782 169244120614246466 197389049894213070)) (.seq (.w4 174313367719978842 249084977130313782 291543537573503621 163049966319501822) (.w4 279166112045928050 441851467373287858 105626528121690178 434811032377298142))) (.seq (.seq (.w4 238774362539625450 188940819143000146 169246431328536698 164185293409559638) (.w4 238915508049612594 354453358495208938 174311632517797942 191019180968842094)) (.seq (.w4 78819453764870 13593728271455074 235109114898743806 3035844110390734) (.seq (.w4 354452950038677102 174597414120822838 310270703293502230 200623057287455342) (.w4 8451592362050 0 0 0))))))))
def a12 : List (Nat × Nat) := [(2526,37222562553583697520453723241169920005),(507,23203947984742546920209923665434805987003209170949),(3118,37222562553583699070088315673327804421),(3216,12656120734581180087825537966687700897087341270708953425985552),(3343,11249823105830196556448442517062152838111346724433924305821712),(2473,4908939878890529407080941889921163),(2780,5128757851928001994797),(2014,742806037654462283894808240173),(3231,1839169769090697097328210690931755152188035887714198200327),(2499,47136037296036082205797747446581892698987483758637),(1408,10425737959922754120163343297413192),(2071,46588152611144097634049411604343528424586091233311),(406,472332696948418123518207467973965796032524),(1762,10060706584166152473625824888201280),(185,5111746641951409921268340996177936),(2238,309517351944673994379738062879),(3495,4746509736410884948602754827812895),(2235,691528876158037089932451642662823002644667),(703,124527476834462289141858444),(1769,830094954567077811178596834370447923934900159448966059482827110234505250636816401),(750,347127397385242091835689784306170721460241),(1967,4138735654161086920333639503076707189526927216149844449977293433101957388760758138166442866352145)]
noncomputable def s13 := ReplayFast.carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s12,ReplayFast.get4 s12 0) p12).1 a12 = true := by
  simp only [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : ReplayFast.Good4 f s12) : ReplayFast.Good4 f s13 := ReplayFast.splice4 h ok12

def p13 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 196404329862340285 485199146461636442 240460498057207487 156579198621650606) (.w4 301253870365775158 493420899803058 238206649748882986 66780030589015030)) (.seq (.w4 195278674748447626 129974994378233082 115902654024323786 162345496820650566) (.w4 158835524988637834 266077435280560570 200628469047040538 228641435285532662))) (.seq (.seq (.w4 227086601306577246 176425258699003342 485199146368050262 130820780724228515) (.w4 21467769272992434 29344562085856014 310256525664387818 129977030059038006)) (.seq (.w4 218359515496382550 183035097436460614 218083555266594658 130021061794792206) (.seq (.w4 40180967390380453 310256134842679806 485203308150592822 198651512879097183) (.w4 109853837021749866 115907593157939510 183030892642898570 309949406421657434))))) (.seq (.seq (.seq (.w4 198656211212773758 86345144486142274 200627944848951838 2754651651676226) (.w4 195282265485153270 162345995074473102 354453422644729294 173181470624946230)) (.seq (.w4 310257990250867418 75520675632580754 55523148989672150 58620615027261454) (.w4 158827841398835042 173751246432707670 115902654076098862 218086007586229898))) (.seq (.seq (.w4 235254465182899594 438614501042624070 218360881332820322 267581147728255286) (.w4 51160407285507914 55522680822770390 40758099528451186 21463306980984407)) (.seq (.w4 341082643874087523 40041510161024622 66780679126450190 3027099596036154) (.seq (.w4 57913831080764895 218223884919712822 200628464396207238 139273820726859842) (.w4 218358540472491058 238909173057527302 461308970580253214 371336273225778265)))))) (.seq (.seq (.seq (.seq (.w4 3027623389504990 388379936156619534 173606355731285222 218501073366620298) (.w4 36100241031529322 13482763701126038 70722742029726489 49329325059409714)) (.seq (.w4 379357910599272422 398932864060557078 40608033613355070 30756525150639686) (.w4 76352086046377846 72050285030102 220190503172244226 67203389948500026))) (.seq (.seq (.w4 395659533081973642 71014344334448742 172621189158471638 218501073366484098) (.w4 175994280063865750 337566731332453042 419186976493087246 49470419369657074)) (.seq (.w4 27234638932148818 3027065084248670 499309480575058 402438850099740690) (.seq (.w4 70863492264560618 174028568196356150 235103213556405062 67203089343518278) (.w4 179803490998856879 74802298603542030 55810125755647746 70270903908500534))))) (.seq (.seq (.seq (.w4 218074724695350334 182996065808226366 218086166866497602 83811736419111494) (.w4 144188131731640506 228778874130598234 263676376901032582 83672635361269314)) (.seq (.w4 83248769257769286 440065748777115142 187116141216732481 200487207398872066) (.w4 485197810673850434 199650783993435659 182999982839108934 218087309296603202))) (.seq (.seq (.w4 330524549133701702 137578941631764914 83391138784020810 218501069254887742) (.w4 478311135467871750 260440143968712158 18514425214997558 308857482884350522)) (.seq (.w4 442274830691270966 175009032129150994 230744483381848778 270433747719755830) (.seq (.w4 235249848092136282 136869765156768538 200493735641811266 386790868426627138) (.w4 218360872976591950 452545862992835899 228959516294976654 243981623897432869))))))) (.seq (.seq (.seq (.seq (.seq (.w4 144188114551245594 294749147669137754 435237956395405634 185145807583910250) (.w4 83811736405217862 431996261057498930 279687561024051850 485195435464929886)) (.seq (.w4 164882023235096431 100278503516211522 96480786060877582 399111139716962674) (.w4 42011036034474609 417362675228194270 149687846309401522 174598544801728842))) (.seq (.seq (.w4 229192763030831678 398230972255115630 184865732717523046 218360872689146498) (.w4 184438533835003462 177822750731471266 310293621174897042 26247745661764357)) (.seq (.w4 385133383209262254 386866978227953922 309979457175107077 184870831048955026) (.seq (.w4 486570268498662982 417336688425636142 309989168124594426 42015782148440638) (.w4 487739760142156646 457467208057947722 175303344426649758 183888378777506962))))) (.seq (.seq (.seq (.w4 75517759448490602 435936133434246574 218360872689020914 400333422834031130) (.w4 30616032475420230 238774362539626394 182093932681958534 288169467210437777)) (.seq (.w4 155024849612116834 171916453827128542 99718066316847858 446351497754644378) (.w4 171635008777826322 225396299766372994 233982738242672898 184720008773179934))) (.seq (.seq (.w4 184443146613238898 177822750731471266 485195134828480914 185287614757905011) (.w4 6968887686135978 20195844611711594 385844977715185190 175020770006215734)) (.seq (.w4 174453452137501830 235249886746712122 218501073520366722 485197917824685178) (.seq (.w4 184305785190659547 443125943145405718 5995282742711314 386969542205964850) (.w4 177405258621072082 141525071957138618 305899800912667242 233982738235726466)))))) (.seq (.seq (.seq (.seq (.w4 400333422834029482 42015769032201798 229057192393638758 443254495913226551) (.w4 150522916435202050 149681373708357822 227082538150726874 446354499937044802)) (.seq (.w4 238909173067362322 218501073366620222 485057180336329850 177412339893253598) (.w4 309988867443201170 185283371267174711 84235684163817570 174594314383069350))) (.seq (.seq (.w4 429185960852652606 154472697502053334 98732903836357514 30625206611020538) (.w4 238766386879595690 225679436882973430 184720008811583546 177824460260453490)) (.seq (.w4 184443146613229970 83954715024001442 231448213811564906 385139812915943854) (.seq (.w4 200628468891724854 383127415941961794 45396194951923198 485094112950031278) (.w4 197953296979800145 334718401462089158 83953448813535426 485199786509273422))))) (.seq (.seq (.seq (.w4 50044746565068075 41172525222274358 88315413551164859 376733879066243154) (.w4 131980606352723717 170644284098685761 111255588379793466 485197698832731238)) (.seq (.w4 172615781755292763 129551656294974607 287045224254378766 34559413800347798) (.w4 70383776760426 170645031437665030 273987515334074870 173184242053481405))) (.seq (.seq (.w4 191053655491516571 284501947432513178 93807345056816106 101693209992170094) (.w4 134055573828478622 432981436431929502 136877294378752642 88318085085727042)) (.seq (.w4 218501073527706578 226242867887020718 478302180710226210 226285503965371910) (.seq (.w4 377815618042671649 18097439631283518 172902908764423394 90567333446232010) (.w4 200485850248197062 234130433445532402 83673051908999706 210743314))))))))
def a13 : List (Nat × Nat) := [(1967,1671620783379027368938605001346195991703611224472382936713144423522321),(930,329432548151997451706038879806925593747520),(152,1302345566014968703491470868492),(2423,344176347982097821288282562589),(3277,22016522503182317837204598123878114765388972138542),(3454,25913837792957349269929763957772004380444945708087671379042320),(95,767577832880084221263329271815),(2899,23097932887187226670894412005321957421),(2623,2292184664363220421072431046156333),(2695,2819571881713852416016028080234541),(2859,502279871508182455777227566737975857750058),(2642,4794984203719833525884721459137203812654448656),(1795,20106865588719938851959797333461483528),(499,87399337168427251625091089780460355624),(3126,35352914542359331348603709168738270087182239244316),(1410,343039023687520535530712369762348935921680),(1411,675162423605192449453736710282487244849198),(3392,5172640917321295328638342229762076),(2110,2620593476431561854278716221862938331719008263),(3406,314469413816748064927224512519),(2249,7849918987420982996414842983915660),(1626,2442213386273427221716763188883458826240065566),(987,40213568965212326803047669407381815435),(2835,42041744249628288250944598437396717707),(1981,45197281305466458963470328123726372871),(3457,5172613684756604821615527718928523),(2844,34397831264091936500678736056848752670),(1114,12153946463524129220563025008612619269033793246992255571951675),(1313,7727865486382116831083360912809996),(3446,1272641050697621072440243740703),(2204,628946688602757657232939778120),(2378,5172593867438593962110463048294538),(2926,158978357447280656545964077),(2676,40213893468910100221594567107174080554),(937,9087153404812204732529678272897088),(83,1282529154698600032179889225739),(790,745937832307081126927870689776698876059690),(291,742798179710394739653016371241),(2323,1020120929720391769319793696908),(1946,27496373004099895091429595027274265178085578317860),(1574,11363577188362517651492),(1607,2873619865634172882111334536780929927500686551116865868890957040855668132710693215879237712579346170334344288109180917378926017568104452)]
noncomputable def s14 := ReplayFast.carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s13,ReplayFast.get4 s13 0) p13).1 a13 = true := by
  simp only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : ReplayFast.Good4 f s13) : ReplayFast.Good4 f s14 := ReplayFast.splice4 h ok13

def p14 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 174029195280718109 178528199108662166 218501073429671250 240314580935586062) (.w4 485207087729154750 481815021527144735 181059197841114202 14286351901197218)) (.seq (.w4 191051142590040998 337288921044681190 221034884970513634 40748813823842814) (.w4 408214533151458926 377850218326860194 377428100540215133 35397705630557869))) (.seq (.seq (.w4 174023388308242434 190348571880271711 191344132552337186 181061297817590798) (.w4 183876700465861942 225679466897811954 223145947358501570 305898138659264650)) (.seq (.w4 83673528729147902 40750793808228370 302949901403750730 175997570391676486) (.w4 174311632553186610 159359267633043522 246090435625032046 151086115809339726)))) (.seq (.seq (.seq (.w4 485196668268515766 190924999578003403 485200765771001894 292663626422979611) (.w4 392448309555965766 66222372220508294 392483420900234106 176416432437403773)) (.seq (.w4 382877610959079231 103374272999229427 31315042660586658 428066691276968754) (.w4 216535596653589982 428449031601986042 218226203973716370 485197729040112258))) (.seq (.seq (.w4 425837072097259411 241156785233268769 171632401695705702 102250228526945042) (.w4 96340151708617590 148130452204461579 165305913630233454 172905222669701650)) (.seq (.w4 3173759665378610 171071625097320006 190772296228999950 467154495188964570) (.seq (.w4 191614109901063570 325327793306144838 234827678536510154 90429112864544326) (.w4 66641247466229706 190634771633871054 173744383013620278 226811865010344702)))))) (.seq (.seq (.seq (.seq (.w4 171772791292237102 233559593648982894 379689366183018602 245798665513140981) (.w4 302100799248995490 102954710603862770 233559593737193874 191196218079346779)) (.seq (.w4 217095077276357426 190038296045230098 226376363839138342 190923659473917222) (.w4 187821679557417490 96058578021331138 173743115972577682 485199618855736622))) (.seq (.seq (.w4 64110154749771786 144193637879458506 302106206615704370 235248538131443770) (.w4 173747930721884690 439173963239201022 88039573398427950 187817109621248786)) (.seq (.w4 48738437849618926 134346476121822130 175440096248927054 330102886548188770) (.seq (.w4 94370157787026714 234686928071101022 433831298726302514 227370459964443402) (.w4 92115291155274050 83389579772629130 432138854027954514 172487564211986278))))) (.seq (.seq (.seq (.w4 171071624905563494 226811865010344718 171772791292237102 233559593648982894) (.w4 484919650332947934 175440096273306446 330102882146130746 365566367094347034)) (.seq (.w4 409197054241215650 90569850342683806 190913437752433938 138563000312209642) (.w4 148973442559710038 143765906380622214 450861175085535230 170649506928603674))) (.seq (.seq (.w4 439173963240116990 88039573398427950 187817109621248786 56648520554191342) (.w4 59462415611397910 485200572111716370 177401921633289883 175433829931225934)) (.seq (.w4 94374560015649614 99444274844076638 171634587793955134 102954714950742210) (.seq (.w4 83953032236438834 485200765523406862 191619220889055963 191334700689986874) (.w4 190634728730729378 128849016850158914 249319856101985858 282825299621655258))))))) (.seq (.seq (.seq (.seq (.seq (.w4 83952529681748618 92115729252167694 365568170934994362 234831887868046702) (.w4 171778378969985230 88036506823758666 226801093247961770 63826132666356954)) (.seq (.w4 373215441719985994 266780740600660613 390764381870436302 254951331173307554) (.w4 373170774390677898 50173969034839706 492587652023706 27233539367960594))) (.seq (.seq (.w4 264798411147510542 439173963239596534 271137898992441646 96056477731064262) (.w4 280570165860742622 131806492735113074 416239426307689774 41171515792102222)) (.seq (.w4 91693323444488438 463526595330250050 190493922369412402 245944024599960010) (.seq (.w4 102260017072907914 99996603389382558 144188118845688154 185849701105340406) (.w4 428910683620968974 138565276564790350 225114936458686522 226941830799758066))))) (.seq (.seq (.seq (.w4 233559683965071554 102954714821500442 191442398456253098 245801049255383118) (.w4 83674250090973974 64109042366873610 176005546115538790 86206949539912102)) (.seq (.w4 271136593355944130 96056477731064262 138561883627661462 453435810167462382) (.w4 227927126289888197 251578093855122598 83390013563538266 171079626673555794))) (.seq (.seq (.w4 171777026286490382 187786672617753454 451288631463850582 251575311030361958) (.w4 170651074591006234 86204853475674566 138563184961722670 93392562107037150)) (.seq (.w4 90715385303075594 112100822085208586 88036519658985762 86204853475676942) (.seq (.w4 175433828889893166 289715578297586398 90567449325144670 227509088538669098) (.w4 191194379960002594 436363968067476742 158404911752748750 139968236185520698)))))) (.seq (.seq (.seq (.seq (.w4 85784071303925898 435655457229572890 454658273843425294 264801546569584246) (.w4 439175561217520154 271136593355938098 233559069783167762 96058573597119230)) (.seq (.w4 271180762668665710 446353679650071745 99726355404492510 171069180994325262) (.w4 140530473163887374 225123298854243146 102108142487669334 86208998438930762))) (.seq (.seq (.w4 102954714821495466 297321130898863582 83389532481327106 99546693703240074) (.w4 90567118611745554 240312364898267534 225114854856265590 96058573597119230)) (.seq (.w4 83671552912722458 86204853608591562 163613344325416414 27059633082664082) (.seq (.w4 233566246827917314 27094395371826447 405864116946939246 162354765562583889) (.w4 238910139416121722 81004411850700254 145419482853869826 145887457073760578))))) (.seq (.seq (.seq (.w4 97324218923028570 145914996481659758 144049670906782553 303751536704690818) (.w4 164175685781098018 455334010660922546 44830299735787774 394705508299223695)) (.seq (.w4 236657269047140014 79447852179725086 129272067132792495 113342515577298438) (.w4 326725513458946690 485200744297073046 435236041071827743 172760530541151006))) (.seq (.seq (.w4 234264689810015014 91419728950179294 374437626210093410 456487401844977230) (.w4 14989601490152990 182753506292858994 173744370127019858 258478293863045918)) (.seq (.w4 233982673681982962 186412079912130570 387943795204227910 80862042946213106) (.seq (.w4 270437565907539426 184413134720533754 182750173771668714 228633382453579946) (.w4 246086552953489870 179522505690132046 11027 0))))))))
def a14 : List (Nat × Nat) := [(2684,149673663288412777344985693771070966625505155821592583),(2681,167628393211568635126777179195060068244349656101896199),(3031,11693418208947216298332292411495597553905756798998),(2152,23112258438187360662339429944328653813380010172462),(2546,6021549694124206730004758481681461883323351160),(774,70730204128687536332144686),(2788,21270224095718083259540264486020120608),(463,10790558858064689770945184944226381),(508,86070109185024456670884104348677709831),(222,4460421294513595569379389258990799327999696942),(3041,1332100560627212109464955232390),(2079,5801467392582572963729227500453895),(3044,22107821762190051265131898136642120272027713192013),(3025,3579087227400558354439),(1922,6110710475085831854514835999261495030021562508),(665,1173642723223820209488510795915),(1156,1252873002502070602890086949050),(1787,181107275764355813007993209547558862150589768220639366),(1926,4422060522205918229527134586109998),(952,2698692375989713332383106111967196053591171211),(2352,978045779091281392057831366810),(643,4908882928510234058310228355719307),(663,5664729603339940281275211615053892166122692653),(2883,2819569403716382561813674496204842),(3276,745941488738920739053541300358390308470960),(575,72543076349250676476969032),(1036,5192923324204863990534057621938315),(1129,90730033680662824858816291052640223439),(3038,10953135087745282088368830200479931),(3235,699660427367429801905436355327741401767983),(904,34897299266924757526447457164953996971470414536710),(1963,10425473009923233289822368227115014),(3178,42041724006836392633937251916244713645),(1735,2631806472119964026829701754506565468583764012),(2756,63909860956439049401612515137440663361280556108275600924705272842287709618627715870621703)]
noncomputable def s15 := ReplayFast.carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s14,ReplayFast.get4 s14 0) p14).1 a14 = true := by
  simp only [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : ReplayFast.Good4 f s14) : ReplayFast.Good4 f s15 := ReplayFast.splice4 h ok14

def p15 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 29203937580618993 273815265685478918 177260234714188026 171491233746236894) (.w4 147711345037214150 171918738619569014 83388463021491554 150096537932466514)) (.seq (.w4 281972825947836594 363889504493577214 273106454465155878 172767106394692946) (.w4 28359370571060050 194999081075148186 455366625573147514 234123411170338290))) (.seq (.seq (.w4 80862043120671226 485197900658054626 365567380932435559 71097121845338) (.w4 485197900661993146 453672213685644643 84095088543336850 100137766027594050)) (.seq (.w4 485195194876500618 466341006034636839 424654032863566466 211121472746642) (.w4 420912144435850938 420876951446816105 174029688979660370 255123146917610730)))) (.seq (.seq (.seq (.w4 238774418445241433 432099900066306694 83670981729394658 92678743585917778) (.w4 424715797714508418 416553787747675709 148416711787091421 8796426065881146)) (.seq (.w4 70388142124986 406105193318128218 305623638663562002 29344490458917014) (.w4 19927065868178734 179515878550082598 188664618423625146 128429961420678578))) (.seq (.seq (.w4 176005709105008242 167279693016930718 432992573222227170 84515909176594426) (.w4 102529813702576474 270430199968500574 170654686721022594 103093141695435534)) (.seq (.w4 174032721409674914 123511067215771102 42715122818684258 456239522134534655) (.seq (.w4 121670588934065933 300976553158320326 99716408333771010 83389523925338682) (.w4 434821430415531078 270440774204207502 89021703614831234 171633389448275490)))))) (.seq (.seq (.seq (.seq (.w4 225545747345509234 301017110199998726 135602616693102041 378234463234368402) (.w4 136028798011908450 176982311577794030 280278710285044034 148138131565775698)) (.seq (.w4 300974096185237942 343472557057971118 131805968901936598 195005712372403058) (.w4 130085891288013066 148416497152102898 131811139795358482 288904830108637446))) (.seq (.seq (.w4 4996913358897289 82891077124266 196831155008505746 135609836533122918) (.w4 300691001958535986 246091041189081458 197105668245098266 83670981808296438)) (.seq (.w4 101968281175527910 270436337642834774 171779439808027270 354453366959573474) (.seq (.w4 103095422285845330 225537776191475266 197246220764649734 485195134833074194) (.w4 135885676789805735 307304019006656270 100278039700251218 136164128127657906))))) (.seq (.seq (.seq (.w4 83676208739588510 448604715225391466 179516424225755250 128425589060733342) (.w4 171777391201553266 354453366959573474 225538703602291538 417363143388927398)) (.seq (.w4 378244169807240458 225538703638598442 354453366694152438 345445642677490514) (.w4 196832920365239578 135604716932109106 288869272045948578 174032721409673462))) (.seq (.seq (.w4 55110553272094479 261150961685305550 192604653775300578 58482377438727702) (.w4 197105315770471498 385411907916435223 55100674822712070 261150961685305550)) (.seq (.w4 357408729380759522 181485138143807810 170788964516170622 58482377298876678) (.seq (.w4 354453366714864714 135999142105256786 135886183326749314 174032721409671718) (.w4 225538703638597282 288875237757490250 229479465139087871 83391143090002550))))))) (.seq (.seq (.seq (.seq (.seq (.w4 331369532426357066 75237142529676050 63836376306756298 411305312074008094) (.w4 58477017304210686 103522534446696694 128152446230897867 174032721409676106)) (.seq (.w4 359209807954121802 378235768968119482 174032721409682858 176001044778914550) (.w4 194998832023802918 411346509512120582 390768028092006693 340556214180189766))) (.seq (.seq (.w4 486042291318755605 140818476561933378 84516755288821730 102529813702576474) (.w4 276481911967779678 148416389661397486 238910139645892070 340521240178526690)) (.seq (.w4 174032721409671718 331371954961978442 343476718902909342 425671688900285322) (.w4 68763098637216774 190770595361523498 55813785355621554 196968121640753778)))) (.seq (.seq (.seq (.w4 176140042777859558 177404730272715466 372183829378178790 136025460535005754) (.w4 127441697761200474 177127872378506822 131809993115115438 19361796532278006)) (.seq (.w4 182752939686565334 230749224828084242 176002711265940902 278313363483041711) (.w4 372187557495642742 83389639890113082 319267908043869734 319305218464093098))) (.seq (.seq (.w4 83672734097421813 326585243825146202 170787620164541042 166108099767636282) (.w4 83390851098551894 148412416822544830 103803641178428902 181481582109335470)) (.seq (.w4 89023503147541706 174032721409680930 225679445472775842 288907694811977126) (.seq (.w4 118155128062289497 174032721409676082 77900120851583982 270047230776125622) (.w4 776451030982481 280145154136146346 409764002973690582 50456071114533730)))))) (.seq (.seq (.seq (.seq (.w4 58481831949172738 184438314982746979 444806744065901842 121389964321819970) (.w4 83389523917212226 113367515182075638 349108653813339622 225538703695223226)) (.seq (.w4 218641566005924630 218782548342151678 115766275943633270 194997122604271946) (.w4 152773088784590531 435938547186995494 174736245681494866 238909181707492870))) (.seq (.seq (.w4 436754265930667430 239047561180287222 6552175697966558 184436480664731766) (.w4 338124975152239794 193734535491421458 92397865625783654 135041732586311198)) (.seq (.w4 175579330671217822 246089976177695162 109287459517567478 432137011690408310) (.seq (.w4 239049910635405850 225538703638600326 86347927516156694 150100918758738918) (.w4 194995318727709998 413006075203139038 77452720470818934 72130331519429338))))) (.seq (.seq (.seq (.w4 175301553350051718 237223205000522290 386541050531222914 379924009113561938) (.w4 396539029982352506 171921324116351618 194997792387568554 196939032908993890)) (.seq (.w4 106337211990479566 381049908844106790 6274644596032330 6686952746071002) (.w4 389772480442602338 258053362870454430 197255691204237518 152783873344869286))) (.seq (.seq (.w4 229338791922700582 317579964613335350 101967838747758762 238909181736979026) (.w4 225396299828761330 176419847079794946 192605203674629758 86346471667995630)) (.seq (.w4 196118993721430806 182748889241945262 41356444424016714 186411972418806917) (.seq (.w4 172615661226104286 83391757487342623 344891339253159390 37099001937463362) (.w4 110139074081788770 171915504532918566 45708427258172150 0))))))))
def a15 : List (Nat × Nat) := [(1945,384643484153380497156471479178920313372013082760921135),(2904,240212410527974682540351208847805978436505962813972525),(1033,8377261637116147873934748884902033),(3223,49330297066827031039237769963977756561593487949840),(2990,436937016063155285780844915284675404341290),(1812,8035284887938279666726423932615606997413950189544672707411984),(145,22107821748578756547694873839016838148528570196010),(3017,2698686929643991801793919707485063725997752462),(2959,2676367127468601721842605861686685016592220177),(2552,1544872250949804604894220063561580194440485136206076780556),(2419,626058628025286681),(2268,344404805534472700426927165496081452736651),(2052,2620615264473370557727148988089579269446500410),(1918,212357466635079308396404549036898013937693),(2776,14251191040012944349365480793306740942150855532556),(1149,1332096328722657073973121360011),(2774,104495967920672655319652005127359292231053647774973803845036154885),(2817,9131879689459272441749155202735646552042361026585672462721081822236785998832162071937076692783625050202509838377398711754762),(324,334146471896546887632440014629997736533415650239104554900475470029978730258521405961513524386839960111613634185993539478456262377479)]
noncomputable def s16 := ReplayFast.carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s15,ReplayFast.get4 s15 0) p15).1 a15 = true := by
  simp only [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : ReplayFast.Good4 f s15) : ReplayFast.Good4 f s16 := ReplayFast.splice4 h ok15

def p16 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 234120417546671457 181487672242674178 173608507487095678 86352192422872702) (.w4 127834568188957770 230749078954250626 416095403097499299 401459013689217902)) (.seq (.w4 29625252294235314 81602247196858 45965042853031874 170651491340194938) (.w4 182752875095854138 179517540651439574 347979459534588310 139264458596489478))) (.seq (.seq (.w4 222866065910209158 319304857714629146 157138733897297717 83398951357452486) (.w4 115760112542353738 190779846981391842 110133765646525298 196686217151715742)) (.seq (.w4 192601887943889654 225401707091397918 238906136497164534 425212881152452130) (.w4 113509403742641358 136167684032498010 254677690172252766 252277190006874130)))) (.seq (.seq (.seq (.w4 230742473132154878 174032721336539558 92961361151202142 161782280628144978) (.w4 154466263676948974 485199365410066678 390485415120641027 389784463641618582)) (.seq (.w4 170651903522314930 176980503473099658 174729120404542766 230747365088899174) (.w4 161502287359580802 170789604515852414 263818437078227202 19637593481875674))) (.seq (.seq (.w4 86629501178156014 485197802162165206 252281691379506179 86626559215342574) (.w4 176419649511168258 175995590161929002 92962988883906110 190775066505710418)) (.seq (.w4 174732590550033218 230747365088899174 263818437098936962 354453366769389786) (.seq (.w4 436783723769434962 485197153435851006 349249283714358275 416094247777668458) (.w4 110132292704340346 229338740441550398 105814213930978238 425242442185772389)))))) (.seq (.seq (.seq (.seq (.w4 176417669545529698 161500981756631454 139267834512087418 360783104903418058) (.w4 121389341549205926 110137536546802002 219025975511289406 258047512857095002)) (.seq (.w4 54537694512875242 18239757591053702 106756830413522558 113788095512251166) (.w4 252280037766796410 197108872001030390 176982320487798062 436783732471438666))) (.seq (.seq (.w4 270429693175075034 110132468538480894 128286882986793374 174449427873600982) (.w4 192603966670576258 15692377289242078 285212541061497674 6544729206234774)) (.seq (.w4 237365385909305346 218928843521071702 19635343155210390 347978918243800550) (.seq (.w4 182753643893822306 170791820719098262 238344187300880398 259460012029064470) (.w4 113368223878810758 270432961772456258 172619913494205170 175999279592049722))))) (.seq (.seq (.seq (.w4 196684245721092342 139265068501641050 103521868627153190 75230877180564602) (.w4 390759219166781822 359234902190789670 42579109642444030 174736211266963070)) (.seq (.w4 86348026304600418 478162890373404934 164173722901755090 113368198055399218) (.w4 110132352574365190 152775914681473438 354453366749728318 154463643502580562))) (.seq (.seq (.w4 127125288968461314 184440488110665874 19640848937464794 182753106914641082) (.w4 170791820589992342 110132382639136262 197246053255024190 485197802162165206)) (.seq (.w4 467039784213454079 80718526641276090 96484083516544486 84234442725069582) (.seq (.w4 265089511291948194 435940192192371966 317582193554821614 127442428234764790) (.w4 83389571150843214 139264458689154842 225117865566476930 152777585311159026))))))) (.seq (.seq (.seq (.seq (.seq (.w4 174032721409674814 361067654091486686 310540457165263854 354453366800458230) (.w4 234831655700337490 479851777944818418 360783104852037446 225117865500674454)) (.seq (.w4 485196096849513530 157982188068972559 154613859948630002 53558802852025266) (.w4 360786029647965998 409477481330708118 63120972122494026 59613482555736074))) (.seq (.seq (.w4 342773319413083502 118159938532613122 176419649510904658 175999279592049722) (.w4 239578089807352054 137293635623000414 368779553466947998 116894215052034894)) (.seq (.w4 193730974693657062 20202957386623218 14439875790931615 409616462005863966) (.w4 82122143419663734 380948324122831434 190774396495671793 233560731886879566)))) (.seq (.seq (.seq (.w4 44830711177131486 241298953219413478 409630867487923494 380911640871242434) (.w4 192599869196536094 128710418308077026 173744344357604954 102671238416374254)) (.seq (.w4 102708402823433274 86635308023094441 86064038694689410 95071391468457018) (.w4 136590876029821306 333735489264618442 246085036963338606 193738533834012026))) (.seq (.seq (.w4 155025064643206350 48630624228545346 416242376952054642 42152662676092010) (.w4 238909173104844294 110129930143206634 305195228577335558 105206849656261802)) (.seq (.w4 18934412879924170 106236426453455994 136872217764108917 154464309466827074) (.seq (.w4 436828786525542654 31033769630053501 41589745902917094 186408300364371298) (.w4 196972558415233026 461134874051154854 229336326525751878 436786305076369778)))))) (.seq (.seq (.seq (.seq (.w4 197107536208270070 174452369766288330 110132352523770502 196119062340895258) (.w4 233559490664007342 485195624389878242 326023054191266763 171632010691550990)) (.seq (.w4 238910139547061194 102671358660644010 400481550920299998 190784180494478838) (.w4 60168409611570426 174449324647974142 184437056324440874 279824445692384710))) (.seq (.seq (.w4 258332488193738462 400469032074806642 234129841036918786 44690275414257198) (.w4 116888306350227574 171071685032219442 415991958876258842 289286308951432977)) (.seq (.w4 16677592131771566 172767656228618242 18934412934058738 485198613798922474) (.seq (.w4 258361565405295711 18941826269391989 426941685954708302 29772101304659446) (.w4 415957530424325326 196120823366881582 176417991606342386 184437056324440874))))) (.seq (.seq (.seq (.w4 402166930446981614 233565452081769974 159951206308090670 246086553133584562) (.w4 200593616554368518 172910519328124774 184445573260575254 258185527525708782)) (.seq (.w4 446354285240329286 266208418897922430 174449324716136862 282673798866211654) (.w4 96478909199747486 485197759099901002 85503111670178071 129129289422807034))) (.seq (.seq (.w4 426901962831368054 475623705735802358 288055362835776022 100144045296920937) (.w4 85500594855807298 86068853570080558 86627285116984838 86110965544980342)) (.seq (.w4 85360746438920573 179514276399484030 190772292009926650 246083748401718346) (.seq (.w4 238907210254065942 86627285056295722 233559439030554198 83391207841374487) (.w4 266214062512878910 118187911706385234 0 0))))))))
def a16 : List (Nat × Nat) := [(2472,2843674445693154024147484791601445341108584587),(1792,40047760244417438254478179611865350216),(2828,20661411821730519384198),(2620,792320314347832161332965400593),(2728,6222255038451840324394688263110791996046966816),(3103,2821372338866532890223422262509763249952612476),(1835,8722067550928977887624367342723211),(729,50972557123499361393828972926550469365195982077969),(2225,12697843715517277444127932444151684783110583722001),(1748,38884584395479949677112008358671515676),(2046,23096918642898531277977260990857969681),(2117,40047192336948535786282311113605914652),(839,918980756696078564052342878778964935047707433936042333581147795920713869202653212)]
noncomputable def s17 := ReplayFast.carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s16,ReplayFast.get4 s16 0) p16).1 a16 = true := by
  simp only [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : ReplayFast.Good4 f s16) : ReplayFast.Good4 f s17 := ReplayFast.splice4 h ok16

def p17 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 270436178578052549 282673798866213510 96478909199747486 485197759099901002) (.w4 18930109481001239 179516295129532670 326729958574593510 127451417324102950)) (.seq (.w4 266208418897922430 174449324716136862 129129289220952874 196123696705112758) (.w4 485199618880775254 80995002543285543 190775685029495638 257911414054521294))) (.seq (.seq (.w4 85501913509202298 196824738439303922 139268839625659846 129129590077725522) (.w4 238909014151596446 136875743895003415 334612473235704594 182750572949735838)) (.seq (.w4 279723030871251438 113367089982021006 288024747336766250 257907076048033070) (.seq (.w4 174449324704729466 233559439030555462 139263990718439703 279718302953971990) (.w4 86627864805057830 172621657217897546 305023534448446522 13167495761309566))))) (.seq (.seq (.seq (.w4 49058527367207994 77513796812986 475634731021702726 44684704623297358) (.w4 170928374923728174 258185527525708922 233559069736505202 240771981977526774)) (.seq (.w4 371629112655676973 313217403196217922 18090245512180942 184439173759304950) (.w4 174733470990146722 446362132179914614 233559069825374906 174448504205153094))) (.seq (.seq (.w4 345412328863242882 80994980913939286 197249218566886702 258185527525709274) (.w4 170648454735930434 196123013753801086 110134431509714390 196796736381326122)) (.seq (.w4 45960348675539798 190771501581799798 197249068238705786 113512663555579042) (.seq (.w4 314904376107541574 128292762848407950 240742290889577942 170652457572964998) (.w4 110132382640970222 485197071806302590 129276684109650619 474611945923612938)))))) (.seq (.seq (.seq (.seq (.w4 263650985954181634 83391143386484546 90426613049264458 225114833239083914) (.w4 469747147048390207 37824353254319661 291832602049847337 144471634003567794)) (.seq (.w4 485200744012517206 369508214914584383 234540598656970094 246046159835699730) (.w4 129138029624760974 100419679182719670 110132661733758194 473235810203047154))) (.seq (.seq (.w4 49905787342620150 6685032844558746 29766573645955258 200634258487453530) (.w4 343477006548664446 223003921318617590 86347927495840526 49898561970214130)) (.seq (.w4 6685032844559770 223005291456037050 160796451502659782 262794191638302298) (.seq (.w4 14427398829323630 59221919119512334 246927017939906569 12464688785300611) (.w4 102110066589860195 308748163016101398 417217656634672837 77618595286299310))))) (.seq (.seq (.seq (.w4 221462766920990726 218642442201798786 278595868136016122 171911149150475302) (.w4 42011031817880938 363073520696890234 273109155681874009 50455255216887942)) (.seq (.w4 32451704537724382 35396472638744238 49190129476600799 173178744334517186) (.w4 223146470091887442 220787340279360090 219060067508618633 30757942745439834))) (.seq (.seq (.w4 73406678761572210 50046644911638567 21048016635396878 223322440433216458) (.w4 129587953091548229 83249753099668673 320922232067920686 200485871776371138)) (.seq (.w4 318674654207088706 398089482875112682 485199159228437338 411453991137479915) (.seq (.w4 333900994662574230 218360872733577998 42751067285816950 423830952832347045) (.w4 170795226470352638 326449771932357674 200485871772963650 174032721410332738))))))) (.seq (.seq (.seq (.seq (.seq (.w4 171081013745358322 181596507698181598 334468523464664818 218220143988517518) (.w4 354453388170561142 171643963698778962 181596752621799290 461689899812333298)) (.seq (.w4 58201615440096658 218078049263752682 77900121158825242 18940348419353326) (.w4 174310047611945042 96488172267870266 378386561041108038 83531880617943918))) (.seq (.seq (.w4 83671007443357486 136167684081520426 218501069014901510 77619088427562462) (.w4 79038193715183618 177265530428523802 385810735127922350 273243090276133042)) (.seq (.w4 461835894454949290 181627718235000266 414975035331253014 79735279782143354) (.seq (.w4 60165798162925310 218360872890730362 177125303877833806 124250614495122922) (.w4 181633439067218693 192754097305490738 195137916000609430 77487749147067562))))) (.seq (.seq (.seq (.w4 65796981628411022 124200839988447002 171073085191690342 387246378310239918) (.w4 42719409229207610 218078762063174170 334476729704232218 118997564424523554)) (.seq (.w4 442417552744188954 86215805735605638 62708852863346470 56367286158429642) (.w4 383592022687547398 387240502902589262 218218795230894622 177406272195336254))) (.seq (.seq (.w4 478303009411237550 387289190544249770 193869521723924833 171916384864114090) (.w4 414975035045119254 79739394531075450 197532299831609086 383304130845937442)) (.seq (.w4 333911491623856790 200632446125277258 218218795074661118 177406272195336254) (.seq (.w4 478303009411237550 19075918290990558 66785966593479370 177414200721344374) (.w4 419045873783965559 60166648940409606 19077108927903002 62841038978461319)))))) (.seq (.seq (.seq (.seq (.w4 388084115913649450 235109114898749498 359513924752802251 418906884340395306) (.w4 216531766435846978 110562329497803290 117166546870546986 186552907545775566)) (.seq (.w4 292676468541430798 50455104753829962 492591962456414 62841219197239298) (.w4 44408503879806594 200481044097860854 233842481783970754 174314754716277278))) (.seq (.seq (.w4 459302748390102514 218078371073962694 427045140170749210 124344159100537926) (.w4 61996566744206222 44406253341709702 406666665745655926 308579804725582066)) (.seq (.w4 71285464214090746 633707414095270 132785835295965186 55381883199356950) (.seq (.w4 385844406610626090 195144942263413778 458453307195593806 167693830717904370) (.w4 410474841674814970 200487216007152158 172619943477582786 235244762851776522))))) (.seq (.seq (.seq (.w4 197389647082492914 485207087754450046 245518329089918839 186560320754462339) (.w4 168959140968207858 170790978989527754 179663402237365146 235107293961717610)) (.seq (.w4 478303009411247506 65483273858388914 176006825696374398 43138232833846911) (.w4 197818426389497698 418770424745497294 168961116571379806 45952188137674118))) (.seq (.seq (.w4 197396853892126778 43419888346141618 182894355631377986 179617623339505718) (.w4 372746418448704262 192754097162884138 170796630904476978 197667823543322778)) (.seq (.w4 168257695499627326 45956830976479910 195139324443823682 287465251711030350) (.seq (.w4 43419037789920938 65666577478125730 12315296929744662 211121313219042) (.w4 62841210607435778 174310047279820418 43459874474235962 0))))))))
def a17 : List (Nat × Nat) := [(1987,89727027822273807972786607101203021852),(2377,512568838860487677627370930204),(1710,732322051526357299755713793860784037134365),(2316,344405969359502358064974978862888344961164),(3372,2596457938156324294582470210478109),(911,21376970562948450911051364991699849299127532880011),(3337,309519165665453816847513296908),(268,732911283270108787338555818025),(975,11358765942914703712512991416483974),(429,2819480263873784369906746466230286),(1298,759549127308481792824817836774040057249820),(1668,2297254459093621727921049848547540952188026909),(1658,10072404199438558003272),(492,1094416073084184883662895267994),(420,1282534898240080940329217507333),(1824,4616806912048759200641095304959822269061840926),(88,86069460061247432132789777758442045445),(2193,340319256851944841550991052243367860748318),(1553,23204148559407312742986652920970030097274111533116),(2579,197476617736481401625343874172000247689954799128653794220592980013),(169,10425589365103181593424181961547821),(247,1272657370863874244685628489750),(346,21270000853023623083807607861461491748),(1568,29780772124286313976311401310225006564196932255750),(476,39879436331495909377085282394682433581),(521,113039213249467086776614998),(355,10668856970686444119337150026620973),(1586,7545947725658798470982573318578213),(920,62266801004645694994595868),(1297,162609304244127407713632401),(2280,323983044986577269945315617769047247110221),(826,39549299750949854959294284964331397197),(2319,456348532371932708097122546096886370678819262305906976522633263684373753463959321801313067039),(134,304914270599833847892303200915114942521361),(2241,280425904957716015487153179105917939056717),(3281,34894779011852227190018498196566195223553672339487),(2751,2865950685243623966973916442674832346093821983),(2977,316951037030858795455875375111),(114,26254849305370136233615034856581095431),(477,349852314573861281371109943164638517895175),(2976,58489236752195645348225715610631528455),(2975,4036609126609875475975234464473818757849153567),(308,7095750207760909039420708441172315621343429288510502659337139226272849927)]
noncomputable def s18 := ReplayFast.carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s17,ReplayFast.get4 s17 0) p17).1 a17 = true := by
  simp only [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : ReplayFast.Good4 f s17) : ReplayFast.Good4 f s18 := ReplayFast.splice4 h ok17

def p18 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 197396853730907593 177406259569169534 167976180650711582 197961341669152246) (.w4 460894686641067502 192745683301375605 181627022386073070 62000075615314694)) (.seq (.w4 197812572219189910 177404730272058266 383629805533992426 224407701190674577) (.w4 177401655308391926 218078766255379946 58203495588279578 167981898469676458))) (.seq (.seq (.w4 460850487319139786 410466913144608050 774775959001630 55520954254962118) (.w4 63133547553560058 235113749001994250 372748720600062010 218078371240022874)) (.seq (.w4 127448839162410266 357416640748522166 186550717063302590 44403599016924550) (.w4 48637607674580242 383445113316382054 55804606782313382 195134874876195730)))) (.seq (.seq (.seq (.w4 58203496311490274 168116966599759346 179652123448775350 200485871826306922) (.w4 235255238261545922 60171317509436102 55380212464037506 177406263637650134)) (.seq (.w4 218087334824842730 96484083788527070 182616587107381238 200485871560231822) (.w4 485195839152265282 317013745986208415 23583324357601974 44689978778127610))) (.seq (.seq (.w4 308570884230288206 216531285343802446 478303009409143934 48625285423342147) (.w4 76915230035616310 218220143791506606 40886595154711378 181624076209555558)) (.seq (.w4 63133547555259954 352094988337578 412302465884684310 235103750469790422) (.seq (.w4 66511251697382086 235248735649475986 457376249432184310 389502735064967789) (.w4 70375569295522 346285081930565374 168116962547926694 410466925721751882)))))) (.seq (.seq (.seq (.seq (.w4 174309012544892550 58200713298778170 478303009411241462 235249886730459642) (.w4 109715968281979711 6979384310826942 25123645338757810 63261503163400206)) (.seq (.w4 172619848843331326 175999408445134858 485207087754450346 29767329926785955) (.w4 295489272641951026 83671978122747738 99715557857495362 404132910033996574))) (.seq (.seq (.w4 478303009389744894 96198130047457786 102108141530876778 311817088931269062) (.w4 179655013886666690 55807956883939646 393020004057027446 41732721983559014)) (.seq (.w4 256214953522172746 176421109776847706 197386103552414798 197808844195304210) (.w4 485194052771059766 167412188334959523 136739193939497482 172487521227450462)))) (.seq (.seq (.seq (.w4 69740701971711814 382177999169983794 63415035610869466 65656170772627654) (.w4 638530663810590 78332105318268942 51170070785624238 174308750246611042)) (.seq (.w4 176421109822985794 197390364049085358 233981342613575734 175014246026647562) (.w4 382596732608919006 382882360946393094 177404743145296554 197807787790373806))) (.seq (.seq (.w4 175293784199600182 55382484500123979 478303013881710274 29778181919708022) (.w4 29806383909897438 144611606986044713 428345178170135942 395830209941803202)) (.seq (.w4 47500369235352382 364588282648529182 10908248484944990 6826543434368582) (.seq (.w4 498274225555626 64247610474823698 402018948386588454 218360872896768714) (.w4 216531766435584510 171073596352698882 29771805054538670 64437181944108534))))))) (.seq (.seq (.seq (.seq (.seq (.w4 278171848508772729 250026266632462438 319091953229566870 136729032304167986) (.w4 200485871635075722 218087334830741570 159953220363597278 177265534580233098)) (.seq (.w4 478297262738968882 77900120788801590 58197457808730754 218078087726044650) (.w4 62987517796136218 212882251780426 382882361000270882 64392814885677814))) (.seq (.seq (.w4 218219512309554954 8097626331093494 190915129689836794 279611113578640666) (.w4 291970697963049409 190915129769002790 64429240791925582 137998113195496013)) (.seq (.w4 165758982398612070 136739713571172849 477738203995244874 166286241149819614) (.w4 188807872724144742 229344134748384690 440443993711122802 64394773372014698)))) (.seq (.seq (.seq (.w4 218502580867765082 190914476874732462 485199146602267470 53985387591927591) (.w4 167694741327392026 478303009389744818 225961513303449355 449877120625224186)) (.seq (.w4 136729032031538402 167412338455021914 174305344430740110 154886989880038978) (.w4 478297262738968274 279625012150081590 40611477731869445 66780679112687698))) (.seq (.seq (.w4 402024192657790134 233840613378559238 29771805069613562 307127952210605338) (.w4 227085819496959610 156436772803252598 377961402212619654 162205038808478238)) (.seq (.w4 431997248950309034 175298362474039618 174308707439817450 175012450744211010) (.seq (.w4 190915129722343874 485199159244829978 83953616540967411 181625197025233454) (.w4 130255790651542666 193866300558352970 10344443982583874 234118154417799170)))))) (.seq (.seq (.seq (.seq (.w4 188806481215035930 351963870654043214 323349445488743053 458598455515352778) (.w4 170791670188027366 35681834813161646 172479072642077362 39055849183057386)) (.seq (.w4 51167669990534890 385414952724005206 55241197258353366 250026811867333738) (.w4 173606871088437314 29771805054538670 30616165444818102 388083626293402494))) (.seq (.seq (.w4 184584390938920162 233982733846388490 478303009386732022 413287378463339998) (.w4 413420437529239674 190915129727849366 35229352410690842 320957758863377750)) (.seq (.w4 55244817856398322 171489799975670666 16688518842231170 176414967810567922) (.seq (.w4 29771289732388874 188800287842702254 70568690778982 235109119016643350) (.w4 218217042925655166 218077958957111802 220189012635366682 330383833135350851))))) (.seq (.seq (.seq (.w4 146724374371830678 192746027192494318 40463275634525518 17105628527013610) (.w4 385837165410725214 182889536496666150 170791670390128718 10344443968165954)) (.seq (.w4 247628545092420978 43992308483424442 279580653686430206 233842477488737530) (.w4 172488388628910846 38497074206508099 56800472223918202 17240348766307022))) (.seq (.seq (.w4 373869505328382438 277048448174200298 29772586754966594 188800287842702254) (.w4 70568690778982 235109119016643350 218217042925655166 218077958957111802)) (.seq (.w4 176004303450912026 63967329857636286 17100135263830030 219622498046649062) (.seq (.w4 255516089592387646 234128655251472570 233981295126714906 70159765375916534) (.w4 175992759985307662 63976963469288166 395725296728081954 0))))))))
def a18 : List (Nat × Nat) := [(308,349847495757278320208786885474654464770055),(3274,349850154213269880369236803107790669471773),(2648,349847495757278320208639311522063513288711),(167,2654060936091639050908946734308391809687592988),(546,1280729121317508293186190912944933091600496731589152459223828858642456),(3249,12656114602354149975518557655155179820404549761516251713372167),(2767,23478180271592067256500779672622037944333307740167),(432,4649007398023202447390),(211,23274220370049412540538887),(1136,5192908473760796942302365944774660),(57,84909265954338919966404456800861134894),(1986,2843673079246044044409848305116943608021393415),(830,40047172044628456438095931890131410951),(272,347128061431401830965491956258401452957703),(2656,178107177252362556134750675095732916228772476726943751),(2811,1745754460547169726560792145531720228245686810297278336451301460852750)]
noncomputable def s19 := ReplayFast.carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s18,ReplayFast.get4 s18 0) p18).1 a18 = true := by
  simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : ReplayFast.Good4 f s18) : ReplayFast.Good4 f s19 := ReplayFast.splice4 h ok18

def p19 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 233983219514289133 166539709689829914 159959513711839554 176983428339535490) (.w4 494593462444974 385837173871805994 422854028018265014 395683454969382854)) (.seq (.w4 6128787337450574 30616165451639170 70568698125182 279580653508438806) (.w4 174310047429890354 233842481744779322 171073596352698874 218087334680663346))) (.seq (.seq (.w4 442695801089920250 432002978346379010 112527892001920358 218502580867765082) (.w4 478303009403241702 377965103275816414 83389515336585590 159951589447765146)) (.seq (.w4 218499634787978882 478303009403245462 351357020667885022 137298265559862902) (.w4 136729938216423218 83248807863191874 103245407118369646 457613284504180202)))) (.seq (.seq (.seq (.w4 175997522794184706 48624808741508222 412022949787020886 197809007380212354) (.w4 233982742514176858 44122111162782546 235249886732167966 220472008028919866)) (.seq (.w4 2749962335622390 477783395939457078 301954843365544441 488021700281836398) (.w4 478303009389745642 177124797264762434 294612258845036162 157419255289941978))) (.seq (.seq (.w4 319124829756787042 250026266406498294 142828173372627010 83675946685373281) (.w4 413560462139403750 176287699475697626 175431759941151494 385837457338741030)) (.seq (.w4 174305060860537622 234122195823958074 197953103713868282 478303009397739138) (.seq (.w4 263678618889136955 137573504189796154 113648075282647378 96064586732609294) (.w4 218501069014895666 218078500075540098 172485041835848986 83955291356333894)))))) (.seq (.seq (.seq (.seq (.w4 65944140033495002 385837457227448334 175431759903534726 218501069055791962) (.w4 182894127975701018 485197862407051318 83954866199496967 432002978605900166)) (.seq (.w4 218502580867765082 164988737102484394 231587018450341678 301955633846757614) (.w4 197399220322245346 247628557975226630 70568505837306 176419761134316346))) (.seq (.seq (.w4 171071715155974646 388366445616502066 218220654951733310 219768316338574070) (.w4 477737392242235506 182891933348468218 218072826429243470 378667708486497562)) (.seq (.w4 353770338726182 400051651501560958 477740136950082250 2885202438984782) (.w4 218501069014898810 29771805071971222 197959129375116538 218360868680572682)))) (.seq (.seq (.seq (.w4 485199150670879258 442701325643061371 364582111036642382 39899286278315714) (.w4 184578150133732598 400058579387090718 200485871845845706 173606299911395394)) (.seq (.w4 44122111162782462 218087334837299998 218220654951733310 53984815486186974) (.w4 292950496272388978 263678739196619078 162204140928572258 84234915224293546))) (.seq (.seq (.w4 113648994405648722 130677401833639062 250026266447383602 177124170130987074) (.w4 478302180461063658 27208771817117750 247636632346232998 218078499933718378)) (.seq (.w4 171073557696820506 211546479304915 431008762153075018 233849933551967102) (.seq (.w4 171073596352698874 57913830805642111 212787725675222 218213675417141250) (.w4 13581522320392383 197632386489189922 130403099288479490 83671007659102662))))))) (.seq (.seq (.seq (.seq (.seq (.w4 156296048333754750 291830716648987050 137434544827865954 175298362266946774) (.w4 14284857268313634 174308720130720130 176421109822985794 197948624021820230)) (.seq (.w4 40748186704614314 485207087754449998 143908658548350499 157278951530891610) (.w4 181631759753350018 250030870455981554 218078762041153602 103693728741799194))) (.seq (.seq (.w4 114077765335454089 130407819383084530 103659042418396110 70813280567674) (.w4 385833514447077386 57913482946485794 219909028035507758 6693485576000354)) (.seq (.w4 184584773001876662 368667432404845702 174310047649958962 190915701015124026) (.w4 197948623952872270 172619900527523098 279587289467261194 156265048392405910)))) (.seq (.seq (.seq (.w4 277049479078688302 218078319554527422 153477798240793882 319124816940310738) (.w4 84517459839619930 200491803231324510 279581749058540426 485199159274574742)) (.seq (.w4 175149451744026307 301957274331067950 299710568441384578 83391984965979954) (.w4 303369395065784658 295623778295558134 174308784918827914 176421109822985794))) (.seq (.seq (.w4 279581061851059014 235108638142444826 485199219374496286 130255790730292387) (.w4 197673067659466086 150663671359153330 136729066346581810 84374707769510242)) (.seq (.w4 174317838737803582 250026266689607734 13556934798940226 175018016959299914) (.seq (.w4 48630173509555010 197390020573331458 77622358038621782 220044710192415590) (.w4 457199674894129258 80854935124521682 388371827557209590 116891016215987430)))))) (.seq (.seq (.seq (.seq (.w4 174308599888549170 478303018020575286 235249886746712566 414656358254842706) (.w4 478303009250281390 388405555779148282 13591967526236905 14568067416270194)) (.seq (.w4 11612799147246058 218366228713244778 235249852387112218 312332919848895626) (.w4 423555297492665566 228494693491352838 103939147454428294 250026266406491262))) (.seq (.seq (.w4 173606841077274690 197531088755167182 168442396534446134 77054988233933913) (.w4 77629148021064070 337277393006952854 218360872571054870 173606866847078910)) (.seq (.w4 331200788445857410 102395633905545978 116043601882712954 172479824619046450) (.seq (.w4 69735672739997490 190916319353835826 459161362232181978 257058914475250550) (.w4 220197748510490626 197952648447465482 188804823338388770 175434912139118694))))) (.seq (.seq (.seq (.w4 32024953405648318 382876343578330878 478303009411631390 337282529848405102) (.w4 179656744725053770 75648429538874874 478303009397741046 186552920529469771)) (.seq (.w4 84513761939231110 91410336996459194 88042219004826930 166576001142426006) (.w4 321798811970113346 142361602417823850 81704136080037362 78047443640977694))) (.seq (.seq (.w4 55380216700535602 182888720811886122 218501069055791962 197954452332812794) (.w4 188804823338388770 218078774853568354 339496037182813466 83671484510701970)) (.seq (.w4 174312921008115846 182895034287330882 485199863861811254 136729263897612423) (.seq (.w4 303368944096980458 179654996764334434 253543831592178442 174310751802697706) (.w4 233983219272324674 138647562 0 0))))))))
def a19 : List (Nat × Nat) := [(1759,25921507811915978841363392590289928199),(47,5537484085083909254933662037942284),(411,86070677010778434664062580831635611660),(1986,4888570806225370220929769525092359),(2759,50182535512473329503100968778533822471),(290,212357134835162886387992055715172788183047),(2396,188583038289909045071409915132367097538771372411691015),(472,1544909670964018630500498739067752515667725635858976604167),(1057,4341173317423888005732748616833499619399621261801102124473824780672004127690768744455)]
noncomputable def s20 := ReplayFast.carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s19,ReplayFast.get4 s19 0) p19).1 a19 = true := by
  simp only [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : ReplayFast.Good4 f s19) : ReplayFast.Good4 f s20 := ReplayFast.splice4 h ok19

def p20 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 55380212416974981 182895025683507926 485197733558032438 224699827720847719) (.w4 274549065237470842 253540318363976165 60624234386103162 171495237587119313)) (.seq (.w4 440441021659126651 303369395151112530 247490822682127258 200487211671295402) (.w4 218078319720078274 253588576703690010 171771940653967337 488008179699460075))) (.seq (.seq (.w4 284509502264381390 477324611558246250 83389532515930114 250025467457767766) (.w4 218078762034862146 149818108034364698 117167221184836863 369089979703037390)) (.seq (.w4 388365840176194642 231730156716492914 238341743452687966 339532225143975978) (.seq (.w4 137152021825390994 188804711613540854 200485871776375682 478303009397741634) (.w4 30622804463564254 319831704088024050 234131408528544846 319129429806488054))))) (.seq (.seq (.seq (.w4 485199159228437338 482946006362000423 190911341580197378 68200350614226902) (.w4 488012401336987394 284509502264382386 143486407150609078 84233931626711434)) (.seq (.w4 109426453158365974 174307775524319442 177264108823975490 182892843824654486) (.w4 485207087754450410 81136100864199719 261847425124603374 71295389992037866))) (.seq (.seq (.w4 218078057550382882 64287068401251610 440443602739601253 340385390403191126) (.w4 64246678503884330 76069353681654966 129414002682168550 99434061413159754)) (.seq (.w4 218218795092223410 235108642467157570 319831704081336862 218078319653227290) (.seq (.w4 327150207018054938 114636566245740230 173744413138557666 298445588968577290) (.w4 440444900004929794 55532713972009070 250026266447381618 115900373398788162)))))) (.seq (.seq (.seq (.seq (.w4 218087334830747114 440404008879723354 174589409365659742 6979143620441646) (.w4 413565740306202638 397806912732206206 99155043074769766 200485871777027318)) (.seq (.w4 233842481783970754 146724185506126330 100008582125917262 392700408061825186) (.w4 478303022452781914 135464597941302107 136167890197226338 413700400463285466))) (.seq (.seq (.w4 263675058220370322 137152885324984906 218501069014894926 131244363105249114) (.w4 485196410372035326 172092014822329923 174311632264966757 109713046726751710)) (.seq (.w4 184723878551816682 44966986928428466 460395685488297190 288138789621537002) (.seq (.w4 264946038177076066 121808324355100178 257341995876160306 174311632553188574) (.w4 195419837396617706 140671017401919638 431996278237893126 181909871822706246))))) (.seq (.seq (.seq (.w4 260062501211408970 176983466958458389 260017889256877046 171913670431409198) (.w4 267902942426502334 83953448828472154 441847902435086450 236516571355492342)) (.seq (.w4 388799086398347802 270433751998208058 194152671783359322 44971264757269746) (.w4 195415370706521134 79447993859376358 293656931243767262 434821654078361854))) (.seq (.seq (.w4 164172846551207934 127721815529032018 218501068971249202 238909173057527302) (.w4 164220271558726570 441859155301446053 447243360641291178 97181797776297493)) (.seq (.w4 432007531390503246 174311632311227970 305158705659186778 83399204760392498) (.seq (.w4 326725968469890042 89302581486756422 175011011857288238 195418922604366538) (.w4 174308071802483162 385800586407122450 353525259382522 218213791384928258))))))) (.seq (.seq (.seq (.seq (.seq (.w4 120686045243805927 231589603909766506 83248769243224506 485195066016599382) (.w4 391745227686712851 173601025503724902 167844334069060434 153057003241508167)) (.seq (.w4 43699975866061055 296336518263444294 431996278237892510 101234483078830730) (.w4 443784555835886154 133492233188226338 102250314555789638 172899630608922078))) (.seq (.seq (.w4 93950801218838934 140634807657761394 435233240696949074 485199416962396150) (.w4 140817205311081071 83671007447421102 238905002577310278 152326967355447602)) (.seq (.w4 110412861165734242 155168005396828418 385800860961936266 218776943243243222) (.seq (.w4 467600741186600962 249858497315812962 442985479329910842 459557321046955590) (.w4 485199159454269982 156015191954207495 277999411014078366 77899283469143994))))) (.seq (.seq (.seq (.w4 45107570026939498 45120449522140054 11475403165861123 101265143730582335) (.w4 83953032188857166 485199786509273422 1910472321571467 28052462014891466)) (.seq (.w4 175020159999745130 70170078522056778 52002611521848114 17240348766437386) (.w4 235243220755481070 365579144630573570 45252344674719762 361591380472955198))) (.seq (.seq (.w4 421860748431132378 361602392359371070 238766631524959914 11190011549134834) (.w4 179616364780789406 468027888600690746 211546518137794 179517587741409766)) (.seq (.w4 218783093897240222 440543668331288654 197811219654063378 169251700317070862) (.seq (.w4 434392243021354466 174873551636604430 468027888590066506 63977216588193410) (.w4 211129868158498 17667882752999426 268046913958380006 475633932250590686)))))) (.seq (.seq (.seq (.seq (.w4 58476570688684150 11190011316078182 218501567380922014 58526417887369290) (.w4 446504767982736329 180368549775214898 436079331911469162 177401315865604002)) (.seq (.w4 250871494737725170 179514976452683638 179666155310094882 83118361197478006) (.w4 467882619754448658 50456071107849470 492604879864290 14285303906107394))) (.seq (.seq (.w4 45252340273328954 335174744670011710 218501571565656066 17071021205952586) (.w4 175999975528925350 413001446395293682 226811426847266286 171776703938237434)) (.seq (.w4 335174744517051654 485199172130379842 408354987347318859 172908608209101074) (.seq (.w4 180510253467251918 409480526739084846 440301628382579026 226524265741627630) (.w4 216812768951998538 485202719826445574 256079095182040735 389638962794399134))))) (.seq (.seq (.seq (.w4 200622034829651734 343476500029712534 335166670010258194 472209800779739438) (.w4 371526591997094206 410185365075858933 219063890117591734 237079100243116830)) (.seq (.w4 235397642396440774 50887758404853150 49750717410771762 16255182068711830) (.seq (.w4 171775342411197694 221031212730754358 11331195374868614 312797977963572479) (.w4 335172356794166666 485620464577000926 485487201179870274 335174658767269890)))) (.seq (.seq (.w4 432465924334751278 81843984498497009 307868657057735662 76498480715739882) (.w4 52143756987401802 410039108262887426 432421140806443930 223151805789449734)) (.seq (.w4 166989791064691502 171775458353165582 11331195374868618 44690141927117646) (.seq (.w4 197537432307176874 458746359945078070 432426414841726386 505094936925766) (.w4 1553751801862 0 0 0))))))))
def a20 : List (Nat × Nat) := [(89,14363565966393232312533354416167041014744414243706722521939975),(1950,285880502337891168054803043364482725808897699269001223),(430,296747327619937061743405725010907225047054),(1758,3320792267524134887431),(1801,42041014038300693235168083880070840347),(2554,389329885620511227721233075401170819858442),(3391,15129932330989136810974250218788584169245893184143201701000675570045526081),(777,8287378852314407361983167554834296197214052746092307925453441244029656326279933427722),(1776,410085395899509972819294589594311325044359002920812551),(3286,38387158345451961068019718),(912,6088421977725975967324745771728238163750682701),(1222,10773348923201055662084),(1199,76473745582597181935296518),(1903,585325552142841720897078638709846194004031),(3251,155351690758978701183582270),(2126,5731618221492445549520976886111251151901433919),(1166,1096891348146569626472441815117),(3177,76473487296655501494165642),(918,23112671027840477322958170237796912186964251836474),(1081,10367646683509425807392),(1412,64306272641437172973121833860764074036),(2783,174241521548868661676965726627500520636442),(849,631425892895601753749797814349),(1087,4594492560873092534757241369854617701544263818),(1160,777445991929662581824026918938),(2105,4908925023005189235307117355843722),(947,8397548992433962317060619300356126),(1054,91057290324949377725046644661833424926),(668,21696263009271137704430987882913653980664153554349915024531598),(667,631422568128241392084111704202),(3217,68958874895021524154733655268212744332),(982,5172596346946003488629196573491339),(3322,26255072394539779595246038056094130205),(1038,9330534881536010190219430933438540),(3314,26255072394534943227749669503464841220),(3265,38386973792437882444963871),(1789,91057270037588014026919685251875061902),(1975,653420573504045032583991555762680482693265),(1775,253189688319206714396602794562185947463702),(320,253183042422616704758753051709952818913306),(3279,1582206230284172607707980977381387),(1698,34397628509321449542479864546370600990),(2448,87398890881128989649435452055610294283),(369,151164577032844157774728244681832709355010854318350346),(1959,296750152330852522435773354853950977818629),(79,280426569713467913922765582139338229260292),(2639,694256119678101427595548229982776489754750),(2879,225446930977035694009912219909390239953335590438962629207092477958),(323,15129487441675514895776831286826745550554290062998884618607026657040646150),(361,92748983853371823341492607163966312160849277775802595930795643933603583036403571890572393155635247995398607293392020473559236614)]
noncomputable def s21 := ReplayFast.carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s20,ReplayFast.get4 s20 0) p20).1 a20 = true := by
  simp only [s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : ReplayFast.Good4 f s20) : ReplayFast.Good4 f s21 := ReplayFast.splice4 h ok20

def p21 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 45535760863135133 166989791064691502 171775458353165582 11331195374868618) (.w4 195133891439563598 335172356882236678 227089418989907199 242293001940444706)) (.seq (.w4 356530637687954134 349957833145129010 459437764994474550 52426876941304194) (.w4 393431650852077974 242279923360929194 365571748489274042 310679648556101934))) (.seq (.seq (.w4 218500270191871610 18230746909446958 197530161030700622 276735316468901174) (.w4 181590559220895386 172622602029173646 442985527912371042 264106616783311610)) (.seq (.w4 465348945547435422 50456071114530386 211121288315686 49189261941735426) (.w4 36813902175602034 197390359717686770 166432918495367834 91132907479442106)))) (.seq (.seq (.seq (.w4 173604788010290494 190915709548171738 193869946977980094 241724008745995958) (.w4 485197699072725866 355301850483036499 216953463457130970 264107415744228070)) (.seq (.w4 465348945502863670 634184180499998 49609966792933390 190911899795916158) (.w4 49519218600641054 186548805716608365 197673235142612326 86487526704883762))) (.seq (.seq (.w4 174026708425574942 184577798088892918 426894627062743870 365577280785680038) (.w4 86488669123982542 343475666615993150 19110746911609586 110134852196570097)) (.seq (.w4 19075691811244454 167694741393576850 433687331522163046 160797676530507342) (.seq (.w4 132791646510191438 174872370276406662 433651431232185890 132976549126147130) (.w4 381303381849748625 171636537705049830 49609984018415622 393298086292260215)))))) (.seq (.seq (.seq (.seq (.w4 3038747406183126 171634635029947866 41883853254623642 346851273468903938) (.w4 433685141117930926 445132298406932842 83390490305967413 226943540147070694)) (.seq (.w4 150111156900836830 432817589101464790 83670999179528910 170651074538835166) (.w4 82543942539130334 398367264302895934 279017377152306382 46234186938130410))) (.seq (.seq (.w4 3320278155461094 171491573931377158 136729087820237178 231165913936628050) (.w4 197390089207618402 228069435861051870 479284061688501090 172762192798750914)) (.seq (.w4 234120185737582846 216812223506225658 197530272598529150 272970840614965194) (.seq (.w4 216856092247134966 467324854214669389 417639774794093554 30756452095039782) (.w4 16971771918593631 49048528667869202 367859750789911314 91693164557447561))))) (.seq (.seq (.seq (.w4 144620930235610590 197388946809229770 100289704790657378 104078394315574046) (.w4 192746022720965166 41452733010220534 353322939999126698 182891310660388194)) (.seq (.w4 132369648850251358 226522195409964734 200626600539263834 435621764368106346) (.w4 42016177000616422 132797045495369238 86769959572151886 110556210023303862))) (.seq (.seq (.w4 132835811721937430 44406558190278021 128009651397530446 83671016032767814) (.w4 99022693748247314 466761903958592406 86769959575558398 91694405809015478)) (.seq (.w4 200622224016872526 291829736347907550 84233940267109798 123782501630545450) (.seq (.w4 173882522105744706 221322702489752390 6546129674240002 141939798147274218) (.w4 449167952978187106 84515406655984206 100137783221881178 197811219387058942))))))) (.seq (.seq (.seq (.seq (.seq (.w4 466761908452132010 91693121673174606 367828672348488550 96478922084388162) (.w4 18794577380971598 170649502683960306 422855195128215006 171770622092706266)) (.seq (.w4 177404784891763198 267476375076283270 127442427974456038 83389515337896234) (.w4 375561447378067926 197530891193225486 174591522331370130 272965579204009410))) (.seq (.seq (.w4 86771587416791534 17207807324392506 403707175432028170 227197811925002966) (.w4 80867981947278166 147852108390249475 175997570151952450 234551117194800298)) (.seq (.w4 174452447350954510 167834864534362630 96201607955723742 234544240585938042) (.seq (.w4 150101614760369862 83390073682333686 174451270204991826 160797702359430426) (.w4 41905865299759579 473661953556164597 473702008456024170 143908645655617417))))) (.seq (.seq (.seq (.w4 102108159583521090 147848805705004182 167869116902609570 237501768160578181) (.w4 439742952199499930 83391353543397530 272963474758895946 478303507612635998)) (.seq (.w4 292811863041153543 142649537261273214 175996779800236898 115901893786808994) (.w4 83954496834580526 94789612631689546 270440503902542202 103236185584636670))) (.seq (.seq (.w4 237501673594886866 237783238850189566 343484316705168022 19779155480219750) (.w4 485196968773363546 177125171092557899 229479464910892931 136877294554782326)) (.seq (.w4 83391984965978774 146723227643349330 147427031011499526 343484316739902046) (.seq (.w4 354447968034820198 333761545891381811 229475075454995078 2899086898076014) (.w4 2925708128224426 149398004454985685 229057183801482294 100137293636376946)))))) (.seq (.seq (.seq (.seq (.w4 149712550595203230 406534166047697705 314351861892225086 36816883088173686) (.w4 192182656187695342 218078049185899918 74381259837347898 185000702210254223)) (.seq (.w4 49057337825629586 422856501095798838 388793399877901114 338262555425321646) (.w4 419471384822615242 218078057685650566 83248769575753790 83811736371530910))) (.seq (.seq (.w4 175858159823433718 108160197239354846 129130496421334218 318000982930960018) (.w4 175434495697291754 115899862211433286 442272928228118754 113648887195439962)) (.seq (.w4 200493735642335570 112629817294133314 115056197707575738 115900790181925090) (.seq (.w4 177410373805090282 230748322858213330 154463712137120066 83954715887218970) (.w4 218501069254887758 71864608208350 191338416151010834 218078049075270982))))) (.seq (.seq (.seq (.w4 259460329731593098 286617308947745854 83394003730501878 442272271015020862) (.w4 83811736410198874 485199159228444662 459859999199629539 89303586819091562)) (.seq (.w4 316451543356478202 74389398525651574 194428842378081542 193313925013505066) (.w4 152072699656607274 286619812971615154 152779754575308590 270433743424654398))) (.seq (.seq (.w4 113648062397748090 83811736410197214 478301725385628062 341503834227677246) (.w4 200493735726625050 394110575030769730 222353032557326 342915619973043302)) (.seq (.w4 173741715788862526 36805071600814138 87901546136016098 49049284675177694) (.seq (.w4 406522792767457618 189368078223486966 174022838535661262 435939084110469174) (.w4 230744431727417986 359977978964292058 0 0))))))))
def a21 : List (Nat × Nat) := [(2879,1846861259970155626925882725442717962592437419373384406003161650806790),(2381,410085578754486562722483395745536887360894828139487238),(934,18816827512191373025467),(941,3359419564031014193230071362536697048493765510268291973185),(944,8929206029106682372267),(2407,10507021085972104995513792968597509),(349,97020097377645336105050141),(128,1282536711149145485557796954141),(3162,2743321091634543675544536829277587189531754550),(1010,329433378919432916347006583535337622061196),(3405,1332096630917259010883787808910),(691,71617067195454329644075291382404710539),(1540,18819063909715685156793506933789348602489621512205),(2613,794776245711384608020138901511),(739,40213305229506738790914432604633661579),(133,10345920446207307881070991262672912539160149261830983585595396),(118,85406022373781902667817705410197012487),(616,25913138893418643644792230743294518829962146456932641027506181),(2868,1717285341412379702559397239784964790526525450),(1237,16898271533691347501259),(3328,5152046513880493276745911859781637),(1142,190836766273674518383723792219429386395982966881918981),(297,2914878322362846158853),(3365,68795378423393834537534011258568818718),(1192,347130056003624193691419596284074814193694),(1665,37910553519946394781469327808346733761710746959889),(3040,691537848447006162234884161538345389473949),(140,2854839788556304615773958308113431014603497489),(605,11034158247295438910592673542881304),(20,316950431830011653604094648327),(1063,8377261631978286954580915606782096),(2888,18963829438351825018942),(2426,103678890804095997849687606676027175776791465308336992782622490656),(2557,258734406693253838447095917068974582673571189123007633768991560336516187942516636711773274129)]
noncomputable def s22 := ReplayFast.carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s21,ReplayFast.get4 s21 0) p21).1 a21 = true := by
  simp only [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : ReplayFast.Good4 f s21) : ReplayFast.Good4 f s22 := ReplayFast.splice4 h ok21

def p22 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 218368809983092725 485197711801652118 321526524150065143 321564783529232858) (.w4 299881842917315521 288167182313665721 432000805242088522 83389511044637858)) (.seq (.w4 107456343054813522 141795727794310122 230745780282005562 478307935698753958) (.w4 485197862125901886 31039847083186599 176421105498269686 398218486774147063))) (.seq (.seq (.w4 83670986292663878 67345355851893978 218078405590320298 218501069055924282) (.w4 42060131706803082 288167182313665721 432000805242088522 84515411127766950)) (.seq (.w4 115619392257329474 30193978935807194 218077065468773546 230745780282005562) (.seq (.w4 478301738270527786 485197862122494014 186548462261283363 83212323557021750) (.w4 110840842032974146 200492133673540042 485199532743006274 30189142763547171))))) (.seq (.seq (.seq (.w4 185704054509181351 83389501278624166 232290607124525046 232337216017207230) (.w4 84516398763287473 238904444214774098 86207270482318126 83392564961682906)) (.seq (.w4 321518299088359122 172759594358216758 200483934851238362 404237326230689858) (.w4 182190028228730226 86210505875464022 83389541304700838 185707189769014502))) (.seq (.seq (.w4 200623997759461430 352288620875638 110843955853461278 218501068996417994) (.w4 182290677846971274 30193957416940742 175992674029739862 84517163296822854)) (.seq (.w4 83397654251900134 172900331706715350 154466482416726006 200481834412999530) (.seq (.w4 189471919000459330 187221604967842650 417368156597067698 57774162795768990) (.w4 170789016065354274 329969733934196650 115618400119623854 270433747719752922)))))) (.seq (.seq (.seq (.seq (.w4 141800310386004826 170646912768612766 27374217097582150 432005894651183114) (.w4 30755855148584014 218501068891691062 182291068688995210 30193957416940742)) (.seq (.w4 379499082191544150 350376880115356730 83391546859136162 107176903892601170) (.w4 321518299088489454 431999843112256266 172757975149382734 174311632311227970))) (.seq (.seq (.w4 230743439560610610 30752423397233546 187783709090322486 185809569897972570) (.w4 29239113174418238 153760407025168781 174311632323289770 136731290255078878)) (.seq (.w4 343335985673875350 115620427668857778 218501068930092006 176421732522728966) (.seq (.w4 88739313731965742 259037415894922718 141796290213253490 350372860245085159) (.w4 83670981695311066 153768988617814414 88739700234459570 270433751998205886))))) (.seq (.seq (.seq (.w4 238909173056213850 42011031624160046 42060131749004138 299842153125319837) (.w4 42051979737112907 35115079452011709 478297627677764254 316029683241092427)) (.seq (.w4 251435250754620026 83248769278877738 251465282230489514 231587220134628717) (.w4 354453129454262714 189609168541385254 175010024265949594 103799204161852210))) (.seq (.seq (.w4 23022354170057982 274373173572600802 349528701522488734 218501880777610822) (.w4 188947003927500858 187960668926584666 55099807048340706 234298031612045982)) (.seq (.w4 177402093459543305 234272326365417702 493231918622858 10485271447535622) (.seq (.w4 175577058331132198 188673199762511938 188521776237582642 354453130468463838) (.w4 240594237934900246 178246737088292258 21603232541775066 321234384643366982))))))) (.seq (.seq (.seq (.seq (.seq (.w4 119701002796209378 200487589641136798 188673199762511938 383911490922682674) (.w4 173741729056363785 354029797207905202 478302115881099478 236375838337341638)) (.seq (.w4 55110501562919062 19212447627941946 123510397299823678 231731342058130794) (.w4 120121986862091638 7438709489076578 120966179947480145 173744387299808522))) (.seq (.seq (.w4 188236740738220242 121252418097452290 11511025679403330 125049066011563269) (.w4 11473758528146870 436502884484322526 83811736371530270 84516149667760498)) (.seq (.w4 39618683186645342 365572848211012394 218215157533973018 230753709055873902) (.seq (.w4 444811648998118638 83248769216090886 188665271263768566 92162677611895090) (.w4 352306854839522525 188242131075666246 188132179777619198 277336425895758649))))) (.seq (.seq (.seq (.w4 159254765372379462 176841174793920210 96770343159966030 114919037907056066) (.w4 90712653715540802 172757855008000890 91131099429669354 485195899256769758)) (.seq (.w4 223141145740610663 9649239249200698 774096996736842 55807059524006730) (.w4 175012832782124538 218219250729431534 189083326173090594 180919198921071810))) (.seq (.seq (.w4 188804647231884390 188673199790167618 111725188493154718 231305861110107157) (.w4 90812023089207738 339959084766270082 188237737323072390 183739691015805194)) (.seq (.w4 108722447875610907 85651975232752326 115629408121063746 189650665685322970) (.seq (.w4 241301779140776262 230886891354919714 106897194284947866 478302115956857474) (.w4 183738097691333874 241344415215982890 108730084331823101 140952840300989126)))))) (.seq (.seq (.seq (.seq (.w4 84526075325909854 116181350073043290 114774954472049890 117169231288670922) (.w4 231309099630926238 88742272919607738 226944957822080246 485199408320942926)) (.seq (.w4 124063504217315739 109143079814632710 83811714866940226 117169218458038262) (.w4 200483814405642670 226946117193504834 423139032534201822 70379532912386))) (.seq (.seq (.w4 74421606383945802 104501912393943557 914795987798586 298306019654436602) (.w4 359661882245589914 85084562775935026 83952456656949626 403014981385652542)) (.seq (.w4 200485197599544902 188673199762511938 185704277849086258 188945599473845810) (.seq (.w4 226707716479199066 70375569304241 62278359437870846 220894233383218578) (.w4 235244462430553766 171780469423310330 93523098944115566 250446447449935358))))) (.seq (.seq (.seq (.w4 339954008129082190 240312029567585098 170652195496467122 485195121861921230) (.w4 150946086945983147 153762696493443407 159533229853839794 419930800324682930)) (.seq (.w4 385414952816816525 485194172644141782 222021636743008691 398228897593112014) (.seq (.w4 218501073366487794 278738844221093327 224588515188742382 318847632940672377) (.w4 189512668174681718 168116043174581502 170650864153989806 218501073366623950)))) (.seq (.seq (.w4 56226226476487922 177440202322544378 58204201023908477 478303017982297966) (.w4 240320206079493626 146440296956497954 88632575142861442 171350479907523197)) (.seq (.w4 62385730553846138 353593975703298 62382217067172070 94545761532839586) (.seq (.w4 22593750672683673 218360868295353898 66224458613241114 300793279022958482) (.w4 179946362995280750 3143024317526 0 0))))))))
def a22 : List (Nat × Nat) := [(2284,4795234654367267675577751813310943302371033134),(2557,9939370819718480133480851727850924055683199277673542151589494133832810513),(1641,72542928649165956991819817),(218,72542928649218734019846193),(1650,4888642608867807351810988069494918),(787,7849889275650856014700443828625542),(1294,623982232437249024275931209777),(209,60452711222327832348074025),(207,60452711222380609376100401),(2218,76171071446368702015307853),(761,40047780601105560141660624191610822733),(2130,60452637417376721888878641),(298,7379472340983873019953),(338,28320006485047953357021916052657061372706198790182),(670,72447875215543707201980011962621304884),(1786,64306455220274502361334685499619999926),(850,131781363789054636553568308),(136,60452636984976179462381593),(1335,72447570937309691091180182209105920044),(1336,39280164902651203948724800840906468294671737389087),(1131,566359417783762698416200096891734445394642818321751414050615848773360621508813624689187405854),(269,128155324389124331669938345),(1638,38052863493631688913338143163160035358),(528,13909421545661659717664),(1610,337598160625940744597720599943039378882592),(425,2274850253599300140451788023830937910043033607),(2413,2170458015767001590992382640513031),(682,6769772550331852416176070308525816444761522057289940641628214752612625379014092226576),(2643,83750937663207308326091993845310488745),(2983,735052452896021329345693576921837573439565),(1132,1332178838168046088520500691028),(3443,19084032299382740705851383766305182556036178507686207476301840),(1595,156339606570747568259891952599269519526320419189923210414535081994),(1260,702385511946701167930663904558829248512044),(475,61147084269009950905466479735959298120),(629,23805307897043776085982065772835906791505224886972642940207194),(893,123319621038600523277869201),(75,695790006647220627081632784416),(671,871548477969045275582340374560),(2442,490045158554192306958830617780320842358790),(484,911162559226249510770317205581),(731,20791244582894942835305726007804562437017263559375561423028240)]
noncomputable def s23 := ReplayFast.carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s22,ReplayFast.get4 s22 0) p22).1 a22 = true := by
  simp only [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : ReplayFast.Good4 f s22) : ReplayFast.Good4 f s23 := ReplayFast.splice4 h ok22

def p23 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 197530899715658881 174311632553187382 431996278237891418 485205923818706498) (.w4 180228155894696815 227088409598563002 157421535999766094 343333524589709650)) (.seq (.w4 270429658786369722 83391139116164274 218501069254887742 453927387721044826) (.w4 102963274793554618 174311632553187382 485199159228575966 451700767955530343))) (.seq (.seq (.w4 200495148811628458 136872526994413634 137573435418153398 84235787052452170) (.w4 290980831732009302 292950792348964246 382177866266521166 175148837359650094)) (.seq (.w4 922359649080090 418491543936250470 478303018020449270 20060445932458758) (.w4 83811736416881886 173895153497998746 84517459839616254 270433202458003806)))) (.seq (.seq (.seq (.w4 391045234035077342 218227440822584550 174314243478203178 485197776265750678) (.w4 191487159257173459 164600745614316762 136877294234306898 200493735641811266)) (.seq (.w4 452450647752382530 457614598717904125 187084488324749370 300831529058905766) (.w4 277609998232269370 172058509707248578 238914614781877190 429324928991571578))) (.seq (.seq (.w4 177265530428399434 109144518867751802 150669959283937302 391047364253518178) (.w4 218227440822584550 176005662006379422 83248769257777962 218501069039415286)) (.seq (.w4 337468119765029722 177119905103022225 224416222367527526 174314243735490002) (.seq (.w4 365570979844788998 173886538146453570 218227440822191358 223996482844994346) (.w4 478303018020450974 452265954757284782 440171091480745498 452269098457347550)))))) (.seq (.seq (.seq (.seq (.w4 388792682848129966 451139651013162462 195138354010330098 48211302263891318) (.w4 224968920392860018 218084822486823526 177264177472937478 83953032205641878)) (.seq (.w4 1624599699327310 176005661739651918 79460225926633030 478296506888029594) (.w4 388793971354567934 330809493660874206 48211302263891318 308299506355083486))) (.seq (.seq (.w4 224412782099239690 281834721392661394 124487636562281982 440166985352426142) (.w4 175993601471489566 6968492162352514 49893645449232418 52565694586225414)) (.seq (.w4 388801276699805858 12316070050869986 492600538103950 63263435898552326) (.seq (.w4 285776496037791486 236516519834891042 218220130909624906 174027223920227610) (.w4 157426037068075782 84517459597920594 461976928404572510 200485905857577262))))) (.seq (.seq (.seq (.w4 307976028111706178 389642828656224534 220044710425992382 478303013725476978) (.w4 7958336369268294 22847485638672794 33606334575739834 33567362019820481)) (.seq (.w4 370175804332118842 218359532831844630 247921861462894471 356004902131801930) (.w4 218360872733184858 281802501456472214 356004262551946102 23434306146741930))) (.seq (.seq (.w4 67908043598266566 34411920080568730 645252273217750 344324351992201230) (.w4 62981956685858034 422152724425814294 57352092108402482 237223827985339246)) (.seq (.w4 387527484077840974 458319772158864086 55100455474890962 4996947518621082) (.seq (.w4 218360872733180154 171353211641476378 83391139046691758 461976928404572478) (.w4 200485905857577262 386078384891828290 32622576771339162 186553225620690117))))))) (.seq (.seq (.seq (.seq (.seq (.w4 442141416317719710 218501069014900230 168678227767703006 174312341231443966) (.w4 83954286359155270 218501069254887758 290980689731761630 452408664418227738)) (.seq (.w4 115903977123950698 442140003148433746 218501069014900230 377963625975756254) (.w4 442139702696160306 84657771968798214 431996269647695686 485197711841236546))) (.seq (.seq (.w4 168678799860871447 290980466410102918 318423487474374038 238347408672502330) (.w4 270433739344781742 83954934876148570 159530364847065422 159108328425720130)) (.seq (.w4 200493735642859874 485199468492429378 192047317481329127 174311632553186874) (.seq (.w4 189760334644320890 360926200339441154 239894374419473242 270441680471267962) (.w4 159528526600934234 84517717295434050 218501069254887774 189754240085727590))))) (.seq (.seq (.seq (.w4 238484585731139074 231593624077801898 478309847028273638 158404220161957382) (.w4 84517459597396290 218501069254887774 170937341665064414 33852668234106158)) (.seq (.w4 33574492034634522 220333963608265530 218074630302795386 200626643530618938) (.w4 237361004852353090 293513904541373262 238494455484192030 127721854232638746))) (.seq (.seq (.w4 200493735642335570 303337248683661378 174310361215611446 158450034619258434) (.w4 193307774658221413 418624941340431706 174311632553187382 89300644503924347)) (.seq (.w4 184553695866466874 190919660923335190 478303009583338922 102249322358054406) (.seq (.w4 200634473130690898 382222641104229954 158123561282900001 442000863645995486) (.w4 174311632553192046 145597954746683182 200634473130690898 382222641104229954)))))) (.seq (.seq (.seq (.seq (.w4 168679856514209097 239894374419473242 174311632553187962 159528500781977134) (.w4 84517717295434050 218501069254887774 129273019273426398 42019428288369978)) (.seq (.w4 326306848368431530 418635322310075878 22869887115924234 218078057863653466) (.w4 84657772146923582 431996278237892694 172339722614543942 30198204031808990))) (.seq (.seq (.w4 178350504622363434 478297636445429930 200493735642335570 294261710839683138) (.w4 238631426097353129 200493735643123502 357374950948935746 174309304417455554)) (.seq (.w4 293240418036979766 83673756301342242 218501069254887750 318291631173383646) (.seq (.w4 487591065161898626 418630941345386902 83401558499987542 83954204731705662) (.w4 172902123027761486 172339718472925834 365576717757387530 1527735103067718))))) (.seq (.seq (.seq (.w4 128743545342072249 193027364574010605 42014068201165786 218501069298014262) (.w4 193352931690225158 193590220210247005 484355344168457182 130397219474150515)) (.seq (.w4 193310218414265458 30199334566166570 172334079127655182 219622497960926398) (.w4 219903968585259118 391040105962476386 175293848220402930 218084341317835954))) (.seq (.seq (.w4 365570979844790334 200634473131478830 6544325624272450 34270284956369118) (.w4 175712955448362354 1907199775807686 55520954212352150 353604638152917930)) (.seq (.w4 385833514396092638 62842172986955834 25593845567796506 355863438801576521) (.seq (.w4 53984915232196794 177119905122289378 174028563901257794 49047253063504762) (.w4 40752901506041594 58164350 0 0))))))))
def a23 : List (Nat × Nat) := [(731,326709956016977163711546214027897916850192),(3213,23204115263476387063515657606579410121015253385232),(3214,299482880721764221324451441409854928175148),(2137,699660427428277031018807442074061792354348),(3239,520005625292485107385194352503048710242310),(1591,23204148725483220600920384117738214939167222513680),(1680,338942507677350422856376349489515836407833),(62,699641816613545194127553428863590513180697),(231,1675407239156768845),(2999,539792637104709467314076352552),(1018,12706380456095556113185034715600621132331431739319153932763213),(2564,1386569013742411255087878225964),(1125,2832533601498379568734643493546551023352791056),(2090,3488990442603245445187881589374992),(1695,1557201814451810642413337697072004534775477065213653925932),(880,89727940629744802771696787669972893750),(3464,5132066196709482491656666541539405),(914,60453264665237969577771066),(1308,33400504569529972251051941251292315664),(181,1739019000323649954823284205534881730164579569209883790540316145164294),(1258,47134855224498539089350112296008936947458412453894),(443,683387635040201424921828696068)]
noncomputable def s24 := ReplayFast.carry4 6 s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s23,ReplayFast.get4 s23 0) p23).1 a23 = true := by
  simp only [s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : ReplayFast.Good4 f s23) : ReplayFast.Good4 f s24 := ReplayFast.splice4 h ok23

def p24 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 177118908689888785 218360872733577986 94517208744657118 380167921475585786) (.w4 173319288539514186 358262143682817342 177264177513965114 8944074180734142)) (.seq (.w4 33004626794185714 79879315798818834 218225250399354890 295735156563323802) (.w4 94515731077071574 8796095215372026 10639778760563266 194682349697172026))) (.seq (.seq (.w4 478303009408359034 200342780622050707 484353922545292442 270441680543232274) (.w4 83811736382542682 485199159228444662 927556337309123 348688030348943078)) (.seq (.w4 191338686776805866 197671770437784714 173741853389690306 174311632553187382) (.w4 164596029614655810 84517459597920594 218501069254887774 46704468823577474)))) (.seq (.seq (.seq (.w4 290979488472302761 31181953660193258 478303009430908894 191345433934213087) (.w4 218078770670277770 344742590720750874 238494455334376782 48207866530567606)) (.seq (.w4 44826249579267374 174033507446231886 157418417649685422 200634473130690898) (.w4 353609749366904386 385833514396092638 485207087917111354 40463271582008623))) (.seq (.seq (.w4 9645923212146194 94517208857516230 49048932460737314 218220143632646366) (.w4 461976035094501438 236514702876541230 920498473636610 198940344948560894)) (.seq (.w4 191334696719157738 71294028493689994 343342535533987642 173882539146543118) (.seq (.w4 385423577006150538 234967982484299706 218074686401085690 270441680524482618) (.w4 157418417790587738 84517459597920594 461976928404572510 200485905857577262)))))) (.seq (.seq (.seq (.seq (.w4 236559340673243202 460566315034026197 71865598804242 20055416790915650) (.w4 133076174441386874 191338686529473002 478303009411503242 187536283409749131)) (.seq (.w4 484354171649594942 478302283550235258 83811736410197214 485199159228444662) (.w4 106893702605477431 106658638802652118 157420028576469357 84517459597920594))) (.seq (.seq (.w4 485199816395000158 194854306240434543 270440718392430958 431996261057499994) (.w4 484355344200439362 361744165344589082 185990451521589946 83391830641422746)) (.seq (.w4 218501069254887742 485199816395135610 145318541427782043 160938147746613938) (.seq (.w4 200204985083832362 484361700723070102 238486995013415186 164597812200420634) (.w4 159528500781977642 200493735641811266 143311607662843970 153769009904687550))))) (.seq (.seq (.seq (.w4 487168217136173610 89301920059032806 199079067996854914 218078766371247234) (.w4 83954935020074266 84374703537195342 83248769257776306 218501069039415286)) (.seq (.w4 192286376709788506 258465744006755278 357267120139219518 177267119566295738) (.w4 150662039015592518 330527353747736930 431996261057498930 485197810625484354))) (.seq (.seq (.w4 89301997523997239 191479003111167382 83953448912622134 218501069254887758) (.w4 303363844969575902 185425422779624498 58343323390907958 392589115758154610)) (.seq (.w4 174308600253842942 175443875884636214 200634473131478830 175713638485661250) (.seq (.w4 422051350434617542 174315527925600061 200493735643123502 248579237453174850) (.w4 129273152308479150 158406878762439810 218501069055668698 189050466744605314))))))) (.seq (.seq (.seq (.seq (.seq (.w4 449450951371103678 150949737432158906 227087945881295070 158412926304465166) (.w4 174311632310830590 157418417971467182 200634473130690898 44830196676761154)) (.seq (.w4 128991883597559262 238485294398904958 217791918358997010 44825304691839754) (.w4 380210212661298474 174586497334707374 58348833672988386 281827123514381070))) (.seq (.seq (.w4 8947621949550298 492591946860766 223140982203549218 412583932579222402) (.w4 72130331885505150 14286373397530590 218072770424930526 171362488722331706)) (.seq (.w4 175429891277657006 37366922032386882 84657772146930506 218501069039415286) (.seq (.w4 176004093040637406 478309842971464558 442036073614089734 299287449482625761) (.w4 299325318410089166 172654981619712737 58231911845933909 187116334230744741))))) (.seq (.seq (.seq (.w4 334048101727547958 159529273877141558 83248769257776306 84374703537202718) (.w4 270433751998214134 277619502903137114 441858073105865058 455920869682382334)) (.seq (.w4 71294651140081554 493231922153274 62981956946558982 175993601474233642) (.w4 457613280103052066 218360868594461482 177264095868558854 36663264781865850))) (.seq (.seq (.w4 83391383859823654 84374703537195326 79447852109082614 218215157535552226) (.w4 485199159228576018 389631811826395947 363467446673152222 218220130907528070)) (.seq (.w4 83953449049994522 223145406370613582 364159082244548418 436082102226584158) (.seq (.w4 218501073309867526 322506029062927838 183175675979568562 229202113410699830) (.w4 200059987228569706 46520536753576914 211121589257530 237223827971972774)))))) (.seq (.seq (.seq (.seq (.w4 235385371331074642 57352092108402482 441997947232916334 56649263998905094) (.w4 4996947535267358 83953809565614082 200632446230399310 200495148811753526)) (.seq (.w4 177264186152392770 37652571700925306 485206589369943058 75934706187012455) (.w4 387532449198189878 55100674526742738 220326430011883522 177265530428528750))) (.seq (.seq (.w4 220085426672440186 218227148773594677 485197810673850430 106331856423006655) (.w4 190916439639656906 188805222760125866 218078766360499326 117310126765356314)) (.seq (.w4 188212419496061130 89168410987531334 153514099397400119 187820017391310146) (.seq (.w4 189055856663008210 115766808515911102 432981427771216242 331514440455492018) (.w4 21464062717145534 46519119557230958 79026520352691022 58203118551249122))))) (.seq (.seq (.seq (.w4 428339917031540846 6978327930023222 457891022541751690 63826677983687394) (.w4 494163951683146 62981956626874374 57352349806429946 218360872733184878)) (.seq (.w4 173464364071591430 216531766252602414 233835639916665370 234122041165152558) (.w4 461971924444190830 231127891976323642 485197084674556982 39200624018755767))) (.seq (.seq (.w4 173744151004907634 289711802826560946 231309133887119058 227121012553095478) (.w4 176279474800891313 280845160661191750 435243896283663578 145175604975309074)) (.seq (.w4 150521314429308286 133070557414886658 179940165496801770 184723655215224346) (.seq (.w4 197530899805050254 174311632553187382 177792661677085578 191238794129902866) (.w4 8133842506921 0 0 0))))))))
def a24 : List (Nat × Nat) := [(2446,3568293477440225272811303683383318996228169734),(1380,1116992771199705142),(2984,4794988284283627103438125630019795787765522481),(3282,2596462902308745954003350205169689),(1314,71451035306252262280967270835622838302),(757,163213877883942608750084265),(1115,7849918989537636437127394269667440),(383,9187406400194106966093),(299,940872817863870268763596660765),(3140,282587978350669),(1226,742796667409426589647404040203),(601,2596462902308745954003350204915718),(1563,21270224095716873964745228287882821639),(2610,39280544067046486729531780139411280357164589580304),(1421,321786216997254348856437372432725025923353946987233296),(1090,1228112992716751888573604896913),(407,2596462902308745967520197206614041),(1069,11155941849296629051387980532801705),(1403,3020739012472990694189585418553570404512060838623797634916616195083585982635064660262784392740880),(1358,39280544067046486749833998295881822562723312156688),(1893,45309372140486889254023129471576579197434289635368)]
noncomputable def s25 := ReplayFast.carry4 6 s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s24,ReplayFast.get4 s24 0) p24).1 a24 = true := by
  simp only [s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : ReplayFast.Good4 f s24) : ReplayFast.Good4 f s25 := ReplayFast.splice4 h ok24

def p25 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 367401048312845717 157136938490209026 446362157863471434 238766468563671094) (.w4 485195212111157894 179101276722728859 83389558259920494 153759951871741846)) (.seq (.w4 452262639822510434 270433751998208054 452299834330780506 83391546874470581) (.w4 117730441727510858 194293598270854282 270433739070976566 288129555467539290))) (.seq (.seq (.w4 83400175448166258 287742594714765642 287787786436811394 145034858944078681) (.w4 357269091793832274 270431664605180302 485197638845799042 279300536037314975)) (.seq (.w4 158123410820501942 190071125682752810 178531347459937442 155064183009644854) (.w4 159534466626693161 494028376082550978 280850563885894726 119841718821526322)))) (.seq (.seq (.seq (.w4 106894728835960022 117728556211179206 192745683459577334 179657436339049862) (.w4 478303009411371318 174311632311227970 145282301579039662 268466953294385702)) (.seq (.w4 239929558563885754 239892995383170261 88179864242690310 117769371518831890) (.w4 179232453557423117 106614369566299078 179239527368955282 240035064435782938))) (.seq (.seq (.w4 159671480266852890 159716672253528394 375141635804440445 238484546824901798) (.w4 83392281419395298 83673236598362282 145607528601040066 485201688917510482)) (.seq (.w4 106893698067243383 187397817819272206 475202682891608438 240175801924007366) (.seq (.w4 175997639145100782 255792800115176926 175294569774909358 62006492407076962) (.w4 58345943393698990 428347136885336870 73114132607338386 63123200928581634)))))) (.seq (.seq (.seq (.seq (.w4 65937688732567722 633531325286202 492591946727430 55381883198965294) (.w4 57362542035142186 235243014740580462 84660744141609498 173460103335838758)) (.seq (.w4 218220130756670282 175434688905812030 451703000102961722 218501069298014262) (.w4 183148442655989254 239751892888784830 39448999107565622 351110147243573942))) (.seq (.seq (.w4 130255202213898065 130538489610282039 108411154093904454 240173959325617102) (.w4 311916784931510906 388083626294583882 96476113237509346 174177101097276542)) (.seq (.w4 136729079259671602 113367528110360898 235105421087807846 322085054501034490) (.seq (.w4 305899053518490130 90990318960448242 358109092880527946 106331147525759646) (.w4 190916164836461470 218078057690895542 218501069298014266 453013597704753934))))) (.seq (.seq (.seq (.w4 315891037370389769 130537952613444534 446362355518214986 72737641011254) (.w4 218220139555656114 485197810673850910 278029706509725899 228632544652495546)) (.seq (.w4 99857674091573450 83670981673552218 90989558707980834 200626527460599266) (.w4 91306140742785090 153759951693362493 120802585718103558 229476716401602614))) (.seq (.seq (.w4 479576613462020418 143767048891999410 83389523906202958 109849056478170270) (.w4 186694108842757070 86204406794622202 173182798990088246 368912568840821378)) (.seq (.w4 271003827342740534 191055115515666058 270433739102557370 83954621341438810) (.seq (.w4 218501069254887758 147292352695875038 456598169815158714 75367126257314762) (.w4 169946300362593186 189649067817513766 188249943756843314 218360872633178590))))))) (.seq (.seq (.seq (.seq (.seq (.w4 99999270598030618 140670106919569858 183738522759792978 229198003142334518) (.w4 84093219964530682 270433751998214134 140717111105360730 133774674323377509)) (.seq (.w4 114926708544703486 266349989890297030 439739026371320178 18517552192237562) (.w4 90292747599156246 187827902860825702 141655475671340190 136871607927378210))) (.seq (.seq (.w4 115901417051458934 83952456650525214 431996278237235542 218501069055660058) (.w4 176419752542805510 485206314679604026 355304693844707671 10344212124216258)) (.seq (.w4 71453224403166 8388554760848362 172197743711159534 434255839140978890) (.w4 123645311831446498 173042035596791270 229479555129478502 175995585927253126)))) (.seq (.seq (.seq (.w4 200487216007158174 173182717385709634 178248004159998926 83953809592621110) (.w4 121248677044488526 84374703508754630 83248769257776306 281796248232465242)) (.seq (.w4 7811246597151222 429755902959091742 448465433352667374 36665803037281010) (.w4 179101706094449590 106893612233863382 338129256906691358 231174838901215322))) (.seq (.seq (.w4 330526602458375710 136871805299919446 102248381699526006 83389541056318622) (.w4 83248799272864082 478303013924702542 174311632311227970 238909173056475918)) (.seq (.w4 130257976558031826 121295337693057994 449316163681979753 432139202094242170) (.seq (.w4 143776965956800314 83389523906202958 112956469611793566 121257967060192306) (.w4 177967993700421238 238763715405222866 270433739087884874 176464433089549146)))))) (.seq (.seq (.seq (.seq (.w4 43992695237322185 441714964682445578 39899853643262078 179369939683967466) (.w4 229479469536053022 139273048759675978 270433747731420042 478301836923704078)) (.seq (.w4 413563777655706354 178528856281387866 52253043698897866 52861476330869602) (.w4 60587503937323118 180229199447263406 174310047534747266 218078177950110478))) (.seq (.seq (.w4 12034616515954522 177541482272817495 65209710152453014 256367274650704114) (.w4 351863085402282 180216043960469606 12037043291237078 43993532818990514)) (.seq (.w4 378515495751455678 385133611033500018 136875975896799862 83390430129754274) (.seq (.w4 139273014444755282 233983249352701246 413559753186810366 218220143790593606) (.w4 171634686618179646 238766588737164278 218087334820256390 76216871891088862))))) (.seq (.seq (.seq (.w4 35536222289210306 33989587357729770 21182037867696922 287187251167428610) (.w4 180356326164071318 179093708986583858 114923126600831978 456069857974619334)) (.seq (.w4 218227999414887246 179797379248625726 115899862211433434 200493735642335570) (.w4 175999271193352258 270440568027025730 178258625615696730 475953808348484562))) (.seq (.seq (.w4 171911407081690037 328593519061047350 429747420437488865 444102562766855502) (.w4 318010273047841990 164596029704573710 330524549133699806 109991091155963698)) (.seq (.w4 36106160283660558 93111229823652834 171777391027489098 179656723454439530) (.seq (.w4 83248769333409050 485199159228444662 179377984287836895 376087027826754722) (.w4 429790219747787370 0 0 0))))))))
def a25 : List (Nat × Nat) := [(2044,23386802969505042754474440454144205569867285381259),(142,316951037879485590088299585561),(3209,83750816461511174520316248609889648717),(1703,7711441645930281140240),(2494,52178324394623800022805175130013351947),(2317,39099629489410104317450528735080780970837001977872),(1886,6110749953324088977641096738963220801753686144),(1705,70453160996547520093916965901410041872),(3218,2297249011419544431815103396583480142042824720),(648,2509115621868877087034023271845388192894787628),(3407,298121751254050756608604379225117728792653),(1030,154914060319802076511751325215796427399887756760285224),(2461,7849849655827201351954898007335057),(1253,18270788923661628507126559377031745573032600862736),(3042,168383259186410362200079565734716417960210070545498119),(2938,149673845931499622582090799564462693278717399494131728),(3381,10948491557655133128447479965227415785658697777377845486796816),(2334,89727210363948754972204042023149494288),(695,734740831048260127759146482881496051650652625159229736115738807361552),(296,5664721435067428115413426897749168830510702608),(3053,5765179569340726012989954689768981458732703769)]
noncomputable def s26 := ReplayFast.carry4 6 s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s25,ReplayFast.get4 s25 0) p25).1 a25 = true := by
  simp only [s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : ReplayFast.Good4 f s25) : ReplayFast.Good4 f s26 := ReplayFast.splice4 h ok25

def p26 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.w4 177550587604960625 36109192455457686 179797452267794606 83530252783655554) (.seq (.w4 436082102062093074 478301836953202958 83248769257776306 83811736416883546) (.w4 218079406330032118 49057259422594526 406947865680741414 171914027143074822))) (.seq (.w4 115198850752777930 218218717802080942 115902752814207826 178528860640450974) (.seq (.w4 441858652861170850 330536588016164358 174305919878893362 431996278237893190) (.w4 485199146360313410 115196896413258311 475908839999735022 270440568069360694)))) (.seq (.seq (.w4 478301836867605338 83953448875529154 178819600119171406 218501069016864822) (.seq (.w4 87617853711168990 49025345959964970 332256164331849942 55099802800958165) (.w4 101270060021548014 171916071165964298 172066476653750234 7811577028216178))) (.seq (.seq (.w4 114211961494241282 36100499380580650 172195579068093410 231733932125918186) (.w4 153760201031227826 93101385615618522 102248381699526842 83389541056318622)) (.seq (.w4 83248799272864082 238773770158541134 179656835038254026 218220130914210770) (.w4 218501069298014270 171634677938724358 188910382091277206 198514696558288606))))) (.seq (.seq (.seq (.w4 99998557596618774 83952456642530462 83811715032876126 365578809687605954) (.seq (.w4 394147111010899526 218078057560606242 218501069055924282 485197832109757254) (.w4 35547694142630851 9371071031738990 171921796499702286 49052265334645930))) (.seq (.w4 218495189062058958 171634677979748410 7847100708488194 71032666915821) (.seq (.w4 36105825272922334 236658957013713814 51018432846437750 22166826578935822) (.w4 478303009448470978 39054663793154651 76350458994688706 237225335480986450)))) (.seq (.seq (.w4 173614288536016950 218502095690209866 330240802375375435 21323235032106342) (.seq (.w4 211117001998562 236791895785276406 174028568196356162 35150173449421826) (.w4 75798920886823537 365580308360004698 218502129928313030 478303018020575286))) (.seq (.seq (.w4 197776744785974086 184578416731031654 432007205007459010 478303009414260886) (.w4 174311632311227970 365615617438716742 484212961845777909 478303009629745422)) (.seq (.w4 174311632311227970 473798386633782750 218078057701381610 83401192335193370) (.w4 218501069268257230 466383659099561478 188805364761564285 332494947341243698)))))) (.seq (.seq (.seq (.seq (.w4 39202161881060194 235113659115440250 175994250310916106 171348457025252042) (.seq (.w4 33852612586307854 74947963192026282 55241416309409146 34411529238544990) (.w4 35958434717564950 35115079267058678 40463013760146010 218078057727071046))) (.seq (.w4 174036501001082938 36104652748165902 83959509090206723 238916118262255546) (.seq (.w4 270433739110816386 174071895703491418 88323187214725317 187819944374899942) (.w4 270441680524219638 190457055277552474 479531160596712506 246610625936558542)))) (.seq (.seq (.w4 110132910984333770 423270549694517062 86204660236225586 200495148811621210) (.seq (.w4 228670211592755266 187819944622625893 218501069055661214 449776635473632774) (.w4 330950163266608337 91141248359149946 153758268191739038 228641233517873486))) (.seq (.seq (.w4 270433751998208054 195104321932563290 441848671594685254 200495148811628534) (.w4 485197810673850434 188944401435898127 441847975521096950 252101338262738998)) (.seq (.w4 188945685328769814 478303009389745398 435948082035340055 218080024700858634) (.w4 86208753378860550 441716162984587531 478303009307702038 195245123845429662))))) (.seq (.seq (.seq (.w4 99998162654409958 83389515289660574 83541007713896786 432007217519462718) (.seq (.w4 18513957055175070 218501069055660806 485197737569885702 346017655915188999) (.w4 87049604826992434 449729206065105226 83811714866557034 218085922020208922))) (.seq (.seq (.w4 174311632311227970 195251265648662882 83952684498232802 446351639815850306) (.w4 218078775005485702 230741742988369414 88317894832666078 188945685373326606)) (.seq (.w4 72697954510247130 234128496370065246 33719812050070602 72280178904863514) (.w4 63825501096051294 20758781680091754 218495571507348042 478303018020575286)))) (.seq (.seq (.w4 171916079900990982 339533436634829591 83671484240572466 341221414304156186) (.seq (.w4 188945822858152398 478303009403245786 174311632311227970 485195121931391758) (.w4 181342841878787551 317306087336121518 143916999044041374 83389523904236310))) (.seq (.seq (.w4 90989558707980618 270433751998208054 110134371130348378 186690866190391939) (.w4 88320060672772626 90954298095638582 129129413962830402 195138070338931146)) (.seq (.w4 109848304927053106 218078057603872222 141663046371751194 195138487045264418) (.w4 218078057604658406 141663029557048602 187819944372275674 5762948207774)))))))
def a26 : List (Nat × Nat) := [(3146,582603626062170029515341449643531372150828),(2360,1427370207153189388481886207646807803799265296),(251,10425609173655188749916456991735846),(1277,18270733145935012299084231826226125100841496281104),(1686,190661506466435650812526264359),(1682,4390671900803068289047),(249,136205011893815340663928610252652056073516541523755031),(2362,318540520957801263839106397165236777222174),(1405,318540521079555147419048122766607635562526),(3313,2609483949016164810319966047234271901838319632),(256,82284368405181378925414789053885269173771220213452274346385276944),(780,60452674324372919410966574),(782,36391815338629242750073776761079947341),(3195,281787033999365166795459741697980844277790),(1624,20006533975071960812180805717070935852822372352030),(3139,318540520957761649757849264970600206942252),(1217,149673845931500976565923484230877784252002190403772432),(3069,149673845964968436060090401915885353141424184185045008),(1639,163145237485493775861048771271445339727321083094073374),(1221,3035757371379576469143457490000534712986745323368666287116172309723154925474554249232),(3447,2230314107221022138501126602885828488133460012),(1696,20138211423102154956300910207316306792857825340177419621171224),(612,1226128146145032594911577396698522049779501945761791410192),(3398,2771072243146452783219371238051541325379575858836273430552),(1341,544485021262329647894799727377047888396312)]
noncomputable def s27 := ReplayFast.carry4 6 s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s26,ReplayFast.get4 s26 0) p26).1 a26 = true := by
  simp only [s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1]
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

def outDec (w : Nat) : Nat := (List.range 45).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
def outRef (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 48 then (if page < 24 then (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then 0x27e44fc49f813ef27dc4fb49f613eb27d44fa49f413e727cc428079a8f331e5e3cb87918f141daa335053f8a7714e829c85360a6714c8298c53089721234222c41a07130e141bbc35f069f0d3a199431805b30b5216042bc053c0a7614e029b848e05f80bc812f025c0414080c10081fe03f004c0053801a else (if page < 2 then 0x286450c4a18142f285c50b4a16142b285450a4a141427284c5094a12142328445084a10141f283c5074a0e141b28345064a0c1417282c5054a0a141328245044a08140f281c5034a06140b28145024a041407280c5014a02140328045004a0013ff27fc4ff49fe13fb27f44fe49fc13f727ec4fd49fa13f3 else 0x28e451c4a38146f28dc51b4a36146b28d451a4a34146728cc5194a32146328c45184a30145f28bc5174a2e145b28b45164a2c145728ac5154a2a145328a45144a28144f289c5134a26144b28945124a241447288c5114a22144328845104a20143f287c50f4a1e143b287450e4a1c1437286c50d4a1a1433)) else (if page < 4 then 0x296452c4a5814af295c52b4a5614ab295452a4a5414a7294c5294a5214a329445284a50149f293c5274a4e149b29345264a4c1497292c5254a4a149329245244a48148f291c5234a46148b29145224a441487290c5214a42148329045204a40147f28fc51f4a3e147b28f451e4a3c147728ec51d4a3a1473 else (if page < 5 then 0x29e453c4a7814ef29dc53b4a7614eb29d453a4a7414e729cc5394a7214e329c45384a7014df29bc5374a6e14db29b45364a6c14d729ac5354a6a14d329a45344a6814cf299c5334a6614cb29945324a6414c7298c5314a6214c329845304a6014bf297c52f4a5e14bb297452e4a5c14b7296c52d4a5a14b3 else 0x2a6654c8a9895302a5e54b8a96952c2a5654a4a9415272a4c5494a9215232a445484a90151f2a3c5474a8e151b2a345464a8c15172a2c5454a8a15132a245444a88150f2a1c5434a86150b2a145424a8415072a0c5414a8215032a045404a8014ff29fc53f4a7e14fb29f453e4a7c14f729ec53d4a7a14f3))) else (if page < 9 then (if page < 7 then 0x2ae855ccab915712ae055bcab7156d2ad855acab515692ad0559cab315652ac8558cab115612ac0557caaf155d2ab8556caad15592ab0555caab15552aa8554caa915512aa0553caa7154d2a98552caa515492a90551caa315452a88550caa115412a8054fca9f153d2a7654e8a9c95382a6e54d8a9a9534 else (if page < 8 then 0x2b6856ccad915b12b6056bcad715ad2b5856acad515a92b50569cad315a52b48568cad115a12b40567cacf159d2b38566cacd15992b30565cacb15952b28564cac915912b20563cac7158d2b18562cac515892b10561cac315852b08560cac115812b0055fcabf157d2af855ecabd15792af055dcabb1575 else 0x2be857ccaf915f12be057bcaf715ed2bd857acaf515e92bd0579caf315e52bc8578caf115e12bc0577caef15dd2bb8576caed15d92bb0575caeb15d52ba8574cae915d12ba0573cae715cd2b98572cae515c92b90571cae315c52b88570cae115c12b8056fcadf15bd2b7856ecadd15b92b7056dcadb15b5)) else (if page < 10 then 0x2c6858ccb1916312c6058bcb17162d2c5858acb1516292c50589cb1316252c48588cb1116212c40587cb0f161d2c38586cb0d16192c30585cb0b16152c28584cb0916112c20583cb07160d2c18582cb0516092c10581cb0316052c08580cb0116012c0057fcaff15fd2bf857ecafd15f92bf057dcafb15f5 else (if page < 11 then 0x2ce859ccb3916712ce059bcb37166d2cd859acb3516692cd0599cb3316652cc8598cb3116612cc0597cb2f165d2cb8596cb2d16592cb0595cb2b16552ca8594cb2916512ca0593cb27164d2c98592cb2516492c90591cb2316452c88590cb2116412c8058fcb1f163d2c7858ecb1d16392c7058dcb1b1635 else 0x2d685accb5916b12d605abcb5716ad2d585aacb5516a92d505a9cb5316a52d485a8cb5116a12d405a7cb4f169d2d385a6cb4d16992d305a5cb4b16952d285a4cb4916912d205a3cb47168d2d185a2cb4516892d105a1cb4316852d085a0cb4116812d0059fcb3f167d2cf859ecb3d16792cf059dcb3b1675)))) else (if page < 18 then (if page < 15 then (if page < 13 then 0x2de85bccb7916f12de05bbcb7716ed2dd85bacb7516e92dd05b9cb7316e52dc85b8cb7116e12dc05b7cb6f16dd2db85b6cb6d16d92db05b5cb6b16d52da85b4cb6916d12da05b3cb6716cd2d985b2cb6516c92d905b1cb6316c52d885b0cb6116c12d805afcb5f16bd2d785aecb5d16b92d705adcb5b16b5 else (if page < 14 then 0x2e685cccb9917312e605cbcb97172d2e585cacb9517292e505c9cb9317252e485c8cb9117212e405c7cb8f171d2e385c6cb8d17192e305c5cb8b17152e285c4cb8917112e205c3cb87170d2e185c2cb8517092e105c1cb8317052e085c0cb8117012e005bfcb7f16fd2df85becb7d16f92df05bdcb7b16f5 else 0x2eec5dd4bba17732ee45dc4bb8176e2eda5db0bb5976a2ed25da0bb397652ec85d8cbb117612ec05d7cbaf175d2eb85d6cbad17592eb05d5cbab17552ea85d4cba917512ea05d3cba7174d2e985d2cba517492e905d1cba317452e885d0cba117412e805cfcb9f173d2e785cecb9d17392e705cdcb9b1735)) else (if page < 16 then 0x2f6c5ed4bda17b32f645ec4bd817af2f5c5eb4bd617ab2f545ea4bd417a72f4c5e94bd217a32f445e84bd0179f2f3c5e74bce179b2f345e64bcc17972f2c5e54bca17932f245e44bc8178f2f1c5e34bc6178b2f145e24bc417872f0c5e14bc217832f045e04bc0177f2efc5df4bbe177b2ef45de4bbc1777 else (if page < 17 then 0x2fec5fd4bfa17f32fe45fc4bf817ef2fdc5fb4bf617eb2fd45fa4bf417e72fcc5f94bf217e32fc45f84bf017df2fbc5f74bee17db2fb45f64bec17d72fac5f54bea17d32fa45f44be817cf2f9c5f34be617cb2f945f24be417c72f8c5f14be217c32f845f04be017bf2f7c5ef4bde17bb2f745ee4bdc17b7 else 0x306c60d4c1a1833306460c4c18182f305c60b4c16182b305460a4c141827304c6094c12182330446084c10181f303c6074c0e181b30346064c0c1817302c6054c0a181330246044c08180f301c6034c06180b30146024c041807300c6014c02180330046004c0017ff2ffc5ff4bfe17fb2ff45fe4bfc17f7))) else (if page < 21 then (if page < 19 then 0x30ec61d4c3a187330e461c4c38186f30dc61b4c36186b30d461a4c34186730cc6194c32186330c46184c30185f30bc6174c2e185b30b46164c2c185730ac6154c2a185330a46144c28184f309c6134c26184b30946124c241847308c6114c22184330846104c20183f307c60f4c1e183b307460e4c1c1837 else (if page < 20 then 0x316c62d4c5a18b3316462c4c5818af315c62b4c5618ab315462a4c5418a7314c6294c5218a331446284c50189f313c6274c4e189b31346264c4c1897312c6254c4a189331246244c48188f311c6234c46188b31146224c441887310c6214c42188331046204c40187f30fc61f4c3e187b30f461e4c3c1877 else 0x31ec63d4c7a18f331e463c4c7818ef31dc63b4c7618eb31d463a4c7418e731cc6394c7218e331c46384c7018df31bc6374c6e18db31b46364c6c18d731ac6354c6a18d331a46344c6818cf319c6334c6618cb31946324c6418c7318c6314c6218c331846304c6018bf317c62f4c5e18bb317462e4c5c18b7)) else (if page < 22 then 0x326e64d8c9a9934326664c8c989930325e64b8c96992c325664a8c949928324e6498c92992432466488c909920323e6478c8e991c32366468c8c9918322e6458c8a991432266448c889910321e6438c86190b32146424c841907320c6414c82190332046404c8018ff31fc63f4c7e18fb31f463e4c7c18f7 else (if page < 23 then 0x32f065dccbb197532e865cccb9197132e065bccb7196d32d865accb5196932d0659ccb3196532c8658ccb1196132c0657ccaf195d32b8656ccad195932b0655ccab195532a8654cca9195132a0653cca7194d3298652cca51949328e6518ca2994432866508ca09940327e64f8c9e993c327664e8c9c9938 else 0x337066dccdb19b5336866cccd919b1336066bccd719ad335866accd519a93350669ccd319a53348668ccd119a13340667cccf199d3338666cccd19993330665cccb19953328664ccc919913320663ccc7198d3318662ccc519893310661ccc319853308660ccc11981330065fccbf197d32f865eccbd1979))))) else (if page < 36 then (if page < 30 then (if page < 27 then (if page < 25 then 0x33f067dccfb19f533e867cccf919f133e067bccf719ed33d867accf519e933d0679ccf319e533c8678ccf119e133c0677ccef19dd33b8676cced19d933b0675cceb19d533a8674cce919d133a0673cce719cd3398672cce519c93390671cce319c53388670cce119c1338066fccdf19bd337866eccdd19b9 else (if page < 26 then 0x347068dcd1b1a35346868ccd191a31346068bcd171a2d345868acd151a293450689cd131a253448688cd111a213440687cd0f1a1d3438686cd0d1a193430685cd0b1a153428684cd091a113420683cd071a0d3418682cd051a093410681cd031a053408680cd011a01340067fccff19fd33f867eccfd19f9 else 0x34f269e0d3b9a7634ea69d0d399a7234e269c0d379a6e34da69b0d359a6a34d269a0d339a6634ca6990d311a6134c0697cd2f1a5d34b8696cd2d1a5934b0695cd2b1a5534a8694cd291a5134a0693cd271a4d3498692cd251a493490691cd231a453488690cd211a41348068fcd1f1a3d347868ecd1d1a39)) else (if page < 28 then 0x35726ae0d5b9ab6356a6ad0d599ab235626ac0d579aae355a6ab0d559aaa35526aa0d539aa6354a6a90d519aa235426a80d4f9a9e353a6a70d4d9a9a35326a60d4b9a96352a6a50d499a9235226a40d479a8e351a6a30d459a8a35126a20d439a86350a6a10d419a8235026a00d3f9a7e34fa69f0d3d9a7a else (if page < 29 then 0x35f26be0d7b9af635ea6bd0d799af235e26bc0d779aee35da6bb0d759aea35d26ba0d739ae635ca6b90d719ae235c26b80d6f9ade35ba6b70d6d9ada35b26b60d6b9ad635aa6b50d699ad235a26b40d679ace359a6b30d659aca35926b20d639ac6358a6b10d619ac235826b00d5f9abe357a6af0d5d9aba else 0x36726ce0d9b9b36366a6cd0d999b3236626cc0d979b2e365a6cb0d959b2a36526ca0d939b26364a6c90d919b2236426c80d8f9b1e363a6c70d8d9b1a36326c60d8b9b16362a6c50d899b1236226c40d879b0e361a6c30d859b0a36126c20d839b06360a6c10d819b0236026c00d7f9afe35fa6bf0d7d9afa))) else (if page < 33 then (if page < 31 then 0x36f26de0dbb9b7636ea6dd0db99b7236e26dc0db79b6e36da6db0db59b6a36d26da0db39b6636ca6d90db19b6236c26d80daf9b5e36ba6d70dad9b5a36b26d60dab9b5636aa6d50da99b5236a26d40da79b4e369a6d30da59b4a36926d20da39b46368a6d10da19b4236826d00d9f9b3e367a6cf0d9d9b3a else (if page < 32 then 0x37746ee4ddc1bb7376c6ed4dda1bb337646ec4dd81bae375a6eb0dd59baa37526ea0dd39ba6374a6e90dd19ba237426e80dcf9b9e373a6e70dcd9b9a37326e60dcb9b96372a6e50dc99b9237226e40dc79b8e371a6e30dc59b8a37126e20dc39b86370a6e10dc19b8237026e00dbf9b7e36fa6df0dbd9b7a else 0x37f46fe4dfc1bf737ec6fd4dfa1bf337e46fc4df81bef37dc6fb4df61beb37d46fa4df41be737cc6f94df21be337c46f84df01bdf37bc6f74dee1bdb37b46f64dec1bd737ac6f54dea1bd337a46f44de81bcf379c6f34de61bcb37946f24de41bc7378c6f14de21bc337846f04de01bbf377c6ef4dde1bbb)) else (if page < 34 then 0x387470e4e1c1c37386c70d4e1a1c33386470c4e181c2f385c70b4e161c2b385470a4e141c27384c7094e121c2338447084e101c1f383c7074e0e1c1b38347064e0c1c17382c7054e0a1c1338247044e081c0f381c7034e061c0b38147024e041c07380c7014e021c0338047004e001bff37fc6ff4dfe1bfb else (if page < 35 then 0x38f471e4e3c1c7738ec71d4e3a1c7338e471c4e381c6f38dc71b4e361c6b38d471a4e341c6738cc7194e321c6338c47184e301c5f38bc7174e2e1c5b38b47164e2c1c5738ac7154e2a1c5338a47144e281c4f389c7134e261c4b38947124e241c47388c7114e221c4338847104e201c3f387c70f4e1e1c3b else 0x397472e4e5c1cb7396c72d4e5a1cb3396472c4e581caf395c72b4e561cab395472a4e541ca7394c7294e521ca339447284e501c9f393c7274e4e1c9b39347264e4c1c97392c7254e4a1c9339247244e481c8f391c7234e461c8b39147224e441c87390c7214e421c8339047204e401c7f38fc71f4e3e1c7b)))) else (if page < 42 then (if page < 39 then (if page < 37 then 0x39f473e4e7c1cf739ec73d4e7a1cf339e473c4e781cef39dc73b4e761ceb39d473a4e741ce739cc7394e721ce339c47384e701cdf39bc7374e6e1cdb39b47364e6c1cd739ac7354e6a1cd339a47344e681ccf399c7334e661ccb39947324e641cc7398c7314e621cc339847304e601cbf397c72f4e5e1cbb else (if page < 38 then 0x3a7474e4e9c1d373a6c74d4e9a1d333a6474c4e981d2f3a5c74b4e961d2b3a5474a4e941d273a4c7494e921d233a447484e901d1f3a3c7474e8e1d1b3a347464e8c1d173a2c7454e8a1d133a247444e881d0f3a1c7434e861d0b3a147424e841d073a0c7414e821d033a047404e801cff39fc73f4e7e1cfb else 0x3af475e4ebc1d773aec75d4eba1d733ae475c4eb81d6f3adc75b4eb61d6b3ad475a4eb41d673acc7594eb21d633ac47584eb01d5f3abc7574eae1d5b3ab47564eac1d573aac7554eaa1d533aa47544ea81d4f3a9c7534ea61d4b3a947524ea41d473a8c7514ea21d433a847504ea01d3f3a7c74f4e9e1d3b)) else (if page < 40 then 0x3b7476e4edc1db73b6c76d4eda1db33b6476c4ed81daf3b5c76b4ed61dab3b5476a4ed41da73b4c7694ed21da33b447684ed01d9f3b3c7674ece1d9b3b347664ecc1d973b2c7654eca1d933b247644ec81d8f3b1c7634ec61d8b3b147624ec41d873b0c7614ec21d833b047604ec01d7f3afc75f4ebe1d7b else (if page < 41 then 0x3bf677e8efc9df83bee77d8efa1df33be477c4ef81def3bdc77b4ef61deb3bd477a4ef41de73bcc7794ef21de33bc47784ef01ddf3bbc7774eee1ddb3bb47764eec1dd73bac7754eea1dd33ba47744ee81dcf3b9c7734ee61dcb3b947724ee41dc73b8c7714ee21dc33b847704ee01dbf3b7c76f4ede1dbb else 0x3c7678e8f1c9e383c6e78d8f1a9e343c6678c8f189e303c5e78b8f169e2c3c5678a8f149e283c4e7898f129e243c467888f109e203c3e7878f0e9e1c3c367868f0c9e183c2e7858f0a9e143c267848f089e103c1e7838f069e0c3c167828f049e083c0e7818f029e043c067808f009e003bfe77f8efe9dfc))) else (if page < 45 then (if page < 43 then 0x3cf679e8f3c9e783cee79d8f3a9e743ce679c8f389e703cde79b8f369e6c3cd679a8f349e683cce7998f329e643cc67988f309e603cbe7978f2e9e5c3cb67968f2c9e583cae7958f2a9e543ca67948f289e503c9e7938f269e4c3c967928f249e483c8e7918f229e443c867908f209e403c7e78f8f1e9e3c else (if page < 44 then 0x3d767ae8f5c9eb83d6e7ad8f5a9eb43d667ac8f589eb03d5e7ab8f569eac3d567aa8f549ea83d4e7a98f529ea43d467a88f509ea03d3e7a78f4e9e9c3d367a68f4c9e983d2e7a58f4a9e943d267a48f489e903d1e7a38f469e8c3d167a28f449e883d0e7a18f429e843d067a08f409e803cfe79f8f3e9e7c else 0x3df87becf7d1ef93df07bdcf7b1ef53de87bccf791ef13de07bbcf771eed3dd87bacf751ee93dd07b9cf731ee53dc87b88f709ee03dbe7b78f6e9edc3db67b68f6c9ed83dae7b58f6a9ed43da67b48f689ed03d9e7b38f669ecc3d967b28f649ec83d8e7b18f629ec43d867b08f609ec03d7e7af8f5e9ebc)) else (if page < 46 then 0x3e7a7cf0f9d9f393e707cdcf9b1f353e687cccf991f313e607cbcf971f2d3e587cacf951f293e507c9cf931f253e487c8cf911f213e407c7cf8f1f1d3e387c6cf8d1f193e307c5cf8b1f153e287c4cf891f113e207c3cf871f0d3e187c2cf851f093e107c1cf831f053e087c0cf811f013e007bfcf7f1efd else (if page < 47 then 0x3efa7df0fbd9f7a3ef27de0fbb9f763eea7dd0fb99f723ee27dc0fb79f6e3eda7db0fb59f6a3ed27da0fb39f663eca7d90fb19f623ec27d80faf9f5e3eba7d70fad9f5a3eb27d60fab9f563eaa7d50fa99f523ea27d40fa79f4e3e9a7d30fa59f4a3e927d20fa39f463e8a7d10fa19f423e827d00f9f9f3e else 0x3f7a7ef0fdd9fba3f727ee0fdb9fb63f6a7ed0fd99fb23f627ec0fd79fae3f5a7eb0fd59faa3f527ea0fd39fa63f4a7e90fd19fa23f427e80fcf9f9e3f3a7e70fcd9f9a3f327e60fcb9f963f2a7e50fc99f923f227e40fc79f8e3f1a7e30fc59f8a3f127e20fc39f863f0a7e10fc19f823f027e00fbf9f7e)))))) else (if page < 72 then (if page < 60 then (if page < 54 then (if page < 51 then (if page < 49 then 0x3ffe7ff8ffe9ffc3ff67fe8ffc9ff83fee7fd8ffa9ff43fe67fc8ff89ff03fde7fb8ff69fec3fd67fa8ff49fe83fcc7f94ff21fe33fc47f84ff01fdf3fbc7f74fee1fdb3fb47f64fec1fd73fac7f54fea1fd33fa47f44fe81fcf3f9c7f34fe61fcb3f947f24fe41fc73f8c7f14fe21fc33f827f00fdf9fbe else (if page < 50 then 0x408280fd01f203d407880ed01d2039407080dd01b2035406880cd0192031406080bd017202d405880ad01520294050809d013202540488089010a020403e807900ea01c4036806900ca018402e805900aa01440268049008a010401e8039006a00c40168029004a008400e8019002a00440068009000a000 else 0x4102820103fa07e40fa81f103da07a40f281e103ba07640ea81d1039a07240e281c1037a06e40da81b1035a06a40d281a1033a06640ca8191031a06240c2818102fa05e40ba817102da05a40b2816102ba05640aa8151029a05240a28141027a04e409a8131025a04a40928121023a046408a8111021a042)) else (if page < 52 then 0x4182830105fa0be417a82f105da0ba417282e105ba0b6416a82d1059a0b2416282c1057a0ae415a82b1055a0aa415282a1053a0a6414a8291051a0a24142828104fa09e413a827104da09a4132826104ba096412a8251049a09241228241047a08e411a8231045a08a41128221043a086410a8211041a082 else (if page < 53 then 0x4204840508020ff41fc83f507e20fb41f483e507c20f741ec83d507a20f341e483c507820ef41dc83b507620eb41d483a507420e741cc839507220e341c4838507020df41bc837506da0da41b2836106ba0d641aa8351069a0d241a28341067a0ce419a8331065a0ca41928321063a0c6418a8311061a0c2 else 0x428485050a0213f427c84f509e213b427484e509c2137426c84d509a2133426484c5098212f425c84b5096212b425484a50942127424c8495092212342448485090211f423c847508e211b4234846508c2117422c845508a211342248445088210f421c8435086210b421484250842107420c84150822103))) else (if page < 57 then (if page < 55 then 0x4308860d0c12181430085fd0bf217d42f885ed0bd217942f085dd0bb217542e885cd0b9217142e085bd0b7216c42d685a90b4a16842ce85990b2a16442c685890b0a16042be85790aea15c42b685690aca15842ae85590aaa15442a685490a8a150429e85390a6a14c429685290a4a148428e85150a22143 else (if page < 56 then 0x4388870d0e121c1438086fd0df21bd437886ed0dd21b9437086dd0db21b5436886cd0d921b1436086bd0d721ad435886ad0d521a94350869d0d321a54348868d0d121a14340867d0cf219d4338866d0cd21994330865d0cb21954328864d0c921914320863d0c7218d4318862d0c521894310861d0c32185 else 0x440a8811101a202440288010ffa1fe43fa87f10fda1fa43f287e10fba1f643ea87d10f9a1f243e287c10f7a1ed43d887ad0f521e943d0879d0f321e543c8878d0f121e143c0877d0ef21dd43b8876d0ed21d943b0875d0eb21d543a8874d0e921d143a0873d0e721cd4398872d0e521c94390871d0e321c5)) else (if page < 58 then 0x448c8915122224344848905120223f447c88f511e223b447488e511c2237446c88d511a2233446488c5118222f445c88b5116222b445488a51142227444c8895112222344448885110221f443c887510e221b4434886510c2217442c885510a221344228841107a20e441a8831105a20a44128821103a206 else (if page < 59 then 0x450e8a19142a28445068a09140a28044fe89f913ea27c44f689e913ca27844ee89d913aa27444e689c9138226f44dc89b5136226b44d489a5134226744cc8995132226344c48985130225f44bc897512e225b44b4896512c225744ac895512a225344a48945128224f449c8935126224b449489251242247 else 0x45928b21163a2c6458a8b11161a2c245828b0115fa2be457a8af115da2ba45728ae115ba2b6456a8ad1159a2b245628ac1157a2ae455a8ab1155a2aa45528aa1153a2a6454a8a91151a2a245408a7d14f229d45388a6914ca298452e8a5914aa29445268a49148a290451e8a39146a28c45168a29144a288)))) else (if page < 66 then (if page < 63 then (if page < 61 then 0x46148c251842307460c8c15182230346048c0518022ff45fc8bf517e22fb45f48be517c22f745ec8bd1179a2f245e28bc1177a2ee45da8bb1175a2ea45d28ba1173a2e645ca8b91171a2e245c28b8116fa2de45ba8b7116da2da45b28b6116ba2d645aa8b51169a2d245a28b41167a2ce459a8b31165a2ca else (if page < 62 then 0x46968d291a4a348468e8d191a2a34446868d091a0a340467e8cf919ea33c46768ce919ca338466c8cd519a233346648cc5198232f465c8cb5196232b46548ca51942327464c8c95192232346448c85190231f463c8c7518e231b46348c6518c2317462c8c5518a231346248c45188230f461c8c35186230b else 0x47168e291c4a388470e8e191c2a38447068e091c0a38046fe8df91bea37c46f68de91bca37846ee8dd91baa37446e68dc91b8a37046de8db91b6a36c46d68da91b4a36846ce8d991b2a36446c68d891b0a36046be8d791aea35c46b68d691aca35846ae8d591aaa35446a68d491a8a350469e8d391a6a34c)) else (if page < 64 then 0x47988f2d1e523c947908f1d1e323c547888f0d1e123c147808efd1df23bd47788eed1dd23b947708edd1db23b547688ecd1d923b147608ebd1d723ad47588ead1d523a947508e9d1d323a547488e8d1d0a3a0473e8e791cea39c47368e691cca398472e8e591caa39447268e491c8a390471e8e391c6a38c else (if page < 65 then 0x4818902d20524094810901d20324054808900d201240148008ffd1ff23fd47f88fed1fd23f947f08fdd1fb23f547e88fcd1f923f147e08fbd1f723ed47d88fad1f523e947d08f9d1f323e547c88f8d1f123e147c08f7d1ef23dd47b88f6d1ed23d947b08f5d1eb23d547a88f4d1e923d147a08f3d1e723cd else 0x4898912d22524494890911d22324454888910d2212441488090fd21f243d487890ed21d2439487090dd21b2435486890cd2192431486090bd217242d485890ad21524294850909d21324254848908d21124214840907d20f241d4838906d20d24194830905d20b24154828904d20924114820903d207240d))) else (if page < 69 then (if page < 67 then 0x491a9231245a48a49129221243a486490a9211241a4824902920123fa47e48fa91f123da47a48f291e123ba47648ea91d1239a47248e291c1237a46e48da91b1235246948d0919d233246548c8918d231246148c0917d22f245d48b8916d22d245948b0915d22b245548a8914d229245148a0913d227244d else (if page < 68 then 0x499a9331265a4ca49929321263a4c6498a9311261a4c24982930125fa4be497a92f125da4ba497292e125ba4b6496a92d1259a4b2496292c1257a4ae495a92b1255a4aa495292a1253a4a6494a9291251a4a24942928124fa49e493a927124da49a4932926124ba496492a9251249a49249229241247a48e else 0x4a1a9431285a50a4a129421283a5064a0a9411281a5024a02940127fa4fe49fa93f127da4fa49f293e127ba4f649ea93d1279a4f249e293c1277a4ee49da93b1275a4ea49d293a1273a4e649ca9391271a4e249c2938126fa4de49ba937126da4da49b2936126ba4d649aa9351269a4d249a29341267a4ce)) else (if page < 70 then 0x4a9a95312a5a54a4a9295212a3a5464a8a95112a1a5424a82950129fa53e4a7a94f129da53a4a7294e129ba5364a6a94d1299a5324a6294c1297a52e4a5a94b1295a52a4a5294a1293a5264a4a9491291a5224a42948128fa51e4a3a947128da51a4a32946128ba5164a2a9451289a5124a229441287a50e else (if page < 71 then 0x4b1a96312c5a58a4b1296212c3a5864b0a96112c1a5824b0296012bfa57e4afa95f12bda57a4af295e12bba5764aea95d12b9a5724ae295c12b7a56e4ada95b12b5a56a4ad295a12b3a5664aca95912b1a5624ac295812afa55e4aba95712ada55a4ab295612aba5564aaa95512a9a5524aa295412a7a54e else 0x4b9e97392e6a5cc4b9697292e4a5c84b8e97192e2a5c44b8697092e0a5c04b7c96f52de25bb4b7496e52dc25b74b6c96d52da25b34b6496c12d7a5ae4b5a96b12d5a5aa4b5296a12d3a5a64b4a96912d1a5a24b4296812cfa59e4b3a96712cda59a4b3296612cba5964b2a96512c9a5924b2296412c7a58e))))) else (if page < 84 then (if page < 78 then (if page < 75 then (if page < 73 then 0x4c20983d307260d4c169829304a6084c0e9819302a6044c069809300a6004bfe97f92fea5fc4bf697e92fca5f84bee97d92faa5f44be697c92f8a5f04bde97b92f6a5ec4bd697a92f4a5e84bce97992f2a5e44bc697892f0a5e04bbe97792eea5dc4bb697692eca5d84bae97592eaa5d44ba697492e8a5d0 else (if page < 74 then 0x4ca49945328264f4c9c9935326264b4c94992532426474c8c991532226434c849905320263f4c7c98f531e263b4c7498e531c26374c6a98d1319a6324c6298c1317a62e4c5898ad31526294c50989d31326254c48988d31126214c40987d30f261d4c38986d30d26194c30985d30b26154c28984d3092611 else 0x4d289a4d34926914d209a3d347268d4d189a2d34526894d109a1d34326854d089a0d34126814d0099fd33f267d4cf899ed33ca6784cee99d933aa6744ce699c9338a6704cde99b9336a66c4cd699a9334a6684cce9999332a6644cc69985330265f4cbc997532e265b4cb4996532c26574cac995532a2653)) else (if page < 76 then 0x4daa9b51369a6d24da29b41367a6ce4d9a9b31365a6ca4d929b21363a6c64d8a9b11361a6c24d829b0135fa6be4d7a9af135da6b94d709add35b26b54d689acd35926b14d609abd35726ad4d589aad35526a94d509a9d35326a54d489a8d35126a14d409a7d34f269d4d389a6d34d26994d309a5d34b2695 else (if page < 77 then 0x4e2a9c51389a7124e229c41387a70e4e1a9c31385a70a4e129c21383a7064e0a9c11381a7024e029c0137fa6fe4dfa9bf137da6fa4df29be137ba6f64dea9bd1379a6f24de29bc1377a6ee4dda9bb1375a6ea4dd29ba1373a6e64dca9b91371a6e24dc29b8136fa6de4dba9b7136da6da4db29b6136ba6d6 else 0x4eaa9d513a9a7524ea29d413a7a74e4e9a9d313a5a74a4e929d213a3a7464e8a9d113a1a7424e829d0139fa73e4e7a9cf139da73a4e729ce139ba7364e6a9cd1399a7324e629cc1397a72e4e5a9cb1395a72a4e529ca1393a7264e4a9c91391a7224e429c8138fa71e4e3a9c7138da71a4e329c6138ba716))) else (if page < 81 then (if page < 79 then 0x4f2a9e513c9a7924f229e413c7a78e4f1a9e313c5a78a4f129e213c3a7864f0a9e113c1a7824f029e013bfa77e4efa9df13bda77a4ef29de13bba7764eea9dd13b9a7724ee29dc13b7a76e4eda9db13b5a76a4ed29da13b3a7664eca9d913b1a7624ec29d813afa75e4eba9d713ada75a4eb29d613aba756 else (if page < 80 then 0x4fae9f593eaa7d44fa69f493e8a7d04f9e9f393e6a7cc4f969f293e4a7c84f8e9f193e2a7c44f869f093e0a7c04f7e9ef93dea7bc4f769ee93dca7b84f6e9ed93daa7b44f669ec93d8a7b04f5e9eb93d6a7ac4f569ea93d3a7a64f4a9e913d1a7a24f429e813cfa79e4f3a9e713cda79a4f329e613cba796 else 0x5038a06d40d28195030a05d40b28155028a049408a80f501ca035406280a5012a021403a8065008a00d401280150009ffd3ff27fd4ff89fed3fd27f94ff09fdd3fb27f44fe69fc93f8a7f04fde9fb93f6a7ec4fd69fa93f4a7e84fce9f993f2a7e44fc69f893f0a7e04fbe9f793eea7dc4fb69f693eca7d8)) else (if page < 82 then 0x50b8a16d42d285950b0a15d42b285550a8a14d429285150a0a13d427284d5098a12d42528495090a11d42328455088a10d42128415080a0fd41f283d5078a0ed41d28395070a0dd41b28355068a0cd41928315060a0bd417282d5058a0ad41528295050a09d41328255048a08d41128215040a07d40f281d else (if page < 83 then 0x513ca27544e289b5134a26544c2897512ca25544a28935124a245448288f511ca235446288b5114a2254442887510ca21544228835104a205440287f50fca1f543e287b50f4a1e543c287750eca1d543a287350e4a1c5438286f50dca1b5436286b50d4a1a5433286550c8a18d431286150c0a17d42f285d else 0x51bea37946ea8dc51b6a36946ca8d851aea35946aa8d451a6a349468a8d0519ea339466a8cc5196a329464a8c8518ea319462a8c45186a30546028bf517ca2f545e28bb5174a2e545c28b7516ca2d545a28b35164a2c545828af515ca2b545628ab5154a2a545428a7514ca29545228a35144a285450289f)))) else (if page < 90 then (if page < 87 then (if page < 85 then 0x5240a47d48f291d5238a46d48d29195230a45d48b29155228a44d48929115220a43d487290d5218a42d48529095210a41d48329055208a40d48129015200a3fd47f28fd51f8a3ed47d28f951f0a3dd47b28f551e8a3cd47928f151e0a3b9476a8ec51d6a3a9474a8e851cea399472a8e451c6a389470a8e0 else (if page < 86 then 0x52c2a5814afa95e52baa5714ada95a52b2a5614aba95652aaa5514a9a95252a2a5414a7a94e529aa5314a5a94a5292a5214a3a946528aa5114a1a9425282a50149f293d5278a4ed49d29395270a4dd49b29355268a4cd49929315260a4bd497292d5258a4ad49529295250a49d49329255248a48d4912921 else 0x5348a6894d0a9a0533ea6794cea99c5336a6694cca998532ca6554ca29935324a6454c8298f531ca6354c6298b5314a6254c3a986530aa6114c1a9825302a6014bfa97e52faa5f14bda97a52f2a5e14bba97652eaa5d14b9a97252e2a5c14b7a96e52daa5b14b5a96a52d2a5a14b3a96652caa5914b1a962)) else (if page < 88 then 0x53d2a7a14f3a9e653caa7914f1a9e253c0a77d4ef29dd53b8a76d4ed29d953b0a75d4eb29d553a8a74d4e929d153a0a73d4e729cd5398a72d4e4a9c8538ea7194e2a9c45386a7094e0a9c0537ea6f94dea9bc5376a6e94dca9b8536ea6d94daa9b45366a6c94d8a9b0535ea6b94d629ab5354a6a54d429a7 else (if page < 89 then 0x6cb6d0218f4b34a6cd4c7795342a2d5454a8a55142a26544aa8915112a21543ea87950eaa1a5432a86150baa16542aa849508aa10541ea839506aa0b5414a8255042a07540ca811501aa025402a8014ffa9fe53faa7f14fda9fa53f2a7e14fba9f653eaa7d14f9a9f253e2a7c14f7a9ee53daa7b14f5a9ea else 0x67b4d71d5a9315356a6dbd58edad906584e0a1c18b72c7066cb9dab92c4669e2c9ed9892c7a6b6acd0d8f0b2bb5544e0b16c232056b48c26d693b6546c32c681996adb866b6cc01a32ae7e6c48dd45b862ed86e22d6adb8a2abd69ecd8b9b3d35e26f7eac2d9beaaa46444d8b5a7ab608592ed9b1a622c88))) else (if page < 93 then (if page < 91 then 0x6e66c9c9ab8343d6f46dc91b612c8f68e4d4f963bab6161d4d3e5ac5320a61d2b44168030e65dc6e0015f1b5ea6d6eddcd84ab49a586edcb9b3fb76758f6c879c272ad95a6cc331607321b6c54d701beeb2cf6808c5799a32dc85602db4d974b6b57042caf5a6b3825652ccbed8a3b845671cd1219b0ab6f else (if page < 92 then 0x6cf0cacdb3aab725920b18d6cd348665f8d9ada86b5106174c8b99d3abb75b54ab9d71eb5086c04cf79998380a5f6abbb9ad8381564a2d69d737b0ee66badf8996937d4602edb29643b19769ccd6fda8db4d36bceabcdc0937616816acb171b32435b04c5f56a9b34f7076cd495a6b1765854caad80a3457 else 0x694ec295992aaec6368b0e1640310e6230be99620ae635740de75711b7c06740c5099eeb2576524c5a16b6b1bf6d66d4f1a6835a06328d0f1ab632126530d01db11b65d564ac6a1b21372b5d3ad7b1916b15b6dfcc8fd70e37376ce4bbf57502cd36ec0d75d695ad176788b93190d318f5e30b4b590b3665)) else (if page < 95 then (if page < 94 then 0x5c8ecb3578e2ed35bcad5cd80c2ecd5c54dbf579137475e86bd69712376a6308b675be9b48e633ac5c9621323255dab1b19f82bb664acb0bd561b1735ba4bc115b3ac446ac6dd1565b2b3b69d8dd795e436336c68b1c558336356aa6dd959aaab1a6746b7397d2ae2c618cafdd64eac706168afb95c5ab3d else 0x5b1accf95b1ab655f44b69d8832b6e61fad2459c0340e6bb8baed5542cf15640d9d188aaf3c6f72aef578537945ed2d72167e2b0a5632b5dda64b0985a8edf8574336ee5628afc59fdae445c82b8e99f0b5d369c6ab8d91dac056848c4d9bb1abd46306c92d8c8b7556f0cba89bc72e6a6e4ab4bd6982eb2) else (if page < 96 then 0x6862ba69bf1ad1c6e4cc4f58f933a168a4c4edb8eab226520bb0576b3021698cbd79b6c2bbf5826bbbd6c4b63c5ff0d0897d82e267038caf9a4c364b56f6dcedb912d6f58f0b4cd56fae115a12b1bd7c030cf700ebc01b1db4e75a7cd00561eb0de5948c3e95d0aeff5f96ac716f3318e5a64af995df32e6 else 0xbf45bed2cf86268e02d7acb0fb6d22bd55b6bb0ec6e1eb6896d02b946f0ac0459e72b8d624cc4a97c8ab8f6798db795de2f79)))))))
  (v >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := outDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet) i)
noncomputable def outRhs (i : Nat) : Nat :=
  let r := outRef i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r)
  else if r<10900 then prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet) (r-5054)) else get4 s27 (r-10900)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg1 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg2 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg3 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg4 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg5 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg6 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg7 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg8 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg9 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg10 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg11 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg12 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg13 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg14 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg15 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg16 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg17 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg18 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg19 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg20 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg21 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg22 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg23 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg24 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg25 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg26 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg27 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg28 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg29 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg30 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg31 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg32 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg33 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg34 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg35 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg36 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg37 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg38 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg39 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg40 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg41 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg42 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg43 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg44 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg45 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg46 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg47 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg48 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg49 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg50 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg51 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg52 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg53 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg54 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg55 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg56 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg57 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg58 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg59 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg60 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg61 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg62 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg63 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg65 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg66 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg67 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg68 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg69 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg70 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg71 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg72 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg73 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg74 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg75 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg76 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg77 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg78 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg79 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg80 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg81 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg82 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg83 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg84 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg85 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg86 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg87 : ∀ i : Fin 64, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg88 : ∀ i : Fin 64, wantedMask (5632+i.val)=outRhs (5632+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg89 : ∀ i : Fin 64, wantedMask (5696+i.val)=outRhs (5696+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg90 : ∀ i : Fin 64, wantedMask (5760+i.val)=outRhs (5760+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg91 : ∀ i : Fin 64, wantedMask (5824+i.val)=outRhs (5824+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg92 : ∀ i : Fin 64, wantedMask (5888+i.val)=outRhs (5888+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg93 : ∀ i : Fin 64, wantedMask (5952+i.val)=outRhs (5952+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg94 : ∀ i : Fin 64, wantedMask (6016+i.val)=outRhs (6016+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg95 : ∀ i : Fin 64, wantedMask (6080+i.val)=outRhs (6080+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg96 : ∀ i : Fin 27, wantedMask (6144+i.val)=outRhs (6144+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outEq (i : Nat) (hi : i<6171) : wantedMask i=outRhs i := by
  by_cases he0_48 : i<3072
  · by_cases he0_24 : i<1536
    · by_cases he0_12 : i<768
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
          · by_cases he9_10 : i<640
            · have h := outPg9 ⟨i-576,by omega⟩
              rw [show 576+(i-576)=i by omega] at h
              exact h
            · by_cases he10_11 : i<704
              · have h := outPg10 ⟨i-640,by omega⟩
                rw [show 640+(i-640)=i by omega] at h
                exact h
              · have h := outPg11 ⟨i-704,by omega⟩
                rw [show 704+(i-704)=i by omega] at h
                exact h
      · by_cases he12_18 : i<1152
        · by_cases he12_15 : i<960
          · by_cases he12_13 : i<832
            · have h := outPg12 ⟨i-768,by omega⟩
              rw [show 768+(i-768)=i by omega] at h
              exact h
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
        · by_cases he18_21 : i<1344
          · by_cases he18_19 : i<1216
            · have h := outPg18 ⟨i-1152,by omega⟩
              rw [show 1152+(i-1152)=i by omega] at h
              exact h
            · by_cases he19_20 : i<1280
              · have h := outPg19 ⟨i-1216,by omega⟩
                rw [show 1216+(i-1216)=i by omega] at h
                exact h
              · have h := outPg20 ⟨i-1280,by omega⟩
                rw [show 1280+(i-1280)=i by omega] at h
                exact h
          · by_cases he21_22 : i<1408
            · have h := outPg21 ⟨i-1344,by omega⟩
              rw [show 1344+(i-1344)=i by omega] at h
              exact h
            · by_cases he22_23 : i<1472
              · have h := outPg22 ⟨i-1408,by omega⟩
                rw [show 1408+(i-1408)=i by omega] at h
                exact h
              · have h := outPg23 ⟨i-1472,by omega⟩
                rw [show 1472+(i-1472)=i by omega] at h
                exact h
    · by_cases he24_36 : i<2304
      · by_cases he24_30 : i<1920
        · by_cases he24_27 : i<1728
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
          · by_cases he27_28 : i<1792
            · have h := outPg27 ⟨i-1728,by omega⟩
              rw [show 1728+(i-1728)=i by omega] at h
              exact h
            · by_cases he28_29 : i<1856
              · have h := outPg28 ⟨i-1792,by omega⟩
                rw [show 1792+(i-1792)=i by omega] at h
                exact h
              · have h := outPg29 ⟨i-1856,by omega⟩
                rw [show 1856+(i-1856)=i by omega] at h
                exact h
        · by_cases he30_33 : i<2112
          · by_cases he30_31 : i<1984
            · have h := outPg30 ⟨i-1920,by omega⟩
              rw [show 1920+(i-1920)=i by omega] at h
              exact h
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
      · by_cases he36_42 : i<2688
        · by_cases he36_39 : i<2496
          · by_cases he36_37 : i<2368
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
        · by_cases he42_45 : i<2880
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
  · by_cases he48_72 : i<4608
    · by_cases he48_60 : i<3840
      · by_cases he48_54 : i<3456
        · by_cases he48_51 : i<3264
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
        · by_cases he54_57 : i<3648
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
      · by_cases he60_66 : i<4224
        · by_cases he60_63 : i<4032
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
        · by_cases he66_69 : i<4416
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
    · by_cases he72_84 : i<5376
      · by_cases he72_78 : i<4992
        · by_cases he72_75 : i<4800
          · by_cases he72_73 : i<4672
            · have h := outPg72 ⟨i-4608,by omega⟩
              rw [show 4608+(i-4608)=i by omega] at h
              exact h
            · by_cases he73_74 : i<4736
              · have h := outPg73 ⟨i-4672,by omega⟩
                rw [show 4672+(i-4672)=i by omega] at h
                exact h
              · have h := outPg74 ⟨i-4736,by omega⟩
                rw [show 4736+(i-4736)=i by omega] at h
                exact h
          · by_cases he75_76 : i<4864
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
      · by_cases he84_90 : i<5760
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
          · by_cases he87_88 : i<5632
            · have h := outPg87 ⟨i-5568,by omega⟩
              rw [show 5568+(i-5568)=i by omega] at h
              exact h
            · by_cases he88_89 : i<5696
              · have h := outPg88 ⟨i-5632,by omega⟩
                rw [show 5632+(i-5632)=i by omega] at h
                exact h
              · have h := outPg89 ⟨i-5696,by omega⟩
                rw [show 5696+(i-5696)=i by omega] at h
                exact h
        · by_cases he90_93 : i<5952
          · by_cases he90_91 : i<5824
            · have h := outPg90 ⟨i-5760,by omega⟩
              rw [show 5760+(i-5760)=i by omega] at h
              exact h
            · by_cases he91_92 : i<5888
              · have h := outPg91 ⟨i-5824,by omega⟩
                rw [show 5824+(i-5824)=i by omega] at h
                exact h
              · have h := outPg92 ⟨i-5888,by omega⟩
                rw [show 5888+(i-5888)=i by omega] at h
                exact h
          · by_cases he93_95 : i<6080
            · by_cases he93_94 : i<6016
              · have h := outPg93 ⟨i-5952,by omega⟩
                rw [show 5952+(i-5952)=i by omega] at h
                exact h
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

end CollectiveLeaf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  unfold OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1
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
