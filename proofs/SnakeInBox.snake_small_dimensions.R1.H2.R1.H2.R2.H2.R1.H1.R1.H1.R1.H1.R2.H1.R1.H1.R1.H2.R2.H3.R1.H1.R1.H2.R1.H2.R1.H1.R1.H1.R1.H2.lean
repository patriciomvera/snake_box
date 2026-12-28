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
def prevDec (w : Nat) : Nat := (List.range 45).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
def refAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 23 then (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0x3600d703580d503500d203440d0033c0ce03300cb03200c503100c002c80af02b80a702940a2028409a0254094024c0920244090023408b0228089021808501b406c0194063017405b0154054014804c012c04a01200450110043010803f00f003b00ac024006c01a00640180058014 else 0x62c1860614182060416e05b016b059015e055c1450510142050414004fc13e04f413c04ec13a04e413804dc13604d413404cc13204c413004bc12e04b412c04a8129049c124048c122043410c042c10a04241080414104040810104000ff03b00e803980e4038c0dd03700db03680d9) else (if page < 3 then 0x81c205080c202080420007fc1fe07f41fc07ec1fa07e41f807dc1f607d41f407cc1f207c41f007bc1ee07b41ec07ac1ea07901e007601d707501cb07281c907201c707181c407081c106fc1be06e01b106c01a606941a4068c1990660197065819506501930648191063c18e063418c else (if page < 4 then 0xac42b00abc2ae0ab42ac0aac2aa0aa42a80a982a50a902a30a842a00a7c29e0a742960a5427009bc26e09b426a09a4268099c26609902630988261098025f097825b09682590960253094024e093423d08e823908e023408cc23208b822a0894224088c21c086c218084420d082c20a else 0xdc43700db836d0db036b0da033e0cf43370cc83310ca03270c943240c5c3140c4c3060c143040c0c3020c043000bf82fd0bf02fa0be42f70bd42f40bc82f00bb02e60b942df0b602d70b582d50b502d30b442d00b3c2cd0b302cb0b282c90b202c70b182c50b102b60ad42b40acc2b2))) else (if page < 8 then (if page < 6 then 0x10e043710d843510d043310c842f10b442c10ac41c106c416103440c102c40a10244080fe83f80fdc3f60fc03e30f603d70f583d50f383cc0f2c3c80f1c3c30f003be0ee83b90ee03b70ed83b50ed03b30ec83b10ec03ac0eac3aa0e7839d0e683940e283890e203870e183780dd8375 else (if page < 7 then 0x13a84e913a04e713984e4138c4c213044bf12f84bd12f04bb12e84b912e04b512d04b312c84b012b049b1260496124848e1224488121c48311f847d11f047b11e847911e047611d047211b4464116c45a1164458115c454114c451113c44e113044b11284491120442110043b10e8439 else 0x1588561158055f157855d153c54e153454a1518541150053f14f853d14f053b14e853914e053714b052b14a852514905231484520147c51e147451c14685191460517145851514505131448511144050f143850d143050b14285091420507141850514104fa13d04f313b84ed13b04eb)) else (if page < 9 then 0x17fc5fe17f05fb17e45f417cc5f217bc5ed17a85e717905de17645d8175c5d617445d017345c817105c317085c117005bb16d85b516d05b316c85b116b45aa16a45a8168458f1614584160c582160458015fc57e15f457c15e457815dc57615b456c15ac56a15a4568159c5661594564 else (if page < 10 then 0x1a3c68e1a246831a0467c19d067319c866f19b8668199c66519906621984660197c65e197465c196c65a19646581954654194c652194464d193064a19246481918644190063e18f463b18e863918dc63518d063218c463018bc62e18b462b18a4628189c617183460c182c60a1824601 else 0x1c607171c587151c507131c487111c3070b1c287091c207071c147001bf86fd1bcc6f21bc06ef1bb86ed1bb06e91ba06e71b986e41b406cc1b206c71b0c6c11b006bf1af86bd1af06ba1ae46b81adc6b51ad06b31ac86b11aac6a81a9c6a61a906a31a7c69e1a7469a1a646951a48690)))) else (if page < 17 then (if page < 14 then (if page < 12 then 0x1eec7ba1ee47b21eb87ac1e787961e547941e487911e4078f1e3878c1e2c78a1e247881e1c7851e107821e047801df077b1de07771dd87741dcc7681d847601d7c7591d5c7561d547441d0c7401cfc7321cc472a1ca47281c987251c907231c887211c8071f1c7871d1c7071b1c68719 else (if page < 13 then 0x207081a20648172050813204480720088011ffc7fd1ff07fb1fe87f91fe07f71fd87f51fd07f31fc87f11fc07ee1fb47ec1fac7ea1f987e51f907e31f887e11f7c7dd1f6c7da1f647d81f5c7d61f547d31f487d11f407cf1f387cd1f307cb1f287c91f1c7c61f147c41f0c7c01ef47bc else 0x23ac8e823908e323888db23548d4234c8cf23348cb22f88bd22f08bb22d88ac22ac8aa22a48a82264891223c88c222c88a22248882218885220c882220487521d087221c487021bc861217c857215885521508512120847211883620d483420ac828209c8262094824208c821208081d)) else (if page < 15 then 0x2668998265c9962654993263098425f097b25e097325c897125c096f25b896d25ac9662594964257895d257095b25689592560957255895525509532548951254094f253894d24f493c24e092f24b892d24b092b24a891b2468919246091524348fb23e88f423c48f023bc8ee23b48ec else (if page < 16 then 0x2964a582944a50293ca4e2930a4b2928a462914a432908a412900a3f28f4a3c28eca3828dca3528c8a3128c0a2f28b8a2c28a8a292870a112840a0f2838a0d2830a0a281ca0628009f327c09ed27b09e9279c9e627909e327889df27789dd27549d427409b926d899f267899d267099b else 0x2c38b0b2c24b052c0caff2bf4af82bd8af32bc4ace2b30ac52b0cabd2aeca8f2a38a8d2a30a8b2a28a872a18a852a10a832a00a7f29f8a7d29f0a7b29e4a7829dca7629d4a7429cca7229c4a7029bca6e29b4a6c29aca6a29a4a68299ca662990a632988a612980a5f2978a5c296ca5a))) else (if page < 20 then (if page < 18 then 0x3c58f143c28f023becef63bccef23b68ed73b54dde3734dcc372cdc636ecdb636c4dab36a0da635dcd673594d64358cd623580d5f3578d5d355cd523534d473508d3d34e0d13341ccff33e0cf333c4cf033bccd93350cab328cb332cc4b302cbcb2b2c90b222c84b202c7cb1c2c6cb10 else (if page < 19 then 0x414504f413904c412904941210474115044410d04240f903740a9016404d0083fe0ff63fd4ff33fc4ff03fbcfe13f48fcf3f34fca3f24fbe3ed4fad3e98fa33e84f9e3e74f903e30f793dc0f6f3da8f693d6cf563d44f473d10f423cf8f373cd4f343cccf323cbcf2e3c8cf203c78f19 else 0x4bbd2e54b552cb4b092b94ac12a74a852944a3528149c1260496124c4901237487520e483520847f51fa47d91eb476d1ce47091b3468d196462117945ad15c453514144c5124445d10a43f90f243990cf42cd0ad42a50a642950a1428108f423508b4225078419106341810584155053)) else (if page < 21 then 0x50bd42e50b542c50ad42a50a54265091423508541f507941c506d41a5065418505d4165055414504d412504140f503140b502940950214075019405501140350093ff4ff93fd4ff13fa4fe53f74fd93f54fd13f34fc93f14da93664d6134b4cfd33b4cc132c4c8931f4c5d30e4c192f9 else (if page < 22 then 0x521d4865215484520948151f947b51e547851dd47651d547451cd47151c146d51a94695195464518d4625185460517d45e517545c516d45a5165458515d4565155454514d452513544c512d44a5125448511d44651154445109441510143f50f943d50f143a50e143650d543350c5430 else 0x53b14e9539d4e5538d4e253854e0537d4de53754dc536d4da53654d8535d4d653554d253454d0533d4cd53314cb53294c453094bd52f14bb52e54b852dd4b652d54b352c54ae52ad4aa52a54a8529d4a652954a4528d4a1528149f527949d527149b5269499525549352454905229488))))) else (if page < 35 then (if page < 29 then (if page < 26 then (if page < 24 then 0x56b55ab56a95a956955a456895a1568159c566959956515935649590561d5865615584560957955dd57355c556c55ad56a5595563558955f556d559556155655555525545548550d541550153a54e153654d553254c552a54695185455514544d511543d50d5431507540d4ff53f14f9 else (if page < 25 then 0x5979650593564c592564658fd63d58e963158bd629588d620587d61e585d61658516125845610583960c5821605580560057f95fa57e55f857d15f357c95ef57b55eb57a55e2577d5da57655d757595d557415ce57355cc57295c957215c757155c4570d5c156ed5b856c95b156c15af else 0x5bf16fa5bd96f35bc96f15bc16ed5b996e55b916e15b796dd5b716db5b696d85b5d6d65b556d45b4d6d25b456cf5b396cc5b1d6c25b056bd5ae56b45ac56b05ab56ab5a956a25a7d6985a5d6965a516925a296895a116835a0167d59dd67559cd67159bd66e59b5669599d6665995660)) else (if page < 27 then 0x5e457905e2d78a5e217875e197845e0977f5df977c5de97795dcd7725dc57705db976a5d9d7665d957645d857605d7d75e5d7175b5d657585d5d74f5d3574c5d1d7465d157445d0573a5ce57375cd17315cbd72a5ca57275c957235c717195c617175c517115c397095c0d7025bfd6fd else (if page < 28 then 0x60f183b60e983660c182f60b982b608d822607581c606d81a6061809601d806600d8025ffd7fd5fed7f95fe17f75fd17f05fb97e45f717d85f5d7d25f157c35f097c15eed7b75ed17b35ec97b15ebd7ad5eb17ab5ea17a45e8179e5e7579c5e6d79a5e657985e5d7965e557945e4d792 else 0x641590163fd8fb63d58f463c98f163c18ee63ad8e8639d8e4638d8e063798db63698d963598d4634d8d2633d8ce63118be62ed8b962cd8b262b18a962a18a662918a062698966255891624188161fd87d61f187861c586a6195861617985a6161857614184d613184a6125844610183d))) else (if page < 32 then (if page < 30 then 0x67f19f767d99f567c19e667959dc67359cc672d9c967199c466fd9b966e19b166c19af66b99a8668199c66659956645986660d982660197b65d597165bd96e65b596c658d9626585957655994e65299486519941650193a64e593364c19266495923648191f646191764599136435907 else (if page < 31 then 0x6c05b006bf9af56bd1af16ba1ae76b81adc6b61ad46b2dac96b1dac66b05abf6addaac6aa5aa56a79a916a41a8f6a2da846a0da7e69f5a7c69b9a68698da60697da5e6975a5c696da5a695da4d6931a4b6919a456911a426905a3a68dda3468a5a226851a106839a086819a0167fd9fe else 0x7069c18705dc157041c0d7029c097019c04700dc006ff1bfb6fe5bf56fc9bf16fbdbed6f9dbe46f89bde6f6dbd86f55bce6f25bc06efdbbe6ee1bb66ecdbb16e95b9b6e59b806de9b786dd9b6b6d7db5d6d6db4f6d25b416cf9b306c9db216c75b1a6c5db166c3db0e6c35b066c15b04)) else (if page < 33 then 0x73d1cf373adce57379cdd7369cc97315cc372edcb672d5cae72adcaa72a1ca57285c9f7279c9c726dc98724dc907239c8d7231c8b7225c837209c7771c9c6d7199c64718dc5e7175c537145c4e712dc497121c477109c3d70f1c3b70e5c3870d9c3570d1c3370c1c2f70b9c2c7089c1e else (if page < 34 then 0x7759dd47749dd0773ddce7729dc37709dc176f9dbd76f1dbb76e9db976e1db376c9db176c1da67695da17661d977659d957649d8e7635d8c7621d8275e9d7975cdd6f75a9d677575d5c755dd567549d50751dd3b74e9d3874ddd3674d5d2d748dd1f7451d13742dd097419d0173f1cf8 else 0x7c09efe7bf5ef97bd1ef07bbdeee7bb5ee97ba1ee77b7ded87b1dec67b15ec07ac5eaa7aa1ea57a8de9f7a55e947a39e8579d9e7179c1e6f79ade6a799de667995e617961e577959e54794de527945e4d7929e3c78d1e3378b5e167829e0577f9dfd77eddf777d5de77799de37771dd8)))) else (if page < 41 then (if page < 38 then (if page < 36 then 0x805a012803200980120018001fff7ff5ffc7fc9ff07fb1fe27f7dfd77f55fd47f1dfbf7ef9fbd7ef1fba7eddfaf7eb9fa97e91fa17e81f9f7e75f957e49f917df9f797db5f697d99f647d81f597d41f497d19f427d01f3c7cedf337cc9f307c95f247c69f137c41f0d7c1df057c11f03 else (if page < 37 then 0x82fa0bd82f20b582d20b182c20a9829e0a5827e09e827609b826a0968256091823e08c822e08a8226088821e0858212082820607f81fa07d81ee07a81e607881ba069819a062817605c816e057815a0558146049811e03c80e203180b6028809a0258092023808201e807601c806e017 else 0x87061b586d21b086ba1ad86b21aa869a19a8662187861a18485da17485c2167857215b8556152854614f852614584fe13d84da13584c613084ba12c84a611d8462116844e112844610d842e10a842210683e20f583ba0eb83aa0e4838e0e2835a0d583420ce83260c7831a0c283060c0)) else (if page < 39 then 0x8a2e2898a1e2868a1228289fe27d89ee27389b626b898a260897a2598962253894624c892e248891a24588fe23e88f623388c222f88ae22a889e2268896224888e222888221e8876218885a211883e20e8836205880e20087fe1ee87961e187821df876e1d9875a1cf873a1cb872a1c9 else (if page < 40 then 0x8d763598d623578d4a34a8d263478d1233f8cee33a8cda3358cbe32e8cae3268c8e3218c7a31b8c663188c4a30a8c263068c123008bd62f48bce2ee8b962e38b822df8b7a2d98b622d78b422cd8b262c88b0e2c18ae62af8aba2a88a922a28a8229f8a662978a562928a4228e8a3628c else 0x919e464918e45e917645a914a44b910643e90ce42d90ae428909e42590924239086420907e41c905240f903a40d902e3fe8fde3f48fce3f08fb63eb8faa3e68f763dc8f4e3cc8f223c78ece3a68e863a08e6a3948e2a3898e1e3868e0a3808dfa3788dd23718dc236e8db63638d8a360))) else (if page < 44 then (if page < 42 then 0x951e54494fa53d94e653594d253294c652f949a511943250894024fe93f64f393c64f093b64eb93a24de93324c693124c192fa4bd92e64b292ba4ad929e4a4928e4a2928249f927a49d926a496924e491923e48d922a4899222485920e482920647c91ee47a91e647891ca46d91a6468 else (if page < 43 then 0x9a9a6a299fa67b99ea67999d667299c667099b265c996e656993a64b992a63a98de63698d262e988a621987e613984660f982e60698065fe97de5f597925e3975e5d397465d0971a5c296f25b696c259c966e5999662588961657e95f657695b256995a2567956e55a955254f953654b else 0x9f627d29f467cf9f3a7cd9f2e7c79ef67b49eb67aa9e9a79f9e567939e4a78a9e267889e167849e067729d7a75a9d627569d527539d467509d3a74d9d1a7439d0a73e9cd272b9c9e7219c7a71a9c567149c4e7129c3e70e9c2e7049c066e39b626d69b2a6c89b1e6c69ada6b09aba6aa)) else (if page < 45 then 0xa5fa974a59a95ca56e95aa562952a54694ea53694ca52e947a51a940a4fe93ea4f6939a4e292ba49e926a48e91ba45a8d5a3428c2a2fa8b4a2c68b0a2be89ba266896a24a891a20287da1ee879a1de86ea17285ba166855a152852a12e848a112833a0c682fa09e81da0528059ffa7da else (if page < 46 then 0xab5ead6ab52ad2ab16ab7aacaab1aabeaadaa8aa9faa56a93aa46a90aa3ea8eaa32a8baa2aa89aa22a87aa1aa85aa0ea7da9eea73a982a59a8fea3ea8daa24a88aa1ea876a1ba85ea13a84aa0ea80e9fca7c29efa79a9d5a7229aea6ae9a9a69a9a5a64698fa63698ba61a983a60a97f else 0xb0f2c37afdebd6af52bd2af46bcfaf3abcdaf32bcbaf2abc9af22bc6af0ebbeaef6bbbaee2bb4aeaeb90ae3ab88ae1eb84ae0eb7cade2b73adcab71adbeb65ad7eb4cad22b47ad1ab34accab30aca2b27ac82b1fac46b07abfeafeabe6af1abaaae8ab92ae3ab8aadeab66ad8))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def rhs (i : Nat) : Nat :=
  let r := refAt i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r) else prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet) (r-5054))

noncomputable def seedValue (i : Nat) : Nat := rhs (if i<3006 then i else 0)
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
theorem inPg0 : ∀ i : Fin 64, refAt (0+i.val)<11325 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg1 : ∀ i : Fin 64, refAt (64+i.val)<11325 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg2 : ∀ i : Fin 64, refAt (128+i.val)<11325 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg3 : ∀ i : Fin 64, refAt (192+i.val)<11325 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg4 : ∀ i : Fin 64, refAt (256+i.val)<11325 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg5 : ∀ i : Fin 64, refAt (320+i.val)<11325 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg6 : ∀ i : Fin 64, refAt (384+i.val)<11325 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg7 : ∀ i : Fin 64, refAt (448+i.val)<11325 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg8 : ∀ i : Fin 64, refAt (512+i.val)<11325 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg9 : ∀ i : Fin 64, refAt (576+i.val)<11325 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg10 : ∀ i : Fin 64, refAt (640+i.val)<11325 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg11 : ∀ i : Fin 64, refAt (704+i.val)<11325 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg12 : ∀ i : Fin 64, refAt (768+i.val)<11325 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg13 : ∀ i : Fin 64, refAt (832+i.val)<11325 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg14 : ∀ i : Fin 64, refAt (896+i.val)<11325 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg15 : ∀ i : Fin 64, refAt (960+i.val)<11325 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg16 : ∀ i : Fin 64, refAt (1024+i.val)<11325 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg17 : ∀ i : Fin 64, refAt (1088+i.val)<11325 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg18 : ∀ i : Fin 64, refAt (1152+i.val)<11325 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg19 : ∀ i : Fin 64, refAt (1216+i.val)<11325 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg20 : ∀ i : Fin 64, refAt (1280+i.val)<11325 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg21 : ∀ i : Fin 64, refAt (1344+i.val)<11325 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg22 : ∀ i : Fin 64, refAt (1408+i.val)<11325 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg23 : ∀ i : Fin 64, refAt (1472+i.val)<11325 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg24 : ∀ i : Fin 64, refAt (1536+i.val)<11325 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg25 : ∀ i : Fin 64, refAt (1600+i.val)<11325 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg26 : ∀ i : Fin 64, refAt (1664+i.val)<11325 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg27 : ∀ i : Fin 64, refAt (1728+i.val)<11325 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg28 : ∀ i : Fin 64, refAt (1792+i.val)<11325 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg29 : ∀ i : Fin 64, refAt (1856+i.val)<11325 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg30 : ∀ i : Fin 64, refAt (1920+i.val)<11325 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg31 : ∀ i : Fin 64, refAt (1984+i.val)<11325 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg32 : ∀ i : Fin 64, refAt (2048+i.val)<11325 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg33 : ∀ i : Fin 64, refAt (2112+i.val)<11325 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg34 : ∀ i : Fin 64, refAt (2176+i.val)<11325 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg35 : ∀ i : Fin 64, refAt (2240+i.val)<11325 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg36 : ∀ i : Fin 64, refAt (2304+i.val)<11325 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg37 : ∀ i : Fin 64, refAt (2368+i.val)<11325 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg38 : ∀ i : Fin 64, refAt (2432+i.val)<11325 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg39 : ∀ i : Fin 64, refAt (2496+i.val)<11325 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg40 : ∀ i : Fin 64, refAt (2560+i.val)<11325 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg41 : ∀ i : Fin 64, refAt (2624+i.val)<11325 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg42 : ∀ i : Fin 64, refAt (2688+i.val)<11325 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg43 : ∀ i : Fin 64, refAt (2752+i.val)<11325 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg44 : ∀ i : Fin 64, refAt (2816+i.val)<11325 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg45 : ∀ i : Fin 64, refAt (2880+i.val)<11325 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg46 : ∀ i : Fin 62, refAt (2944+i.val)<11325 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inEq (i : Nat) (hi : i<3006) : refAt i<11325 := by
  by_cases he0_23 : i<1472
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
    · by_cases he11_17 : i<1088
      · by_cases he11_14 : i<896
        · by_cases he11_12 : i<768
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
      · by_cases he17_20 : i<1280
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
        · by_cases he20_21 : i<1344
          · have h := inPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
          · by_cases he21_22 : i<1408
            · have h := inPg21 ⟨i-1344,by omega⟩
              rw [show 1344+(i-1344)=i by omega] at h
              exact h
            · have h := inPg22 ⟨i-1408,by omega⟩
              rw [show 1408+(i-1408)=i by omega] at h
              exact h
  · by_cases he23_35 : i<2240
    · by_cases he23_29 : i<1856
      · by_cases he23_26 : i<1664
        · by_cases he23_24 : i<1536
          · have h := inPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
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
          · by_cases he27_28 : i<1792
            · have h := inPg27 ⟨i-1728,by omega⟩
              rw [show 1728+(i-1728)=i by omega] at h
              exact h
            · have h := inPg28 ⟨i-1792,by omega⟩
              rw [show 1792+(i-1792)=i by omega] at h
              exact h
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
    · by_cases he35_41 : i<2624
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
      · by_cases he41_44 : i<2816
        · by_cases he41_42 : i<2688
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedOk (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 6271, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet) j))) (i : Nat) (iok : i<3006) : Sat f (rhs i) := by
  have e := inEq i iok
  unfold rhs
  split
  · exact hr _ (by assumption)
  · exact hi _ (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem seedInit (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 6271, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet) j))) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  split
  · exact seedOk f hr hi _ (by assumption)
  · exact seedOk f hr hi 0 (by decide)

def p0 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 74386061559272005 147989203757504814 72978029312676974 421591770744990958) (.w4 205276899173271794 226801295118245638 184027174702355106 147992738409943854)) (.seq (.w4 423034055992477722 421588151156551393 147286177623912138 69456066031069442) (.w4 184018782576642174 145175222683898670 369339050428401690 172759783178839118))) (.seq (.seq (.w4 327051088846853254 172766754199907921 404695164145702022 369508386767940043) (.w4 80585078042340894 41026066788461002 170515276155126938 327005673851396146)) (.seq (.w4 167831737725291582 284925736343114318 238210394772412070 72976818108436590) (.w4 418066732951576483 120125375732590982 204564119115205646 119006223196555182)))) (.seq (.seq (.seq (.w4 69458346477423334 279444262830025322 167691408258829374 72981083026952910) (.w4 30904736072281842 184863963399263342 420598414346492530 26670559373897398)) (.seq (.w4 404695116704449226 278312942647291591 69323192715514498 167268624509896190) (.w4 88178958129367166 164457985061227926 184019357859517066 238203840641838174))) (.seq (.seq (.w4 422399364165996654 421873504492826338 421298816034745394 26389071879940078) (.w4 146438183438320374 126038742713542639 167693856373018006 168439784920256622)) (.seq (.w4 161079083037699189 98166509498206122 80574332036647038 399628614445769806) (.seq (.w4 184027127371337758 38074628847152366 144890229970378658 72140849966821098) (.w4 399629216030338790 167701583121289890 184027157761437382 98142106565684318)))))) (.seq (.seq (.seq (.seq (.w4 421448388609509302 161219824621520962 422426262253277718 422471595847521390) (.w4 284931894990934765 162908674481783702 88184185140482766 284970425278468134)) (.seq (.w4 114221303246827225 161923451847117302 76637178473157078 369367662114835178) (.w4 422048893556167470 422006386352919057 369377733919576174 422048893556167470))) (.seq (.seq (.w4 422006476680925709 69737764181319586 184027157712930746 420740363038698590) (.w4 14567581347458286 115057434618178250 93100818547026370 326724817403577378)) (.seq (.w4 161219992034684366 226807565738776274 147570525944088654 299280607665259466) (.seq (.w4 69596816225405610 369367644934442282 404695164096025390 300979581043125711) (.w4 94658551769144198 69315341235980970 172760882969905082 204003505751004294))))) (.seq (.seq (.seq (.w4 82379207207225370 252561843525978318 194009090978811362 340237437559444942) (.w4 128150616549164542 118714899747900874 70019827554258498 69456095903942590)) (.seq (.w4 76915367477315718 160937052686190718 184863963198460494 204144157255998066) (.w4 275963380540442650 326728352140828389 412574217260829266 204140768526801522))) (.seq (.seq (.w4 149404141111192814 170375595278935494 74388183156984402 118714401726212354) (.w4 69175402624124850 412574942944626614 184863963198457882 204000031038446194)) (.seq (.w4 298270514344302250 69315543378757634 98167389637248942 133358740166520046) (.seq (.w4 79308088710498922 125052965979106910 196405085687451130 124204744433936906) (.w4 70019432459602506 69456095903942590 76915367477315718 145172920687069310))))))) (.seq (.seq (.seq (.seq (.seq (.w4 122373528983639722 347556206550035694 163470013679734726 376833470633152830) (.w4 195138474203226618 81842292034047694 373449264037957174 420454378250381762)) (.seq (.w4 369378408412678074 74805709791890890 412576849969615382 238203840641832046) (.w4 420598414346096750 422424612965134006 115059280241339630 193871836782209354))) (.seq (.seq (.w4 69457582033409450 204609474219018162 115054148727017921 148410845039235166) (.w4 32305496656647926 238200524831920454 146864596441567330 83107825733272522)) (.seq (.w4 147994031087880470 123499287138470818 119001455651784646 172766539162388406) (.w4 399629714012705926 96900923092872430 369512484244757590 204564213860606218)))) (.seq (.seq (.seq (.w4 374158522132923902 104782691590414650 83107984507734870 70300495065057962) (.w4 69315345531209646 268183846142674890 238203840641837314 89725206285717614)) (.seq (.w4 72978003754160714 268222818748665934 192321860333676545 337985637697785558) (.w4 330391671417144710 115197145512743362 326729675005956190 74247634556229194))) (.seq (.seq (.w4 184866875175930450 149820693670727790 72978003754160714 32299698446179783) (.w4 421018350375604550 382038910860727090 76353723383882702 69739039759600942)) (.seq (.w4 98308148600440750 34137025077775074 359656878514712294 161079082833482446) (.seq (.w4 399629713992520294 420747557120185134 25122455592305378 268222818748007170) (.w4 398217855055374457 412576386044079154 165864252110209994 369370814625160866)))))) (.seq (.seq (.seq (.seq (.w4 98166517758764110 420599625550337134 26670559373897398 268179752999781066) (.w4 32310379000868078 145454872498089014 422427361744454602 165861967187614626)) (.seq (.w4 420599599769784910 74385404196367822 26670559373897398 268179752999781066) (.w4 146441147277290959 26389092986323714 340201485359055586 166149098351562902))) (.seq (.seq (.w4 147285572025520738 118722051040551226 76492944576809270 412574638024630558) (.w4 147992738409154626 72980571962551986 26670559373897398 404695116704449226)) (.seq (.w4 124207754966379983 420599599701757334 25978906474257862 27092733184901870) (.seq (.w4 69596816219377730 184863963411327234 80278585322734 32300505599125186) (.w4 398217812125877278 170375621133937714 165870767575600586 69738357073056334))))) (.seq (.seq (.seq (.w4 184026857065220026 147992738409943854 25978906798002274 27092733184901870) (.w4 268222818861387842 162204926836280777 184027101926202822 26670520720232514)) (.seq (.w4 301789196013601518 147005265339161006 89721078726985530 220196616212526) (.w4 38072224432597146 335458199602008630 385273734192637242 69036297284557834))) (.seq (.seq (.w4 369377811408038334 184019173175667302 172767462687839358 205129405657846918) (.w4 204849627150096058 404693338918164162 69325331609193007 397138358117274414)) (.seq (.w4 202180004205105713 365989575922356166 227936278917484198 96759984684863074) (.seq (.w4 132374768270902330 195560703784586862 335317303378382986 69737536511346350) (.w4 7708627774150 0 0 0))))))))
def a0 : List (Nat × Nat) := [(3005,4460430826740205192443647263751291183089270830),(2323,19997171398642576367693),(2674,344400153155328102432027976615509476614188),(1960,1067172323579095886225688608902),(2995,8722018023957345877144309343543342),(2988,60452083767330143153430577),(651,168383350742145640880629456660884803229816786535153704),(2821,36374650957),(1794,3415603758558519217935380201669835212594885401042367771922712917621313595451487710023500081165920961102697063721654044245422493344955087655937605663)]
noncomputable def s1 := ReplayFast.carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s0,ReplayFast.get4 s0 0) p0).1 a0 = true := by
  simp only [s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : ReplayFast.Good4 f s0) : ReplayFast.Good4 f s1 := ReplayFast.splice4 h ok0

def p1 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 74927990447113 146720955536052654 419902569727598202 162062016368150598) (.w4 381616548207989210 184723586487355850 238203840641838174 25122468592160878)) (.seq (.w4 191901812426605294 76498017034639002 420598453233190838 111401196569603310) (.w4 186136122867288090 332493447998807490 32300342588540046 249740320397267578))) (.seq (.seq (.w4 41448949269996858 93102386180980954 145452196501856950 402168855926742626) (.w4 72979171758648990 163757579262171738 184021458097869402 184863963399263362)) (.seq (.w4 146441860044757618 26389092986323714 76497037781959394 404703483645331382) (.w4 37513681172207291 381753728402034782 420880134352342078 152922695002431874)))) (.seq (.seq (.seq (.w4 340661303375892510 69596816249398586 369367679295228758 148699393502151522) (.w4 172759783336126918 399636371193140358 404695125441188990 14567371857241555)) (.seq (.w4 105909635199865126 91834696793918398 340657828823638370 41450005862618822) (.w4 93105040860839938 98169030391704742 399630311224969142 14575733021453550))) (.seq (.seq (.w4 237638455421636858 235673228712423078 249738679544914874 5840840154752318) (.w4 149397381663227934 376273149384654850 184582832038816934 238203840641832066)) (.seq (.w4 92255728002076782 152352963636692918 404702843514982626 114219885776373859) (.seq (.w4 95498445538789866 153195215046253238 96056658054813902 154602259180094974) (.w4 375569667954642362 72554734669729922 399630310996773458 238207980829476598)))))) (.seq (.seq (.seq (.seq (.w4 397770789035118702 412123156419911502 281972233375679510 147992738379934086) (.w4 45669321442136290 200626922638615654 282015092842631418 111431631665826457)) (.seq (.w4 151505158232019201 145454842199739454 105775756979154338 281970296047079506) (.w4 132365976567876702 118433527843589142 80716765715171246 375139698783227474))) (.seq (.seq (.w4 71633961819390 172905786300107346 151790030634944610 69456766045065506) (.w4 191761040745245718 184863121605203654 147567772920523870 25122468592160834)) (.seq (.w4 404691440211788534 15410929166626483 105767428832694514 151788119318401106) (.w4 415672026734696123 147423668025755898 326019643899187458 172900507878629418)))) (.seq (.seq (.seq (.w4 85922631274927238 71633981867958 238203814853944214 399628764695695470) (.w4 102116461777686023 197245718151760918 374436165955685818 80856292097207302)) (.seq (.w4 238202874220058870 92963332497412206 69458032961194378 74948328361765910) (.w4 404702843467272402 33290216664503971 212130630147758 287750372763829090))) (.seq (.seq (.w4 39905299345900302 35540070678331794 152067683088666866 184718462808294206) (.w4 7676440287707874 147992738536292354 204996270104447550 152353946957190854)) (.seq (.w4 184863967507710666 399628567123009042 34417571564716790 114633151920771315) (.seq (.w4 151506193426747650 369933201882950794 420179023636402370 41453437492997706) (.w4 78463771921547482 397100605247258626 152073116272498370 151227140810805482))))))) (.seq (.seq (.seq (.seq (.seq (.w4 172767462687183110 27096435559701106 25966871932764874 172902088517955250) (.w4 264101032056034438 404693574887219438 78463772222724599 89301288801208246)) (.seq (.w4 126174656636719342 401180257432174754 147992738398667650 184863967507717650) (.w4 152772839459853990 151263231469228286 233837941864728969 145315307271817646))) (.seq (.seq (.w4 109848334888146602 63970855715772919 326447705996467998 52988594252227282) (.w4 492587652284994 331930768635397406 149678393016264542 144057015063221358)) (.seq (.w4 200768149800556066 345019578487346842 154359481954272298 280280660295222741) (.w4 313643455193219922 20338184150909722 46091542468952082 354598231634412818)))) (.seq (.seq (.seq (.w4 154327158243264022 53278191050754790 151364313656266902 147992738609960062) (.w4 200627377952329726 204145368459974218 152775188686899794 153056655105921098)) (.seq (.w4 154366190703548058 238202908548340213 151227033437802606 152212221625041114) (.w4 98556136897582746 133492142926923726 80856347935836538 272824120190111234))) (.seq (.seq (.w4 35537158824861890 151227033438982382 151649147113898202 152775188686901470) (.w4 154359456213045502 147426369565699621 30900720158973514 184863963164902386)) (.seq (.w4 184018928401584226 61714991820805786 318005613114754582 152492421072100854) (.seq (.w4 78463771966638486 95775891997394870 148690481583949290 313643498241329070) (.w4 45530143047626394 184581925409718838 149819572734203010 172902131402215422)))))) (.seq (.seq (.seq (.seq (.w4 151650873742922886 152209889457801810 404696263625085182 102392478098297123) (.w4 89301288682593782 52532903786647626 303364357042669274 152490153416134934)) (.seq (.w4 288162127104903574 102953091382323482 43422074315016866 338405401867653250) (.w4 419749810567455846 19915744071976410 42010142421745682 153056728056661150))) (.seq (.seq (.w4 147992738409813118 172902131402215422 151650873742922886 203581413464934994) (.w4 325987918285313134 144188470173729646 47783300125763098 62849293741403390)) (.seq (.w4 70375229042330 184586220415550622 147567772920517762 34414952507053638) (.seq (.w4 343229165585895622 334325307486182629 11339385823891734 147147171018380414) (.w4 118580128056283374 80570607702126 401883742761848902 9085511551094798))))) (.seq (.seq (.seq (.w4 184723586488141134 34411439173867082 147005922398900422 147989087783947118) (.w4 153899847367040231 151093507396931586 264661542685741278 87198687482283362)) (.seq (.w4 401886139602243074 11611021085322610 45528588220434178 337991083461248278) (.w4 184581732255079654 151087816597509250 153756670388801758 36807507121603462))) (.seq (.seq (.w4 184020478866953010 48487468643291411 53275133329874422 151086210129399958) (.w4 387145996443259102 337982536435171637 62710815653964538 70546995873418)) (.seq (.w4 153757817124105882 147992738409813118 34416545939920454 152499541940310214) (.seq (.w4 172897127749850778 48495202805585030 111539156118611398 58900552380392770) (.w4 118864136892391422 69738533279828854 153758628842899374 4371))))))))
def a1 : List (Nat × Nat) := [(1455,1059731383904962231643233460268),(536,20554608239443149947631692617131216988794429702160),(2928,93698465927743006380040199),(791,8681319497856255651306980148084780),(2988,5792786598684418121777),(1454,21293645655059220309504740214816954091321162351721655654547464),(1084,792320315233275876321804943389),(1089,510074822643786611939602866225),(1661,181106453547004850335126504005726195163209264660570170),(1096,92570027345580105955536991807550517022879447538880860872862048272),(2228,450648862324448560397255180295),(2438,697663087932943052386272577829749029800795701716451884851522915401735),(1092,2748670886618244780898167079698215893446026216181284317762577973700872214652074729041195718915436270706212651997204001635527446608715792)]
noncomputable def s2 := ReplayFast.carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s1,ReplayFast.get4 s1 0) p1).1 a1 = true := by
  simp only [s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : ReplayFast.Good4 f s1) : ReplayFast.Good4 f s2 := ReplayFast.splice4 h ok1

def p2 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 343192851477369105 34419887379515882 184581925546689558 200625806030476418) (.w4 151087335350015562 151930763773284566 404696860607320310 405256069816684835)) (.seq (.w4 78746028678121854 289569295794768742 118864136892391422 419752005089561462) (.w4 69456078739540814 95774787935471534 200628559054705790 204004630971618890))) (.seq (.seq (.w4 146723322136567370 151649245859482090 80197534340290202 53983209924928145) (.w4 102916898797588758 195003345821173678 408361214985835946 238201603054307990)) (.seq (.w4 146725044470616174 59188047983127790 233694923970647218 149827252085925162) (.w4 47639916972148222 271841663606396182 46795401990317158 50174514505123086)))) (.seq (.seq (.seq (.w4 61431915815175010 340234791565983750 85499671601554490 106470356176015638) (.w4 199360285241575914 172902131402216998 151930746647549062 272823471755432182)) (.seq (.w4 184020478837723246 9079459962981331 45670885087192466 412150664509195194) (.w4 147144293360272142 184863967508894846 203582392718004422 148689163255976183))) (.seq (.seq (.w4 153907741571490874 150243288355376850 374013163311143330 70020012261837550) (.w4 233837959060195254 153055516912585082 272824223351771382 14145335240622518)) (.seq (.w4 399628807752057150 27096435559701106 204004630971618886 153487066701960874) (.seq (.w4 151928955530055894 203581421983171298 153339109257708234 188246832824954094) (.w4 144190253504865706 229764277303713974 149396505472997798 408361215046653346)))))) (.seq (.seq (.seq (.seq (.w4 78043376398573206 126173625965939066 200628559043567178 204145952586666802) (.w4 139121191349717494 98025771701700574 288163011802368402 233979070195109166)) (.seq (.w4 152210430552247470 147991681847202006 63130265135459566 51586029849346058) (.w4 194861380193032578 8666653789458582 238203836357349506 139122767655277362))) (.seq (.seq (.w4 14148633848389630 196971157223222510 184863963209998654 69457869798840946) (.w4 69175286648736486 153870398138026722 311388704586925058 379791505042380194)) (.seq (.w4 288169145132847254 98166517804765042 184863963133450746 204145952552327794) (.seq (.w4 151647381814577746 404696263625085158 233002343171138195 20198439064771774) (.w4 123219633193813762 51582409048919618 421589473932020454 238202758260920014))))) (.seq (.seq (.seq (.w4 204145952548655214 203581421983174878 85545558758462574 154041800255415209) (.w4 299421993733000390 89729651584207230 151928955575533886 151086377553039574)) (.seq (.w4 184018945581061802 26670520720232514 172908839978468078 369654186977236102) (.w4 372041678690388246 74385992635846654 62981418901155054 399629731339905958))) (.seq (.seq (.w4 115060037395721127 74391318424258478 152255128293410822 155167975397331397) (.w4 399629713886752114 45810063207892130 172902127092311142 277609473002804358)) (.seq (.w4 70587446197162298 297461478506431894 76493640272521990 45814478498891746) (.seq (.w4 360368344432969654 152213514407193942 399629731205943382 74385404196361798) (.w4 278312822157936646 404696877753637490 81143634008649359 408362039632529662))))))) (.seq (.seq (.seq (.seq (.seq (.w4 147992738609960046 45810063243936122 172902127092311142 400477767005344902) (.w4 74391318347057070 152255128293410822 419331991700309397 205551175778635814)) (.seq (.w4 147992738542065374 92959316593677994 255233428076080366 98166517783531074) (.w4 147992738324360846 419374881172559530 76080241210886265 238203814859573686))) (.seq (.seq (.w4 212129863405678 296043198700790038 14144377791129166 199366847950291998) (.w4 34415957503448606 192329569741089695 392873563149240758 147989925212270282)) (.seq (.w4 122373451659940974 69456877761244875 87470670513908454 69737763375910294) (.w4 148701773260327026 8525147477968610 172903273848570910 74385992635847814)))) (.seq (.seq (.seq (.w4 267899424902545810 196364241923936366 404693574905568342 164311191611157991) (.w4 165021622278628466 165163102955318314 184015724424265974 69457852730643582)) (.seq (.w4 327291255073091046 95778090862843010 408361378136919722 251052845170104946) (.w4 5704882755017521 327849368545730194 378656323485637598 200627373643607382))) (.seq (.seq (.w4 76500100047773118 238204429276481462 184019297692749934 78771007761646) (.w4 69177490291884194 255240064572918834 303927350128481750 164605109162674302)) (.seq (.w4 386399638343188722 160941493518544586 184582832038285902 149819572734203010) (.seq (.w4 200768149800427026 74385992618021682 141235104489900038 186833077043011386) (.w4 148976371657937494 341077567206655034 47785241360279118 164882143192492774)))))) (.seq (.seq (.seq (.seq (.w4 25122468589016174 74385039354823414 93382985126184966 147992738420173170) (.w4 184863963380782758 352198114485638 404695207188694458 53974306729795007)) (.seq (.w4 160241761777026050 148975070486799794 261710347027032330 184582831761730278) (.w4 194997736637666434 147992738420173170 184863963380782758 160277165178162894))) (.seq (.seq (.w4 255794824012568981 170332440542124334 369659492406731630 172766857063242154) (.w4 51580300230464646 157982256781796754 258858481391965294 149399073929243030)) (.seq (.w4 340209126233018062 34421747117000190 80866157653988078 205413418873720006) (.seq (.w4 160234550524711374 139130330991627650 128425451467509354 69456061545254182) (.w4 98167389664381686 194999965710757582 119981558881392034 160939294520453674))))) (.seq (.seq (.seq (.w4 238203471285127174 27096435559305326 25966871932764874 184863967456210610) (.w4 404695327201892006 14148664120218079 227083650608733454 98026669328500686)) (.seq (.w4 149396505473003214 184863967459874238 160411168173525058 79648378924689) (.w4 35536390012345670 147003512932471298 306036475464061246 147565590941207930))) (.seq (.seq (.w4 122376187634452982 196968113046491670 159106400296807083 409338796784160206) (.w4 147285198275282886 102389342510715406 162203161608269446 155315339906318498)) (.seq (.w4 199362918057323614 196545771707109846 162907484802979290 11612232211305582) (.seq (.w4 148699161616384010 184863967508894846 105766376625967619 162211252265126354) (.w4 103127767657811074 0 0 0))))))))
def a2 : List (Nat × Nat) := [(1096,11300052166208509161586790361772608574627005498671975836680208),(2127,8742297964632869628887033751666765),(2212,11300052169950592983167159673260457155908480268667966235844624),(1089,43526458209938681163685937),(1670,2698708709543305242638534441074854072562098315),(2793,2832496832225439032999528013734918367385993246),(357,1342621008041738003746831615863433025700510933001458630688),(2979,175118498573097421172865531042618016504307223418642478),(2791,42013013322962129282916381),(2745,2509115622533876450713787215741090263328718864),(2937,1342000151231551054234720223372),(1783,29842946048612160129865897103226239029669713215822265701943361974062415188614651668660231),(1903,319899822736985866508959316263404705423409),(1138,517464585046117214203983383362895463695834315696559806706741136271631227945678072300930465799),(1642,25512654927902435533712637259530898645044450776418966611435564),(2661,667033534604019730764758019657961403965613),(1143,34397831325993774094322122490770890801),(1139,175868431678828589291671377875496276902728038359597085),(2730,67639436091345069600259935369178922702154623716922881039411781218416871826546193881743368),(746,311736036856155420104274209013776039346192),(732,67390971825478058685898830430482547172219623365935362020704740072470799609352121299042336)]
noncomputable def s3 := ReplayFast.carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s2,ReplayFast.get4 s2 0) p2).1 a2 = true := by
  simp only [s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : ReplayFast.Good4 f s2) : ReplayFast.Good4 f s3 := ReplayFast.splice4 h ok2

def p3 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 419198336539233137 147992738335625534 200627369362398738 204145952586666802) (.w4 161923383141533762 156856902346018198 400436546386728046 14156545219037794)) (.seq (.w4 227088924828570150 69456061571206522 105072997249657354 204145952552327794) (.w4 160375309490391106 404696263581569558 326724207464714711 205972971551009102))) (.seq (.seq (.w4 161923451926811094 204141996899504490 147992738409158310 26389092986327106) (.w4 404695327524324066 38077954154467807 184863967493957090 107457240995500539)) (.seq (.w4 114213413318372398 172759783249619210 162765742255838342 107492683067364462) (.w4 397943161941856065 147992738409943854 308471094868618287 5700712547427613)))) (.seq (.seq (.seq (.w4 304064608705118210 142079667813556662 397940430237409854 84654649510137386) (.w4 76221790473357270 159950824945158394 270853799785073646 146864845653087778)) (.seq (.w4 161076793622073734 76353010339485086 69176506472402046 81704428068872398) (.w4 119137473034390354 70021201958078398 69464625779641070 192324858353879782))) (.seq (.seq (.w4 238203840641837482 349667257015798354 147991085047550538 70584597638917358) (.w4 232010188416813174 161083072770934906 147990496590500230 399629714006280198)) (.seq (.w4 233979590037248451 69456946367636550 238205279485373926 164743901052735970) (.seq (.w4 184019233221578862 222581218206657630 147426030346113694 248762687238635898) (.w4 118432170648469514 149405503620457862 89725790427091758 184026461737658066)))))) (.seq (.seq (.seq (.seq (.w4 119000544071880814 360360449974930730 232011678936801486 162765742176144118) (.w4 147990380450746954 184863963399263342 26670520834527298 153346329097077486)) (.seq (.w4 118574965547766239 295489354130196406 172759783295227274 194325492598903942) (.w4 244923356557152761 15420704420990050 34415064276468610 80856012941101014))) (.seq (.seq (.w4 172900507855554998 72273792101192838 308473585833808402 155587992829495413) (.w4 349812439876971658 327152901035329462 95774190950354602 295489809396733274)) (.seq (.w4 157844362594816814 147996139938452102 184019233335216134 70582175336475742) (.seq (.w4 90853892766927314 231734223959691878 115477435076520246 159957881550735610) (.w4 377529276747689098 418062884909945158 101827238652218230 96055446843885550))))) (.seq (.seq (.seq (.w4 85923232505203362 196827388509358206 206826355909265334 295484595422566130) (.w4 184863967456205426 349665126800101766 162768834552598638 404696263807668810)) (.seq (.w4 89306992456147151 5706257196585202 31596036680253642 41730084791718214) (.w4 77053785612560810 118432170604825266 295482916296140178 169382659245017094))) (.seq (.seq (.w4 161078872381919762 399629731205943406 200627373723947822 159777150491366194) (.w4 209349739361669362 31607808946672054 51580300258514046 51861783793960234)) (.seq (.w4 51298816909443234 172902127106072082 166673399089140870 159669405972242654) (.seq (.w4 337987157964952158 5701442384232826 338404856266038930 172902127106072082) (.w4 71253381984228486 81561074746200522 96196184332503022 149396505502223010))))))) (.seq (.seq (.seq (.seq (.seq (.w4 386400415880122366 147987738982418438 267897543777259558 420598663466652130) (.w4 25122455592305378 267933462509454082 409345067351878565 92966098324627702)) (.seq (.w4 200633485382194302 72274341871031882 125897489576300674 125927137707756950) (.w4 125894702376751537 87468523208518154 77328749239954 69457651008604286))) (.seq (.seq (.w4 184017188839163822 147992738409813118 200768149800427026 72270970332844850) (.w4 420598895395016086 25122455592305378 153337962616128258 379325643960549814)) (.seq (.w4 191193988980083078 126173827992595450 204004630971486318 396144579889530946) (.w4 164491958558200241 35537201642023033 89300700326988510 165484344752410646)))) (.seq (.seq (.seq (.w4 95211825096762189 304071389228276822 35537158560354398 165441785998283194) (.w4 132366526311631374 76493820725766918 238210815572519246 199359224385441902)) (.seq (.w4 404696263588643254 255239897119133363 95917625726536274 147992738409152950) (.w4 204004630971620882 122373451659941546 160938233659337722 25122447001988786))) (.seq (.seq (.w4 26674433549730562 65240949526335554 211117021013574 289990524645085598) (.w4 28080124813181786 272258791065067062 296604434957147794 365851595802083330)) (.seq (.w4 37517667080807590 156575255434822530 184026354299375982 147992738609960062) (.seq (.w4 199501469455556114 204145368459974214 420598663466652130 25122455592305378) (.w4 144893713314808578 43424835224579310 338410612640387202 327854367942711146)))))) (.seq (.seq (.seq (.seq (.w4 50033742669226370 634244305454386 41026242762571778 184015316178380918) (.w4 199359155900716158 184863967508895270 401173174791376918 11472027337534603)) (.seq (.w4 15411762346787974 70025929598406754 406102281221114478 142500055008354898) (.w4 204144311793816298 194859752207618750 238204175836059046 184019435207725166))) (.seq (.seq (.w4 309177427861515358 10635256027087441 36671944807095874 80858508415795270) (.w4 167835087848409330 172902084156395518 11612769094538374 51580300240028222)) (.seq (.w4 338404873446425886 184019465126875670 157943521783260550 339117365706033442) (.seq (.w4 207239248245624926 168819739318616878 195847607628666282 399629267368090226) (.w4 184863967482948138 130820058968171910 184018782448193150 207283486255286590))))) (.seq (.seq (.seq (.w4 145452621798379785 126879271921327714 139971491677799442 273949848368779658) (.w4 118294160565408494 132509497256119322 11621157525459662 149403171186081802)) (.seq (.w4 130539219629314582 404696263573315494 14011478395096091 190500665540022310) (.w4 273953580736910642 172902127292584654 51580300230464646 338404873446425886))) (.seq (.seq (.w4 170366721977946262 273809300018892414 184019417994169494 265365217137241326) (.w4 255372993856995726 145315882868082930 203299741011844187 342102050148918778)) (.seq (.w4 153478669922801917 342067286821510842 148978424708665346 82828304990408586) (.seq (.w4 108721820795604246 141796479369284622 195847607570600686 172766857115409010) (.w4 255168510 0 0 0))))))))
def a3 : List (Nat × Nat) := [(1141,10396118879871848533470769517437768043050443913541009512136720),(2827,3126669578991552501886434088622751810636461612552210997325),(1648,98742025510211283802246925438969890887804897852738720444396666896),(1143,495231329199103291275266760753),(1380,4442357794948686422388163245858893),(1150,539783871986477215849581355034),(2666,8113520967677318342373669747130384),(2099,98742025553121158946480663102564560950967193902377811299319250960),(1144,12053298257942494765471038577991482693322603364496668725936144),(1168,4056932583498736611868085242273817),(1175,11871677790025745070617294228550194994653888608822259006062036921379659783),(679,669746816666539111571618874295676640002092),(940,239668683603222942420906764527842963180597741326455834010331554902505476295554480404577446699537988124679),(2814,306287364438014567193218811897810742812697),(1704,104576031423285595375886365),(2850,23097932854995646644775959914264895513),(355,21270102331921310305486396459342569484),(2196,39050616131165659422970380712648745024),(203,188589250508213713129910031364225483007205209214132282),(774,50424594403692701463100648020015890400936246902842),(1814,20088478908494202385985279639982361582449230353629287364681735),(1946,2497700686586861470489026354459864374978581352864775063681630648379461120687914311449953035183179286392686849207749287969569026942582568886898581508)]
noncomputable def s4 := ReplayFast.carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s3,ReplayFast.get4 s3 0) p3).1 a3 = true := by
  simp only [s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : ReplayFast.Good4 f s3) : ReplayFast.Good4 f s4 := ReplayFast.splice4 h ok3

def p4 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 200627369288474217 11611248835892018 46093101542211730 149403171186343954) (.w4 130539219629314582 273807040667519110 70019905046516302 147994168645454874)) (.seq (.w4 168819739402900174 341466589578073198 166985942838871826 264097189096394822) (.w4 276762815684348958 314206830267142538 331930562461106526 145313713872380498))) (.seq (.seq (.w4 98454396722156110 197106179052472262 184581779502599806 373314887475991202) (.w4 204003505751004606 379792308057871054 199364966753440558 184863967507846686)) (.seq (.w4 65232442202325370 634725347426314 51721042031609282 197150387131327890) (.w4 136165463593394561 241299618866204634 233558833508976138 96198044280761374)))) (.seq (.seq (.seq (.w4 20197820324976738 135886209043071642 69456490976837646 51581868170610054) (.w4 197108794710499002 373316515426150946 379784156150303342 238203471296139414)) (.seq (.w4 399629267368220326 144049309857816486 172902092746200610 273808093004895366) (.w4 113369250328416846 184019417943052938 24281899682868462 119840147094571010))) (.seq (.seq (.w4 378660206293094530 69176403341152010 238200739591686086 168826812999603882) (.w4 144050435139248038 128751967823663922 55662254629789377 184863967493956998)) (.seq (.w4 374012231238853943 153477347150725530 137995308568612682 82263568172256278) (.seq (.w4 372051754961012670 128712879466287234 204145952552327794 147427009812697806) (.w4 164882323572329482 157982269880994958 200768149908689074 113369250395263794)))))) (.seq (.seq (.seq (.seq (.w4 184723586487358142 264388197798227182 277184603254624002 100840624766787190) (.w4 169384836544401942 147994168619117662 184019087260854818 82087651942273202)) (.seq (.w4 335170866523613814 191056958062400022 184581805444499746 169382083615593602) (.w4 172902131402222686 273808093004895366 113369250328416846 157982269880996542))) (.seq (.seq (.w4 387206526696625262 153478699967128954 415254057736412666 204144183065908522) (.w4 285068934849172174 157983472279425134 785903140181102 245376783806038486)) (.seq (.w4 161216598944851346 101125080453424506 196829617657811010 276766681272489430) (.w4 136451697617604170 76494611060690710 184729535198726070 169383797275695730)))) (.seq (.seq (.seq (.w4 270853786867674206 172902092746200610 164877277017871494 166988489688550542) (.w4 168818966083734666 404696263573315494 153474972247697943 184018704955286950)) (.seq (.w4 339075581079655218 315606328357367194 379510206234694378 184723586467696070) (.w4 200768149986939598 273809282745701170 113369250328416846 404696263582618302))) (.seq (.seq (.w4 378662280907492807 100844640478506522 147987683448129454 145462722321427694) (.w4 135180571760077346 124062941705602998 285075978381103498 147428160652775534)) (.seq (.w4 168818068543441930 62526416666170478 146720779433223490 146589508009132882) (.seq (.w4 214398337352546 45672435509690378 118433918736729366 48485699038422118) (.w4 372048013820502794 405969747191468778 184722392423538814 169383797275695730))))))) (.seq (.seq (.seq (.seq (.seq (.w4 147145560499104862 200627377952200226 166988485335782986 62700348645248138) (.w4 113369250539831298 184019417943187046 340139675298501758 29913057849840357)) (.seq (.w4 107876214821300614 102252191478513670 139404693541815570 327851593428175894) (.w4 277327157206648750 408355816436345354 204145952636343422 199359143015813838))) (.seq (.seq (.w4 108442733942871590 113369250328419942 146160440869982858 168819133705816882) (.w4 161188073222640750 153483274420814526 196545904888458738 169383208836079306)) (.seq (.w4 108442733941566558 146160440870113870 168819133705816882 74388091869434990) (.w4 277323648296357274 118012509503038914 71004397274073662 100841256098662326)))) (.seq (.seq (.seq (.w4 399629267368221298 184863967459876774 340378174800333834 147425978807160262) (.w4 184019417943187046 331937790066928878 387802164208010522 340382667382653466)) (.seq (.w4 199226110498508230 147428160652777030 170506918302260838 404696263592709270) (.w4 13444869217619399 387806832825408886 169387868732326578 147994168619117662))) (.seq (.seq (.w4 184863967508895262 404696263589043814 14011478395102587 48496780309237798) (.w4 337563837616820970 76493756366130474 378656332051318702 340378175039940942)) (.seq (.w4 191194336875057546 124064522126824742 113226769233023726 238203832028302478) (.seq (.w4 399629267368220326 184018782448194238 184863967507584546 265365216997649646) (.w4 297423885854507406 326585080738548258 100842982785879738 416663746737048614)))))) (.seq (.seq (.seq (.seq (.w4 118443264615842906 196404364177900898 118578418576859650 69737536545951610) (.w4 184581775432296970 199360882295380594 109426474676459038 285068604019385802)) (.seq (.w4 399629267335319662 139931163383239790 141797067829481270 148972149853856146) (.w4 340376530040333702 135182650645221966 71004397281414426 312512414248667062))) (.seq (.seq (.w4 190490649433278714 238203836321043762 200774222856263338 100842196592431922) (.w4 168817956757118886 190957937591391342 387528570569040133 266488871677398426)) (.seq (.w4 71006390178358338 135181958978275454 326619865531617442 117449022552082905) (.seq (.w4 317119454797171170 170086419730865458 404693493275496506 138001123989432923) (.w4 9783383901146134 408493474433143178 408356233006485146 147147269846796942))))) (.seq (.seq (.seq (.w4 71007700157665338 200766152564869246 145316488453231410 381472748426174054) (.w4 170090791716981478 100841256012549158 71257891905409726 69174655575199054)) (.seq (.w4 144050010090703522 71398629393762906 298717494524317594 109426242903149906) (.w4 170477820953170622 108026551552640090 184862477285397298 192048898010059146))) (.seq (.seq (.w4 147147269789001990 70301706251866262 71848624666642430 279298577450338282) (.w4 119990032568879846 404695799960899582 203440027415388459 149398820516859710)) (.seq (.w4 220324557358665535 340373879730144706 157983030051939718 147285125298066122) (.seq (.w4 137300696605463890 130256314566778470 70019234862927146 71848607436179406) (.w4 298761827154069502 0 0 0))))))))
def a4 : List (Nat × Nat) := [(2381,28913528477730473354592312770274107423),(2398,2452160500355915204739445549994650570141264577369483878426),(881,554657590938329580323411173440),(2418,36540228477996394487692282340884322506193412284445),(1356,4543754983757353665641926103769152),(630,6066151180366355392989492015388744458959323168),(2220,22016366377545994938905495123070991643845400789056),(975,81424382987725986463166283563006386346),(2122,3296007758151565780601930014915385183299366079147917620519725406331296474113087146504043490549770)]
noncomputable def s5 := ReplayFast.carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s4,ReplayFast.get4 s4 0) p4).1 a4 = true := by
  simp only [s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : ReplayFast.Good4 f s4) : ReplayFast.Good4 f s5 := ReplayFast.splice4 h ok4

def p5 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 132508007024363497 168819808132075670 312512564507643902 399069666503666926) (.w4 135321270646413002 196544474615056374 170507936337533047 164874545539390498)) (.seq (.w4 22026136594751078 69453965627166466 337991083757208858 69746779364592974) (.w4 2475466873706614 109709693432442498 144049971526831146 312512564507776678))) (.seq (.seq (.w4 184863967508894846 170090371044283082 277046948489964782 273809815277208090) (.w4 23576860306770942 69453965601213158 71294861576046590 148692813926835302)) (.seq (.w4 147145440131755398 124065729125880342 169242471347852870 411591975441343390) (.w4 22455361509240046 344322694146101994 13308147341660910 340374287771698658)))) (.seq (.seq (.seq (.w4 157977845711568966 327860574158128406 184581706504284414 172902127105938978) (.w4 147848053745849478 145315852692686826 18938982719358458 69738425774838350)) (.seq (.w4 204005219379521870 8660175881612526 210051897833106898 142506450353066734) (.w4 149825564374274794 135321433954390550 98313659132354150 71289802253603518))) (.seq (.seq (.w4 108020607324456950 109153276030553110 124072656807073450 170090371044283082) (.w4 220301915730677846 69747986416735702 172902131317025102 320816269576311938)) (.seq (.w4 204004141342728490 153448164198127274 345018693720415606 184863967358556330) (.seq (.w4 338404864856228506 392310217985526815 170091242725511918 184722525649178738) (.w4 76637204010047050 157945978504548102 195136966466406694 2322909783599326)))))) (.seq (.seq (.seq (.seq (.w4 399918104111291986 141805558833688194 147989989615931574 135323349370475646) (.w4 204005219567601598 170092810351349034 328694007540591854 52857447440131174)) (.seq (.w4 45952132164945334 23714281820454930 55670131648823958 53844873424864346) (.w4 382465478416600094 148130602550235874 199219547806701222 184863967509026374))) (.seq (.seq (.w4 164882323758191126 2322298836856046 134760828900151362 69176596790582614) (.w4 141797067813228438 5278375478366958 196545904747806734 148701618609792102)) (.seq (.w4 162911998783728246 168819808041241186 147989925173730834 172902127105938558) (.w4 234513378397590662 146438097658514842 321385820905476134 148131397100449110)))) (.seq (.seq (.seq (.w4 199360285242757282 38496137805764126 340376130437819087 411028655125008422) (.w4 33574985703162850 62003305390997510 194862724500881678 135327614316909994)) (.seq (.w4 69741689761237306 38503469474590214 204003509982532258 184581732275656362) (.w4 172902127105938978 146160316349879430 141797613139067418 68445371226328762))) (.seq (.seq (.w4 47641540389176966 111258183660144138 236898257553264730 148271413034418242) (.w4 279162036261425418 141797591693860082 147989087783947962 411167258875043059)) (.seq (.w4 260722607598409518 187255800407852758 271137001338770226 168818944601952366) (.seq (.w4 52707792680103150 11331092242040374 416519307810242566 34974724314704590) (.w4 208788885420179526 168819052218487530 399629808518369442 146161523257579082))))))) (.seq (.seq (.seq (.seq (.seq (.w4 19212310109032630 69173800680359650 83107825593559562 135321592706960106) (.w4 90294452590938598 204144286311974838 170085771088041638 416379402652593390)) (.seq (.w4 2463973483680010 157986311227247026 256357207330857030 172901156512538214) (.w4 147993743383663750 404693274251430634 153486783476574927 410752747302094914))) (.seq (.seq (.w4 146161591990430414 149404197700177670 271136997061759714 157978898115268718) (.w4 62980426903825646 38498186525082934 255798736803270794 203299040971661446)) (.seq (.w4 385556158470362410 168819438385300814 132649543270601522 121529073996727506) (.w4 170085814131689406 147993743450117802 194863599660281070 260718398544613642)))) (.seq (.seq (.seq (.w4 273676581127657262 19222433462159062 184863967496442018 168818944601952314) (.w4 378656323436873210 139403482328010014 69738146422001414 370212082769144142)) (.seq (.w4 271136997061759126 90330633488896110 410891453494792937 147993743450251010) (.w4 404695207030755262 72130232919436703 145453261657543050 388928433747067570))) (.seq (.seq (.w4 273809218157872198 56375618372833342 70375198753718 149820208231417762) (.w4 199366847989224650 184863967509026334 147993743383662774 19211992208052374)) (.seq (.w4 265327449464047330 153479052219451458 298012372609729506 9500955499757926) (.seq (.w4 55947616494751778 33426762002138582 90285012187939186 167830041184503714) (.w4 98309389891743134 378656340640729218 149394486754617678 399628670334866146)))))) (.seq (.seq (.seq (.seq (.w4 172902131400906274 146162111697065094 147993743383662774 337704634171763950) (.w4 135328323032125506 170091242970351550 132651312814954058 18655105906224366)) (.seq (.w4 294599317842499102 4443592629883018 117450117829820482 184722525516406926) (.w4 9504107783722526 100005648524578070 148694308414229670 288309391796178618))) (.seq (.seq (.w4 284786046697021218 10771170429833254 34974724218235186 61577472600506438) (.w4 135039739762903314 73537779459362398 249177834200960278 75227050214763118)) (.seq (.w4 9500349700705446 270853692620738594 132649410090571434 5137272681596674) (.seq (.w4 338404864856229798 195847607558934614 399628670491763090 172908543741728330) (.w4 170086406662722694 148693672858031782 145459930589277422 2334591980997010))))) (.seq (.seq (.seq (.w4 98450556904474566 100001590099648694 75087322086836842 68899348073876650) (.w4 132650234869779794 184728246493322778 172902131587551394 352000627381382)) (.seq (.w4 148701695919588794 26811132837211374 21885515102624810 36666524500820542) (.w4 157984034807154186 280710371915404010 302667266963739338 146301079603057378))) (.seq (.seq (.w4 75230417565977186 144190708789611706 123218988985944374 256500275635399918) (.w4 108726678586990730 70300623929150850 98448881793828806 242001162935536358)) (.seq (.w4 93524521492881706 273526806944745562 298754560142414498 170084899338529057) (.seq (.w4 409523257110501030 317154105533868317 74947108515679630 407936811236699374) (.w4 145457015443368442 378555177037277702 0 0))))))))
def a5 : List (Nat × Nat) := [(2220,1477500821446213522291927165417686588110327600551855456320),(2717,20691779493057958729597299690773703091698649733220170289389599),(2919,23295369889686914479831884699751171683841844183085),(132,91277957930338938349936647),(2148,2843673082236806943299306046936323149984653357),(2122,22016366377545994695432385447772298581444972093470),(2909,37222805959840381597347537583182774330),(2632,329428559920323137332392371214768544030859),(2689,3371878700177587833693927147456300109284619918509453932969372511858933713595671396697389539760278755688030697358530009801404253857243636537736962056)]
noncomputable def s6 := ReplayFast.carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s5,ReplayFast.get4 s5 0) p5).1 a5 = true := by
  simp only [s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : ReplayFast.Good4 f s5) : ReplayFast.Good4 f s6 := ReplayFast.splice4 h ok5

def p6 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 130256353313893741 193023834030935918 70300512317805938 71857790145595310) (.w4 133350889849554942 317163253756400350 270853692620743038 4859946691268666)) (.seq (.w4 370496122067419138 80998962496213706 404695838414409038 228780892732302135) (.w4 15702969678372334 193307761390200090 317156330270430590 48906936491511922))) (.seq (.seq (.w4 370496122067419138 80998962496213706 25830519761866062 194011818510848266) (.w4 337986243058928974 209633764274311298 169941563037789586 93522923888775842)) (.seq (.w4 21605676352214314 337991242483040258 74947903155673434 186266707074850398) (.seq (.w4 51580300240038034 327823947710145938 11752982786539778 274227170389983246) (.w4 416512603237319974 34985972521178282 87054333573534026 184585482021179430))))) (.seq (.seq (.seq (.w4 200627369362396290 2326577513960242 139270509377196746 170085792693037338) (.w4 271137001356595914 321344551832199078 83116252565541046 69459905656981634)) (.seq (.w4 372050848722651070 204145952552456930 82096813107519074 4015839538516058) (.w4 195280530165662094 82968449758597258 135182478651099054 13311364603517038))) (.seq (.seq (.w4 45810067492373106 148272624381920538 191479187798430434 199219998760050202) (.w4 285069424264287814 168827324197830722 190633899559552506 97290470370512950)) (.seq (.w4 382492047125061950 36381480463179977 413143003972309738 35119201713623434) (.seq (.w4 150669564092813266 135467737660068590 408362430417012678 149816699351274210) (.w4 45810063206581182 132931722621690982 69737961935384031 166997638156593406)))))) (.seq (.seq (.seq (.seq (.w4 164878887617112694 24277996424991050 145452621577916482 492742274654054) (.w4 144050010104988954 184583446018072082 172902131402216990 273664117108446342)) (.seq (.w4 167831097845952058 149398008852849330 190634762942879030 415215528852262966) (.w4 14010941528411226 132936369737109254 170508666265340698 410895632461934086))) (.seq (.seq (.w4 204004832832458882 146161523257579178 168827324197834914 285073319794902522) (.w4 271136601873781450 404695103971857722 99998042246386379 271139470917840390)) (.seq (.w4 191197708484809442 149397304391046442 170335820747313854 69747947534622634) (.seq (.w4 271142103932408526 149398661600449250 170480806198186686 54959683725632090) (.w4 137435356486905214 140820460842065834 69741539443412818 371347156971229902))))) (.seq (.seq (.seq (.w4 187253120347477334 146020335018519950 191479170618692918 147146196027904058) (.w4 341793408677293294 273535715010351822 145464716339511694 406919670451344682)) (.seq (.w4 113934909606047018 131382678317239998 353467401195032042 139411814869046614) (.w4 370071353917771602 170472516911305442 262417552123954730 169944750019380726))) (.seq (.seq (.w4 82550888840899962 406806531574013394 137997404831814450 169379695578388030) (.w4 192188372965074750 146020335018513746 191479170618692918 147146196027904058)) (.seq (.w4 271107994408135970 220020286136849098 408353552765886202 279059605352813978) (.seq (.w4 85359440703594137 92678026311182878 76915367471417262 155868239669660347) (.w4 158121237570327262 5700854260076879 309526317594518158 104399301424253846))))))) (.seq (.seq (.seq (.seq (.seq (.w4 169803140639826829 165765772607951462 93530731965254353 159918008251912786) (.w4 126773838976981858 70020523372779893 140706596934322102 159421521692791217)) (.seq (.w4 139128445672171781 204145952534105518 37793037643525358 309278568983007678) (.w4 140958003004249750 118575455089921602 98447984145663942 132795486474668774))) (.seq (.seq (.w4 404693703771232882 198941680553861931 320252443368661407 110412728004189934) (.w4 137019366432934662 124458547729206918 119842156897968018 370215883869587714)) (.seq (.w4 124626879501511054 238206701020579766 204002019608307410 137196217076618922) (.seq (.w4 278320209480976853 404693364403801498 98168648118864355 131241356725522018) (.w4 93243145270791882 72843317882556107 380450839492759550 98171259529931890))))) (.seq (.seq (.seq (.w4 93242982319458230 74946210875379774 187824500160179438 150520090319726222) (.w4 314201232756675782 13585572185315330 644084051804830 65515420395962382)) (.seq (.w4 227928122695944002 350799466351105674 150523573620904066 145317527810152102) (.w4 323354405042488378 20065561260139530 344883075811180546 172901646056626030))) (.seq (.seq (.w4 157839139882602638 49470389130826126 396247023386395195 157005331994712234) (.w4 74382058433089734 369510035985475370 45389105179070594 70379484414102)) (.seq (.w4 121960116823195662 13440827434800466 12319342914240886 200627416742701074) (.seq (.w4 20060652111468062 144049253920867710 150523294461271570 158123385163024242) (.w4 4257922506233366 182752037735039110 317017804983412315 77065154477762698)))))) (.seq (.seq (.seq (.seq (.w4 118432707519254290 120967567173027790 404692913454255454 155029891975515507) (.w4 70725185779732886 387524778293924942 76635692181555314 69741539553777258)) (.seq (.w4 270860680495305094 144471599679738258 193447420947925002 404693703704121406) (.w4 150663370510608747 129552962138607450 143767310883293298 149397416016414850))) (.seq (.seq (.w4 145034566986403831 190210677965131362 150284803508998142 297451660283678449) (.w4 76493820786715398 69737596725954486 150518754577289206 345723214438274666)) (.seq (.w4 149395706790094578 146298884833880426 72415624798605410 148833637139288194) (.seq (.w4 74280280562668922 127442393663345033 144469353351811110 135180692018630818) (.w4 410180103674957351 100982238270001510 149823322204082242 200345091213694034))))) (.seq (.seq (.seq (.w4 410225127638892550 93384127824466281 407828127957846638 407792866326817029) (.w4 127439915391716782 158261571397037450 148693698556792990 185287064738272866)) (.seq (.w4 122658586066096946 198944635496764770 353280407831978 74286559979439546) (.w4 156575246867179189 145454859329802618 327292186873240046 369517049792761810))) (.seq (.seq (.w4 69457710864207466 308008801575964198 353400690378814 185286768311866722) (.w4 345163966705632698 201612617682458218 198937269667572830 149819465326989470)) (.seq (.w4 404695185537308066 202066943766599267 344631661228926529 189370655031106289) (.seq (.w4 50887302054127346 335449850047038726 185290917462746482 20021289813087374) (.w4 15133852130021046 363737578739761723 41448695945953410 45973642))))))))
def a6 : List (Nat × Nat) := [(1622,2497981583986683840122450741420357208582234142),(2596,3488918631198383937252742519930897),(2717,21742446355578421173303573607163869448837960146990),(2890,37222562553574026519833258920897650705),(985,1477500821446380802384237914675785269381267906290143461448),(2888,2497980221693553381036934996541532743645110289),(1982,328071086194745828696099055285569938612301),(686,2458294225973581139802529587399621258618684717146192265246),(1107,25944330424299997948347740370114631037733988376588),(2187,1739596976809847971648929186363429020210765836),(741,6021884532804085290423567158189222439819894965),(1177,735052452977051919862070898347215367503924),(1172,585328045358136342591970261723715468230702),(900,389325401423438868014137619955875754278919),(999,18853558844912945397894),(1132,60452711159277437565001787),(988,10993699906953102037145924230832252),(1135,495232237184942736195103219770),(2250,23386869886714557933133361242886176698487901610108),(2151,900814493138903084),(970,348491518001453009265348917656253965123708),(2659,10993697427445692447563598964039819),(974,347129889829839831769581696993137582497869),(632,1833375938495648172781574529597959467075981516908232333162694363406368),(946,5172596342713988217098817537949835),(517,329432215256734343616569216706499828727947),(532,329432215763811913961753510415053758759051),(313,5887570978087734637702083130173528533058707461),(2454,5517077886312143027900091014905861),(860,1483636042910682592379079005730691757842297033143268499532),(1067,405604157992892108418488874119243586096445784349958218),(1432,180359169647189999955090409955955431614544563814391836),(1435,1228112992421590472047761825937),(2448,3911002510040951529479),(1345,89688435546679730972423095209990039974055194204345472808128692231),(321,304911612204711790698913897121009002618885),(142,22016489031644919427960950150600310178174596276252),(350,14246107677234217999070989189795759761114379071454517942744944085854912519)]
noncomputable def s7 := ReplayFast.carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s6,ReplayFast.get4 s6 0) p6).1 a6 = true := by
  simp only [s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : ReplayFast.Good4 f s6) : ReplayFast.Good4 f s7 := ReplayFast.splice4 h ok6

def p7 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 80309448672633 3319453884027698 145319722525593610 69457654201418158) (.w4 190216506235756054 72411707760250878 327258116208397710 185285368410609218)) (.seq (.w4 380317820060635954 323630692893003238 120825283404308958 310820871299334146) (.w4 128567632086110570 320822707748804214 158263864994633166 147991333973594110))) (.seq (.seq (.w4 182752166408949058 404692857673418818 51582138475125651 200491511076429362) (.w4 263118301667565107 69181183685104030 69456130491616634 320822428453634626)) (.seq (.w4 399766238116118542 41447592153392230 333065503247499270 74381972470176658) (.w4 185145820625834182 148691632834810674 119420154945671570 37792480379343238)))) (.seq (.seq (.seq (.w4 359058994665820538 72409839404650522 335452414142515266 185145820625840382) (.w4 119420155107283762 371338730055337010 123358536766525818 157843318821169414)) (.seq (.w4 71753285046440338 158122629358358941 136871204159819362 363777414410604694) (.w4 223816972485075301 156856494237877246 126038300215284106 158692987954728758))) (.seq (.seq (.w4 204150827350040934 371340422270752086 69739391997380550 158265531554794930) (.w4 129524775452611922 158686081646923574 407514964902351246 241834626657226850)) (.seq (.w4 158120649421816394 377391752147702154 41447892927320474 71032338581106) (.seq (.w4 64819197607346190 122100871551846210 202738547535448074 183041226456895686) (.w4 37792480353129546 157426213084139670 369510040280698478 158264122651379970)))))) (.seq (.seq (.seq (.seq (.w4 404692836225979730 130995413971282971 35967995649923265 318282397735260570) (.w4 360077274126943822 172906684067688038 69739391949155354 369517608063013014)) (.seq (.w4 144049649169008898 119420275206461094 404691801101898118 140247044023552259) (.w4 295948103957815514 12174241594547753 338264509795074402 200200780143207258))) (.seq (.seq (.w4 71249868575807038 74137867965499450 271667752899256709 314198399124570958) (.w4 6686437622752194 13300407780443966 338262564000044266 172901714651579842)) (.seq (.w4 337850874256228450 39199786592441918 130541147060536702 288171533296376303) (.seq (.w4 261002016643685602 261036840299206078 333064412325806589 157978292691313915) (.w4 75651191376905266 333066538580912466 149256575460246418 134900986667012098))))) (.seq (.seq (.seq (.w4 73539016430918966 130538064300413330 157700077402787970 156856756358031914) (.w4 233565133238676718 263110845521006182 110135118520717666 125190804245122114)) (.seq (.w4 379784925083147174 158267245246745930 136871251327522470 123501971575213694) (.w4 139588754384817626 124801259282046125 380065214646523341 69739357652716970))) (.seq (.seq (.w4 120545346071234478 404696512733711726 258325788145651055 204010266153520562) (.w4 232544793022371154 377255481297408158 144056194691695130 148692800864981106)) (.seq (.w4 3314200049986798 341652219838300850 216808117356922038 42433012049324938) (.seq (.w4 318283105574422262 65382551287960722 148138569617188438 405160394817869482) (.w4 376553417399796361 39201045003703090 200491020243545326 139271067654657610))))))) (.seq (.seq (.seq (.seq (.seq (.w4 190214599012191610 119463293531262974 124626720460574161 258327364350184806) (.w4 121952690963025710 321061216880102886 301253414150702130 158655528335245742)) (.seq (.w4 37085490116894026 199363845890445406 200345920116823582 157000667783537011) (.w4 232260040643904542 145452656071348174 205412645888403450 157841137023787378))) (.seq (.seq (.w4 13309925590636094 184727954345754634 149398949364044162 25128656707360330) (.w4 200627395133116782 364309260356721031 298406660322038174 54819211571201342)) (.seq (.w4 157981676969863282 12182230220084458 13300004095468522 51581859293102086) (.seq (.w4 182472233364557858 148976745496383878 148974477774101786 415532268470086226) (.w4 14571061210321254 13164712822509606 204006048210420226 69176373280577054))))) (.seq (.seq (.seq (.w4 158270784024947210 122375796781289622 229899151993934022 399630229537620630) (.w4 188800652915577218 114642724172573934 390871632484305146 381193300704430282)) (.seq (.w4 122373915815914446 127721600892211210 87507383893037198 355996479805137765) (.w4 103514499447982454 397938214147131898 157278217317853078 37226188950147486))) (.seq (.seq (.w4 191194345536029722 140812068395092714 69457582244693950 308010219010861338) (.w4 158270784025595998 399628915136597506 54818451212578030 68053402767270854)) (.seq (.w4 274238130958041282 58477850200835238 493785995346090 5277657961005078) (.seq (.w4 155022491604418718 145454855084255242 44547626359402022 126173827773436166) (.w4 149820818198693974 172756892775552202 199362918272534446 184870169415849502)))))) (.seq (.seq (.seq (.seq (.w4 78472503569090958 148695386642253750 157708551408785062 308008543930880150) (.w4 151052272526626910 35969434274570290 52144242641806078 89862950192621446)) (.seq (.w4 356561392570798486 126034494881211462 158683813930535522 38074281782612346) (.w4 37789160244053022 199222180568831222 98310777406034738 204010343182045090))) (.seq (.seq (.w4 204144264631488914 149116181795508614 332040682551583282 289994433182893054) (.w4 308016188972278190 332107205980523242 72273487029150445 158407535860324690)) (.seq (.w4 14577963108076990 57361515352231974 70388125204866 212726395437515426) (.seq (.w4 184723663934656878 184863967608901774 372041678737573954 127721600892343974) (.w4 157841652650936238 149819594134596702 42995309281871338 30576846440960010))))) (.seq (.seq (.seq (.w4 30892594087133194 157137982182856606 207662440049217902 399206719888761262) (.w4 67626440129188250 308008835890876602 184863967507846690 378656323525873046)) (.seq (.w4 149404197700177826 204144264682344850 157419693608472966 249321293905243374) (.w4 155030832541536614 386117738165119570 23574845719648646 70383777153534))) (.seq (.seq (.w4 262134182839387974 49752744711628126 212676414869686 184723663799780550) (.w4 199223314441770662 74384171551888178 69176373280574870 399628915129920010)) (.seq (.w4 404695185546088834 97885687323470931 156714047356734110 25966872054141290) (.seq (.w4 157427063536550602 95775595369144882 378656323519449210 149404197700176618) (.w4 204144264682344850 149819869237285254 90567551614561518 321104646))))))))
def a7 : List (Nat × Nat) := [(2765,12698022147340658166091736092794092376570904936465),(1925,42374051258476224070932681216308158603),(2314,181107275898190218079428236592527156133067493877301254),(1932,3189216194942201815299105130367291117447381002),(2137,115457101809198392788131871),(930,1213257711839471932408119910539),(576,18727720015181340579097461703114094786956224618524),(2102,2854842514969544059625342728457111885418414250),(352,157160852455350817497253395305631135533078523898852862161060093957),(526,975557808610618178318764179595),(2145,4827713669968744963645720092565550),(1422,42205808438057023909861553907184295967),(1659,1213257711950165924141933748363),(2366,415989867283297548199379992617),(991,751386006224176069122661517741430686679068),(886,1143929442751279272189662322827),(859,76601895305971326145422165967711068284),(2625,73148904417247571010494606),(2648,46953438817493869144219902949207855021291060191277),(23,673481393277675100415140700172),(2786,702385010889858693660725265433940726226975),(2878,104501693293442747306134269892717545122345248075791166194974056479),(1314,28913528480207865328415456339142459423),(2437,23097932889660991018676957450441654334),(848,40047760288985395731658042433160183947),(889,42041724009311366460878672807832150092),(2281,23274220315997419912413191),(2140,46590829025880356732623288789164144873633747271687),(1633,443778388878657407946724414984761072910343),(2120,822026341818974836009111756812),(305,389130750564702820830734695425503513839389218403745808),(1965,8397474711498281012195849497829406),(621,3310500181957103086109158577801512333607201780568027086878),(1341,37388675488233071856749235158208995356),(378,859440870796159309377824627522328113528496248848781426897716743757852),(2836,11300144132405508189398581613394750881891737644555839197143068),(2449,39282316976291098858113582694759715087412322467886)]
noncomputable def s8 := ReplayFast.carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s7,ReplayFast.get4 s7 0) p7).1 a7 = true := by
  simp only [s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : ReplayFast.Good4 f s7) : ReplayFast.Good4 f s8 := ReplayFast.splice4 h ok7

def p8 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 92960029680805445 156856713437054982 74384231533445870 132084462930432062) (.w4 69738425867372462 204145952561899854 149819869237285254 90567551563836654)) (.seq (.w4 95637409304226566 235104179849857794 212130859913578 308008565579384006) (.w4 147144778618834954 76353010293346366 98316691290132138 158263865109841854))) (.seq (.seq (.w4 157843323179046566 344784012423801950 191476327476563161 356281008461390718) (.w4 121537341864486754 69739323254443234 149404399845181358 204145952552980882)) (.seq (.w4 122373516302028898 147145856958534022 344784012412260414 381189563942375829) (.w4 156855828602105286 327293522532576726 155027186252982794 339674367007851910)))) (.seq (.seq (.seq (.w4 148693986459199054 149117598952526978 184863967509029426 399628915104745538) (.w4 9547315023384962 235102998924956009 340514754794291206 9504326878566566)) (.seq (.w4 184722491246710818 172905404352631174 9539455371252870 158683560428645833) (.w4 226097444512271570 156856052003309966 372048043829561278 172760096786033162))) (.seq (.seq (.w4 149117598952526982 144479163045847602 399628915136597506 158658921600848258) (.w4 87473174516149694 156854557474882510 278310494264038746 158270861611574358)) (.seq (.w4 204145952575394946 172902131502223502 399628915104748678 74777898324322) (.seq (.w4 41729693954409906 338404864856228170 404695460415090122 261703470686055883) (.w4 195839876630255926 157841871459134922 9477183714176094 412475793917412382)))))) (.seq (.seq (.seq (.seq (.w4 148972149949010333 149403373318639654 184863967460922498 399628915104745538) (.w4 412436000695718274 249321284952367666 123791220441026966 158683723872141822)) (.seq (.w4 156851933274509622 51303253367784838 345028344697398358 204145952586540434) (.w4 184863967509024910 156993795803252802 127721600989081034 157837383453444014))) (.seq (.seq (.w4 148693986285005918 25133849328069870 141664881673936143 13409569838139458) (.w4 158688895088133750 19640866264518586 187260593473390306 36949232293844510)) (.seq (.w4 69181875446681966 399628914999634442 404695185546088834 19634655955681551) (.w4 222023779701686654 187251518305799678 199226110473606274 36948403376296754)))) (.seq (.seq (.seq (.w4 9544364756111726 190494025296063205 115898964762890602 86060980653204814) (.w4 69740250897517794 372047536980297646 43418114357406218 148694871048786070)) (.seq (.w4 204145952575395014 172902092746199138 36948081150858374 397522435779662190) (.w4 9504558732611594 61858939015205254 370180490356265374 76071462238097270))) (.seq (.seq (.w4 364163076609223398 156851941576737434 187120818338203066 204003527151391134) (.w4 74385404196361898 157708551408782742 308016579813508122 144467322077253986)) (.seq (.w4 191338994693549294 267058187081943242 337704390189058054 184863967494088258) (.seq (.w4 156575246900596746 121538376868759674 158270659466561934 399628915180902054) (.w4 19645087310916846 25131947485890274 127723593922056590 187118812620195758))))))) (.seq (.seq (.seq (.seq (.seq (.w4 9504558985317890 148693986522239342 172905404119324326 122373516149724294) (.w4 404695460648784262 145314963649113547 69738052205217710 404696877805807950)) (.seq (.w4 40613024200950031 30752767186110350 774071230989982 23714994806784018) (.w4 187255692898670494 200768115440689714 114494746543199026 172755557012286546))) (.seq (.seq (.w4 141657107601233030 126034958807795630 157708551408783510 404703234314015122) (.w4 23717769479881379 188799630684793938 378656323528364430 172759804736508054)) (.seq (.w4 126043007370466438 404695460648784262 123786229690575955 127727760040333670) (.w4 155033899097327738 158263744517840454 172905404119324326 126034155365536902)))) (.seq (.seq (.seq (.w4 404695460648784262 156718801965712035 98309432962787222 223284806980182578) (.w4 88465668428996154 372043212180889782 157279054864254910 158119292190524458)) (.seq (.w4 93523563682278842 204145952561893742 184863967608901774 157840939447683138) (.w4 51298816669723742 93567595709539730 121533850086480997 69174603754048330))) (.seq (.seq (.w4 272683456033794382 24140918241043826 344465532154613818 158262159797584946) (.w4 149117598952526978 199218310952849506 184863967509026342 157418615268773898)) (.seq (.w4 399628915108155574 51580300238455450 93567595709539730 156582587184382221) (.seq (.w4 158263152170568290 149117010512908418 157840827733839882 412436013693086814) (.w4 147427087042514431 276631574541439342 227082048517639542 74384158677208402)))))) (.seq (.seq (.seq (.seq (.w4 199501469406924182 23437312460788530 338404864856228414 85819461751083394) (.w4 157278977277897961 297741733815324766 86063368928561590 69174603747626542)) (.seq (.w4 85791055108581658 158264084176898298 204003398332125326 147144778618836650) (.w4 211041140341937698 493519685488754 404695460591764926 221882260529120107))) (.seq (.seq (.w4 158128431777916798 156715662429324198 255796207126382706 158402076870774942) (.w4 135041329136209342 196545904776121902 372049538478180286 144049369996929546)) (.seq (.w4 74385992635846666 23438918754045334 353834457040034 51298816669713850) (.seq (.w4 14571061086725522 172900816990840230 308008835979220846 314201233062079726) (.w4 121253152460574414 195839876716234670 145458900982114638 30752303310112134))))) (.seq (.seq (.seq (.w4 352249617121854 308008544098649530 122373516162961406 199359464904659030) (.w4 211041140341937694 44834864225554546 364023301117121758 23585364094559170)) (.seq (.w4 211121265509650 65093083437663490 149121979689009154 199219998760051250) (.w4 49752585663747654 295585910351138878 272269390831092650 145454893973186090))) (.seq (.seq (.w4 199360293981720718 45810063235944482 45528579637575846 327888796532286566) (.w4 353117209436369 70602825336086 185996386190853390 49199926306211418)) (.seq (.w4 146163116913133062 399628494361535218 212684633482554 57914505115272630) (.seq (.w4 21885295777875106 52284485925666826 330391581210771458 200768149786793086) (.w4 377776199944049458 79624667210123414 0 0))))))))
def a8 : List (Nat × Nat) := [(1859,38882393610487225271530600996461166599),(1006,6021548331831563118079510437824990428613714059),(2930,37388675488233073037484971063696121884),(67,190835761591680793491284523736231471494322507377369222),(895,42373706412945003150107371161067782172),(1499,190085919774048733264920587674072892320003099833466908),(465,856070876759730031157905468938677690037969525628543699405451680628743),(2329,20554597068651614480150315747821773748318209376263),(2100,30966993353351835341521735247151017706896712859652),(371,179602019418116237733821971096223607929151476520566810),(565,67798822413364760736330038118131499032)]
noncomputable def s9 := ReplayFast.carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s8,ReplayFast.get4 s8 0) p8).1 a8 = true := by
  simp only [s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : ReplayFast.Good4 f s8) : ReplayFast.Good4 f s9 := ReplayFast.splice4 h ok8

def p9 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 69737798524274901 228067434265905078 77346778689669078 127864258153327091) (.w4 278421606310813318 250307754430636806 51300740854913998 70379482318018)) (.seq (.w4 365566517236138826 182189267878741634 67625452101506190 37085473101218631) (.w4 104077509482414923 115196372352575590 383274471252232786 289720229478336310))) (.seq (.seq (.w4 185145807404205102 221141649239055 41448459813453826 185286553621435450) (.w4 92959316884231227 386442308899777094 375000992774031577 379786321089600614)) (.seq (.w4 288026169871502674 132227012918708458 69739344748285358 76633682041309102) (.w4 379641709224855674 156575186767521770 147990298710442446 151083976660946982)))) (.seq (.seq (.seq (.w4 158122624768224930 399628915136856802 119849526257888494 69176175879195986) (.w4 74813595212392454 378349174555872962 379786321051325866 78322862816827674)) (.seq (.w4 118715831794732818 70300486474862146 76915367477315510 155024497562683518) (.w4 157989450858693022 158131386620915250 147990298842432226 74806444109797030))) (.seq (.seq (.w4 4719316879479174 194721861472988398 360360729157899690 72270819901245374) (.w4 76493155012250194 155024497608567334 74805709680738718 4727404071430886)) (.seq (.w4 204003505676558898 146441795854602630 80297327047847150 76644024322042226) (.seq (.w4 204003505788229618 215717668117483570 118714899738468389 76633682041309118) (.w4 76530461098051722 64248336641107333 157425298476304234 292386631141757342)))))) (.seq (.seq (.seq (.seq (.w4 27233522365570842 200627416812290050 69034729827013426 184723586476872082) (.w4 156997137546023302 419797093711024510 80012073296535589 76500340812089262)) (.seq (.w4 70582133386188498 157560349260975066 15129728834273706 399628915128603026) (.w4 157982299728187430 416130840913194546 185712502542903157 296152528293669982))) (.seq (.seq (.w4 64389112522147050 157278951515424546 382182620532772002 172766857097317090) (.w4 65233554624550022 634738232328202 149398481338959298 157841884350714270)) (.seq (.w4 156818167337266270 262272502346226714 382174760731086702 5144295077121186) (.seq (.w4 332493890345304442 194855611907777634 147991445800293798 172766857115406738) (.w4 157841162808267910 187255211932068958 197533548850556142 249610127107100678))))) (.seq (.seq (.seq (.w4 139404611944122890 70303162175916778 70161028822271934 43570001530783674) (.w4 315755827645055250 187261375303979826 195847607628797610 379786338029342830)) (.seq (.w4 157841162844181294 130537072162712670 205696323175165166 399487464782108142) (.w4 139404611944122890 70159766166899434 332502630947424186 373312138678834858))) (.seq (.seq (.w4 204003819199600062 133354411817118250 99998536366494086 332539850937273982) (.w4 135319599956562277 69740212367469334 69598078971609702 315755827645054978)) (.seq (.w4 186557773889348794 130544167483671870 66503271611437462 172756789584529238) (.seq (.w4 157841162811151494 404695245675506782 69739555302835595 369377282841448810) (.w4 130544369334297358 156575294089798474 405398065421289306 150661003997422130))))))) (.seq (.seq (.seq (.seq (.seq (.w4 157842734790938734 404695473300647006 126181550129710475 337991749369794698) (.w4 121256618520808786 135039739707721650 172760904238567170 157841162811151494)) (.seq (.w4 249426140504468574 71423303025818 158404881560045998 142641789017730674) (.w4 147997840776433850 149398820508341038 157840823656449058 4408396455685214))) (.seq (.seq (.w4 288583231606953058 340800297336904190 383870916436106162 27233968923028130) (.w4 34552919555506314 158404881424651910 142360408709735818 270715445971849174)) (.seq (.w4 150524720414920814 308005129408680022 323208463255801234 149398481170010274) (.w4 339111756351876190 172907276650481582 404696289499353902 142359953265303055)))) (.seq (.seq (.seq (.w4 405685106788602218 33576128334857950 338129767966244870 150524016222082174) (.w4 146301191439061078 122234634091828354 308005129656668550 135225892288013070)) (.seq (.w4 151086532151679353 157841690999457626 384671765610179678 14857441138780846) (.w4 376555345826358182 340490906152408198 184863967636817286 9371422462284930))) (.seq (.seq (.w4 51449789355992226 184723586693660678 184868326849195102 330240802418896135) (.w4 324050053360723262 145454215375037410 184581732394012542 195848410753078402)) (.seq (.w4 70022172882833558 38075132333721538 405649077610942606 221343594643722) (.seq (.w4 184723586617771834 100986133996938411 130824031814488374 156856369634541982) (.w4 330250380177386758 418347022416937574 122238959125073870 204145364141805710)))))) (.seq (.seq (.seq (.seq (.w4 172766857064551870 69596816274032770 315746661871062622 132508917314688134) (.w4 132551880209273222 151093099128366841 148268299166095746 93670876971340186)) (.seq (.w4 15142016869934050 149819100213086066 194997736637666434 158263821996075378) (.w4 379792308033492646 139402597552033826 172766539162650558 38074084239811342))) (.seq (.seq (.w4 115759557493239022 74804816398986834 26392889860100454 386688732715090658) (.w4 98309570523632018 369367662114835682 147567850180252462 399628915136990926)) (.seq (.w4 38082257390469258 157954448180056214 139405286262779150 335448089470374286) (.seq (.w4 260580298031169542 184723586630886570 172766857064557662 150524385529631538) (.w4 386723783953024058 157982634713613241 66219034953060750 399628915131090798))))) (.seq (.seq (.seq (.w4 69739555156199366 358252109551732666 31595757497657287 233281726501818678) (.w4 156713476172745302 25966872048636266 98307474427161962 399628915136990926)) (.seq (.w4 51733458899863683 502088266875746 60170080325664774 270720282277119258) (.w4 148972150004187138 147986631154413170 149398820508210302 122235059300667086))) (.seq (.seq (.w4 69033849386897798 200764151065152234 286053748287182470 156996737812080038) (.w4 69033849386897798 311559738772884202 158552482660421993 317297471553474758)) (.seq (.w4 155030605003164114 38081291380527242 184580259252474210 147991445800293794) (.seq (.w4 172766857115406738 157840823508472174 69033849161985118 172898128370798134) (.w4 384190509188585034 147001288275464561 288329818 0))))))))
def a9 : List (Nat × Nat) := [(552,19732636266101246107006326100621070858082517712912),(2684,14905924076393616056469),(1785,42041602290094943654472562787738714252),(209,37783396483969344095035397),(210,1378137224331550751),(2585,2843679890875476371494439157669628240815284278),(2819,11693429366120477871130504363290552137380364779525),(1294,6511282395002455442919112235778053),(1532,181104900701532881432316299808825724042980473169969168),(543,66631691395509685865939307291487567896),(2956,272253976642408289816698054733944219467780),(1319,7139725125175742839059362576162841),(330,1813160914707447813449051923423701032902496349120880443254153561882652),(354,2620609815800911753021339639897407775251333137),(2409,6021529274855109284708142012992024255381594140),(1923,22016489052061528629158068010221553021885335437318),(2732,391227438650044279062903644177),(2419,42014858182026981907324959),(2346,296747494179166436716983780030121121144843),(2747,175866147513753246565722761563854429925875218561335302),(238,526796154122904170242021206463481461088284),(2545,281386384602555282460568237965258101038945513324748828),(544,1846907748687972211666430772732373889026833080914681528229978425253916),(2213,35352758412636296449814762825751291723152911351836),(2729,19435347686948836855974440107018892275315380212202689528184860),(2199,6021478907249168892352814874297241852252069916)]
noncomputable def s10 := ReplayFast.carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s9,ReplayFast.get4 s9 0) p9).1 a9 = true := by
  simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : ReplayFast.Good4 f s9) : ReplayFast.Good4 f s10 := ReplayFast.splice4 h ok9

def p10 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 308571743133303945 151082147102786282 172759783201517182 399628915114972294) (.w4 156713300029542498 386680795731233383 184727817006027118 308008544155668630)) (.seq (.w4 270715935770058255 71633699279226 158119730315341426 399628657464779746) (.w4 386012537509446586 183593331366505909 271281144849958022 2334931103843326))) (.seq (.seq (.w4 87191660807786806 99295132168032294 142362856592183362 126178088530415574) (.w4 156722972377296130 184863963199115374 157840823508473278 33570394393226334)) (.seq (.w4 69033849160933938 331941480388923751 338123222562316658 156572038526205970) (.w4 99724233903121506 128004712192610662 184579339870603198 158263821996075378)))) (.seq (.seq (.seq (.w4 172766857072416422 158123359343416454 399628657464779746 33613425810149518) (.w4 142359940294971261 396954889974782446 184578377973958022 119988108506108086)) (.seq (.w4 200631604386664838 352249767465778 38109234395153850 157421355525021633) (.w4 339109986952227874 69174621072988470 126178964526534018 352000522654050))) (.seq (.seq (.w4 338413961782166970 369373804014144850 147990019637314490 133354746835833646) (.w4 323208467550769518 404702843464520834 157564841796735119 302270381669813022)) (.seq (.w4 185853240079877873 149964820087907418 158542797398811766 380909626570119662) (.seq (.w4 184581706473090330 323207711629710126 157840754784277634 200768149702126686) (.w4 47218928606450482 59463579556972290 51026563019243534 337991405582221322)))))) (.seq (.seq (.seq (.seq (.w4 158123118832193686 10251002602131822 130397498599741821 156863555222834470) (.w4 66086140182073438 172766857072808346 119988572339507382 49190615148073350)) (.seq (.w4 302235747019195710 338404864856229290 149116190152402310 330386032211464590) (.w4 184723586325483898 184863967508895306 374153788202003694 283378315173759922))) (.seq (.seq (.w4 134764333550341018 150100880050030526 327430574965983978 37229642048409974) (.w4 64248637108978754 158123359343415698 134441447854641530 64251261243174562)) (.seq (.w4 135041861711892094 330382673465249374 184581994138636666 373312138721171114) (.w4 379786338029344190 157841162812199726 93813731720504290 200768149752587986)))) (.seq (.seq (.seq (.w4 47218928606450482 51721042058348350 51580300267168142 157982390101419410) (.w4 404695438949027982 420031491798114703 158548586796879990 127300771434139162)) (.seq (.w4 69456087315058282 279296541472525042 241717248429724030 13301249856704546) (.w4 349663863970136074 172899666219312518 379784671624630382 133353363856364334))) (.seq (.seq (.w4 158130763873849710 149158903601893770 121214146623511401 220050869272383386) (.w4 147997930964848142 370212826068856151 121389801065352486 118434531827887342)) (.seq (.w4 277889832571704782 404692947910859878 66086389290147547 293376981923205158) (.seq (.w4 197529869175165290 75376515245613186 81841849704583286 69596816279144846) (.w4 157697822623738114 147572656223620490 335317018806430958 57640181536458262))))))) (.seq (.seq (.seq (.seq (.seq (.w4 48072256831685382 317399868869248510 379783860033358258 81845118121480302) (.w4 69596816262498702 379827647067662594 204007104808036625 70301135140099758)) (.seq (.w4 69315332654434250 248621767959751918 158683577614402626 158119364916348418) (.w4 156856735046638954 286057490103607858 158268786978267266 151086514997891446))) (.seq (.seq (.w4 92116983356528294 87611751655083598 69174638281034142 97465166904231850) (.w4 70301135140101954 98308608187893706 204291736554244030 151129228370186302)) (.seq (.w4 391468954081764389 162623338206004938 162377893722132998 54120421514219773) (.w4 66077726293692530 235253781199695086 224700055583527590 332215795541678406)))) (.seq (.seq (.seq (.w4 332252238350059350 34985246998080341 168253705315090494 332216053348897314) (.w4 390310379115057266 2183082776274790 154042169672270566 148136344924001018)) (.seq (.w4 36672704194123418 26106870723315202 153479417376215790 264942859771253482) (.w4 292813074228258994 203583002643861654 136026714669127338 87332050438522830))) (.seq (.seq (.w4 97465166795311546 98308608167448638 147991333848287166 350377166863314158) (.w4 222722283241674622 194574802622026466 192181556646455638 203581297473426770)) (.seq (.w4 140811608829660182 204291736554244030 86626597781179554 149440378577817626) (.seq (.w4 286055299667011993 149396565700190846 128848789185042086 255933237910244662) (.w4 203578883651864542 70301135140101954 98308608187893706 204291736554244030)))))) (.seq (.seq (.seq (.seq (.w4 145034592467750974 361770933386849518 36672808394367594 147986944668407674) (.w4 238486964922158058 156012696509554782 197671839131046158 310689393829418382)) (.seq (.w4 255798930060940730 108864967836634410 140811527262243094 123922500351232158) (.w4 87332050493181730 255933779092113850 203578883651864542 90430066380573394))) (.seq (.seq (.w4 113789229370509262 369367662114835178 145032281841407662 62980263447997678) (.w4 31173690832126278 302516350213882018 238489314172146234 156436515248742494)) (.seq (.w4 197671847722160434 374679331159871514 310683982257792258 69596816239562814) (.seq (.w4 128847277335185978 204291736554768334 158937291316201566 201193214227448694) (.w4 290978427411830326 204145952676718866 77619351276686358 70159783365512046))))) (.seq (.seq (.seq (.w4 145313572062955702 86626597781180454 69174638281034154 97322947652159402) (.w4 69596816239561890 75369389823043842 292667353509768430 226379147213212922)) (.seq (.w4 192183042749437370 224834131623487966 87611751664519766 96059471300856222) (.w4 122938325802616882 209208417546866254 69596816239561426 198938068505798914))) (.seq (.seq (.w4 404693205524746302 4856223088938407 75297362743850 184020414617299374) (.w4 200067975730107986 373135195927680122 299566820268253122 69737923095105598)) (.seq (.w4 370820447966660538 147003543128314485 75134299734234 370784284347666926) (.seq (.w4 87611751663865254 184020358516771230 69738425709568166 255934595191474106) (.w4 369367644934440926 147709622744454678 32025497845345518 289376078))))))))
def a10 : List (Nat × Nat) := [(1059,39050129244381941215881816194861613084),(927,10060701633917558471055521760010352),(2901,2698718240772892422154673172196722314920943693),(862,42294902344419058436626679487160174776378509541422),(1974,345731551167164782824282442319052805984095913265643566),(383,1471290763332960778535827934579879685678831387671460675600),(341,14278712264289347231895),(1446,2810217880718443068970561471105003232752296074),(1147,599230686497749230305262772256),(2634,1483633797313082295039198756335454059669973891716620075084),(873,329432879627283895174811529821902261002269),(2207,113643713079786343422681113)]
noncomputable def s11 := ReplayFast.carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s10,ReplayFast.get4 s10 0) p10).1 a10 = true := by
  simp only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : ReplayFast.Good4 f s10) : ReplayFast.Good4 f s11 := ReplayFast.splice4 h ok10

def p11 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 130539262746497813 375001740372024446 126597242848487874 219207517982627534) (.w4 4857279791305366 154182683911850486 372613957396398082 87332050508519078)) (.seq (.w4 184020414351346106 200067975730107986 69596816228159238 136024889241308962) (.w4 69456345012963278 69878299829667762 198938068505798914 192047874641603822))) (.seq (.seq (.w4 147710086719019454 98311520165237870 172766539162650558 404695112569525370) (.w4 280985773648027971 196404308445566762 224828285834568466 158826960891087446)) (.seq (.w4 375419382639171874 87332050652178782 201468371098601914 315753529646584942) (.w4 128847423389111862 97467095220291534 69596816239561422 198938068505798914)))) (.seq (.seq (.seq (.w4 128892705276103842 370776665075683745 199638770865999438 209215250945740902) (.w4 369367662114835178 146302690253411118 252946836866141346 167553243430716302)) (.seq (.w4 256642685175010082 26107583786848758 201465862813063254 200067975730107986) (.w4 69596816274033386 369367644934442786 197812610991461166 147710086637754994))) (.seq (.seq (.w4 336721129365548270 201049603304260326 184442584079734362 110693236771300707) (.w4 7812852612241299 168674100992876338 154890503253983666 371481035338489434)) (.seq (.w4 201190388030705682 76356652451175062 184442583985620910 78463273684372502) (.seq (.w4 170087312793339830 5704371773445446 273430105826464166 154883888823869697) (.w4 69459579258344238 191619281048635314 15280957848787570 8800579122307858)))))) (.seq (.seq (.seq (.seq (.w4 113512766712384394 201471759931351134 108867755317073462 70301573101455294) (.w4 191619281048635338 404695421758675570 145735368076991755 103804491540791850)) (.seq (.w4 112945014989198010 8374303748721822 273812985186029602 166571160686107278) (.w4 197670576473315218 215124559022462454 214697149558360222 104781819768804918))) (.seq (.seq (.w4 170087312794126286 158967496592397638 75760297531871310 122092006760974294) (.w4 172617590006812978 105487246606407734 196122172076137942 184161151943120374)) (.seq (.w4 215122523246499410 200064891734132858 70301573120857210 191619281048635338) (.w4 145175222766738034 14015707964878062 61720031145401059 52848930520368518)))) (.seq (.seq (.seq (.w4 775754863946982 347984643756720134 13159374289184394 184301361240146314) (.w4 8378315282655694 404695241458779214 111116845021569199 24850782025624762)) (.seq (.w4 70590998148485918 88315095443379950 73256936012190046 242143575679765902) (.w4 196266409864266830 215124559022331378 138982390892529786 184442583985620910))) (.seq (.seq (.w4 164177549577097954 404695151293962894 75789927432232203 88042219192784622) (.w4 69596816292256950 76356145548691382 200064891734134526 184443043460745254)) (.seq (.w4 238202217161757410 220855094416968498 192602038177041394 73397986997243634) (.seq (.w4 82158586294111626 147567347581919101 60167258459639523 59181069719242538) (.w4 134338530530628386 167550486139834082 135040147774971606 198512351251467646))))))) (.seq (.seq (.seq (.seq (.seq (.w4 315608411207700578 172479412115805746 197951518836070546 166571040296998446) (.w4 214697149551681022 215128793744086582 100844258162971770 404697917158264478)) (.seq (.w4 172335062623362775 247486875659339438 145454876779549022 194155609531031254) (.w4 123922281393624566 221314963989532450 138984302232807934 184442583985620910))) (.seq (.seq (.w4 194433433833903610 198512351251467806 194574012383433442 172195394568654494) (.w4 14436795163585774 149683181759697246 277750370572769438 94085800681351634)) (.seq (.w4 100846633209892918 347837957476257438 196123670947890266 95777133227218430) (.w4 69738313941453298 239194852829759418 110976013096390690 378238753951647782)))) (.seq (.seq (.seq (.w4 138984302185355234 184442583985620910 197954546782376674 363037605282295022) (.w4 214697149588248546 191619281035531830 149540819556342386 172335951597209462)) (.seq (.w4 208505855569365978 117870569410074050 200064891734133234 238204046797771898) (.w4 404695657930231906 67211919753254695 123925395257495738 200064891734134562))) (.seq (.seq (.w4 238204046797771898 147144503922296695 281689757375334682 409899985918300314) (.w4 100284924620118358 183315352633155646 261989996566872474 4857202328671962)) (.seq (.w4 346429895284432034 91413570703009402 269452425151582218 110978263472608038) (.seq (.w4 239191717562362366 197671727483524554 147991514356454902 201190375152363322) (.w4 215122523246499418 102952206544603810 69176716927372642 108866075983812566)))))) (.seq (.seq (.seq (.seq (.w4 69596816279145090 238204046797772298 261608156796359226 166573007333043329) (.w4 218075940129411154 197812525182554614 172761411094255102 70301573120857210)) (.seq (.w4 191619281048635338 60283065053158002 58627216544563206 166537686566765534) (.w4 167549146277420554 172337510893029878 97463680910693158 288868292743466934))) (.seq (.seq (.w4 246229137321692326 197953314268850702 214697149558364130 140810857305937462) (.w4 291542854738579518 198512351251467286 404697917176353506 117448898079654975)) (.seq (.w4 117872905818545538 200064891734134766 238204046797771898 158936775683412066) (.seq (.w4 113795122255036814 106335025909799490 331091630902943902 7257444635452690) (.w4 146722209854198262 201471759931348466 201331112639272054 123922500375222934))))) (.seq (.seq (.seq (.w4 214697149589425758 191619281035531830 149818078001175154 103908417657704626) (.w4 198094051592703130 198512368431860642 106369626235146978 57633580116550753)) (.seq (.w4 334041461551071246 184165085984398078 9646614844609654 251885982849770758) (.w4 103658419734511821 106330352974105522 293794590270100122 239470881787283282))) (.seq (.seq (.w4 168676020900531106 69596816249397342 238204046797772298 64952186174407742) (.w4 167549150536213782 195985089634570590 214697149545912982 191619281035531830)) (.seq (.w4 60138230166002290 31321811673876278 34699927794156610 238204046797773462) (.seq (.w4 167551181884136859 7248790562610562 266632255034954230 94932033806209826) (.w4 131807295922835402 266672816656550998 0 0))))))))
def a11 : List (Nat × Nat) := [(1486,4908932441879568922144346383433801),(1049,25913365727455146787344812695100008712911688678833348111704081),(2392,72539718636474503046365201),(1508,1079557465853115562793138233492),(51,601706566059824670340465557520),(1942,601706566059860699136679673952),(1720,2693436320988457476107),(2091,21376424148399556225745975947739388370717428097035),(1914,601706566059820141447238483996),(649,77077987126964863743426656),(477,73450803839716167015866464),(1858,73450508552224139903762476),(2340,337591015132930905899647330653348840251434),(271,4929180189162083699419200256614496),(755,601706566059865203835415560246),(1789,314474553079642502856528273419),(2087,4929180189162083699419200189505632),(1894,7710775028437233933535035949363212846161501306519173955294223656682492476043926396972)]
noncomputable def s12 := ReplayFast.carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s11,ReplayFast.get4 s11 0) p11).1 a11 = true := by
  simp only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : ReplayFast.Good4 f s11) : ReplayFast.Good4 f s12 := ReplayFast.splice4 h ok11

def p12 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 197666968752299417 102952395657516538 200064891734134638 291542854738580602) (.w4 69596816249396490 238204046797772298 166528800630706746 214697149558365706)) (.seq (.w4 191619281035531830 38361017147693682 90989769232551990 69738425622924210) (.w4 191619281048635322 150664628938938994 64952185991828258 38351921442661654))) (.seq (.seq (.w4 293790570037185486 256217861173613346 371624014654283710 121953051725604894) (.w4 168675046037850662 261565086998399742 196123670946321866 69176596748114582)) (.seq (.w4 108866075983812566 170087312793601982 261600816781661510 374864352741367877) (.w4 184441750698787906 113507522497119295 168676862684238490 198094051617742942)))) (.seq (.seq (.seq (.w4 69596816249391850 78463290864765858 172620587583735734 138985479014131790) (.w4 69176596819808442 215120972726605782 149820904110625914 304734830750407282)) (.seq (.w4 371481327207647266 269443117740010670 285911190671400550 196123670946189042) (.w4 239470971968886366 69456345018733358 261565125566465970 135048699105840522))) (.seq (.seq (.w4 215123356447082414 164176127922869370 97789720352856690 371481327207651353) (.w4 269443117740010670 206536320980819558 121960112688794330 184161151939711138)) (.seq (.w4 215122523246499410 214697149588244602 69456345119397430 191619281048635314) (.seq (.w4 261565125534489202 89723324219239662 197811653147691954 70159783378884094) (.w4 238204046797772298 246509396858931931 288866351386006314 146871009088703650)))))) (.seq (.seq (.seq (.seq (.w4 194437737278673594 172762575027377654 214697149572257762 140811179428484662) (.w4 69456345012438974 191619281048635314 146018014655388274 111120585817791886)) (.seq (.w4 242149309252442146 197671791977899678 215124559167034874 69176716916624034) (.w4 69738314031896534 371483899963705274 273809218346358166 78466778473631842))) (.seq (.seq (.w4 170087312793339830 404698630184310086 113652993294769751 273252337337178850) (.w4 273809218494994310 363037606479862414 215122523246499222 200064891734134038)) (.seq (.w4 69315332654437498 238204046797772298 404698630099898938 211883757232498767) (.w4 273248596203219470 215122523206131302 70301573120857210 69315332654434250)))) (.seq (.seq (.seq (.w4 238204046797772298 266252494018252898 172483982060622625 246228166675074998) (.w4 215123292006722062 200064891734134638 69596816279147642 238204046797772298)) (.seq (.w4 291261490507132142 291298685934047970 78043788471639645 257342090418130002) (.w4 113509223478528954 331095131321866326 197812572226395126 201049603288274526))) (.seq (.seq (.w4 123922955755001434 200064891734134562 291542854783800442 198512351251467286) (.w4 26536285965587170 217372441729866899 215123292006721038 138981192697976134)) (.seq (.w4 184442583985620910 257338717777013998 129412692783342190 221738538041548042) (.seq (.w4 69175209409980494 164175908907456470 217130029570790114 269449311224402225) (.w4 206536320980819558 217092830794164290 172762575025673666 198512342661273570))))))) (.seq (.seq (.seq (.seq (.seq (.w4 214697149588246110 191619281035531830 363036854638680690 26536946340572398) (.w4 344185087762570638 215128329969932314 238204046797771898 291232128098046522)) (.seq (.w4 67209665045925814 161787207072809714 200064891734134366 198512351251468194) (.w4 131805921449808670 378805453403793486 191619281035532258 244779728919534194))) (.seq (.seq (.w4 371483066939411614 239191717454093026 344185087740030126 215122523246499222) (.w4 200064891734134038 69315332654437498 147569104296941066 363036369314848010)) (.seq (.w4 67249685462061626 7252918004030609 172475843080826030 363036369277227806) (.w4 200064891734134366 238204046797771898 378770845721760314 211888511761321118)))) (.seq (.seq (.seq (.w4 273811546156636898 100700694571981454 172762575025670946 104781819768805346) (.w4 69456345012963278 191619281048635314 261565125534489202 78605479006285038)) (.seq (.w4 371483066683430802 133492984750082766 291681234445602878 197812572346067470) (.w4 215122523207964154 214697149558361366 140810857305937462 69456345012438974))) (.seq (.seq (.w4 191619281048635314 293797489275902578 100286539476438090 371450318912164410) (.w4 117729308003076510 194432042258730138 117872918754432498 200064891734133614)) (.seq (.w4 69315332654437498 238204046797772298 117695189705101410 369931960721934510) (.seq (.w4 172761200559204766 200064891734134038 69315332654437498 238204046797772298) (.w4 357793344839290978 172199706638223394 239191717573238250 166571783484411034)))))) (.seq (.seq (.seq (.seq (.w4 147571238830680142 69459579258346134 191619281048635314 261608156811827826) (.w4 357866096181716921 219203128829090013 4858314689940542 79918878632446)) (.seq (.w4 331793029162401838 357829790757889666 121953051939508382 196123670947894046) (.w4 199923226656057146 69315332804384338 69176596668287650 94649283262486486))) (.seq (.seq (.w4 164176338282678206 239188298547659830 184443043590776222 404697917176353506) (.w4 286483228857771223 367970891457569718 70379536975682 57633769153953806)) (.seq (.w4 55387106171233810 161778492645246830 184301361151940086 146724937092634158) (.seq (.w4 215125233463395382 238204046797771898 231558479552649870 131804061822817662) (.w4 25123332063831566 239470877447620462 69176854375238306 338830513481127894))))) (.seq (.seq (.seq (.w4 170086883432406282 404695241455113542 73264447780067767 37933763414134786) (.w4 184443043590776222 404697917176353506 146018024031823491 131670505594751626)) (.seq (.w4 331791354170118942 69175398580950474 94651589659924438 170087312793601982) (.w4 239188371761075526 94367356363189486 196267977459699766 69175398473738042))) (.seq (.seq (.w4 94651589659924438 404696705881933758 253960799938320823 172474558694106742) (.w4 149537599442195230 164177588240848466 184443043590776222 404697917176353506)) (.seq (.w4 211883783002302083 70301573208412974 69315332654434250 15704557792237066) (.seq (.w4 297451136357044646 114918462298070498 147147806712207338 231587993204885994) (.w4 197953262591484606 172762575172081150 315078382141246114 0))))))))
def a12 : List (Nat × Nat) := [(694,73450508552224690934644790),(1858,1094497867706138668),(2542,1346951608161000900056419803248),(2357,601706565617107316718068039724),(1645,40380087468820774811290044760297381932),(2464,8966185096086274039852),(1607,77077986960316833117429833),(2238,36914111717624372011648804500947052689675714217696607046859263678338070123344882559997915412893630468)]
noncomputable def s13 := ReplayFast.carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s12,ReplayFast.get4 s12 0) p12).1 a12 = true := by
  simp only [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : ReplayFast.Good4 f s12) : ReplayFast.Good4 f s13 := ReplayFast.splice4 h ok12

def p13 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 200064891734139641 69739722682993686 70159783365511098 261570962395043338) (.w4 331800188924929666 191619281035532258 403961391686818418 73258713998754238)) (.seq (.w4 338830513517824038 170086883432406282 65420098113443142 294892552268491993) (.w4 195981889899925558 65383148440851978 37373111048143558 215125233463401102))) (.seq (.seq (.w4 238204046797771898 110272968959438062 239469292483316366 200064891734133410) (.w4 238204046797771898 321692709343531578 5841497262072765 168684073924362242)) (.seq (.w4 95071079032098858 346850462999975026 221314963954403138 138984302185359870) (.w4 197953382867732398 261570962270913574 191619281035532258 172300777115032178)))) (.seq (.seq (.seq (.w4 172618470161980854 84797843660418650 193023868387002734 267337321009976674) (.w4 94087501441730798 37378531429780114 156432100119220890 198094004327481802)) (.seq (.w4 92115213877716794 69596816236153878 198512368431860234 24982899488789118) (.w4 221314964243681746 69176716990943802 3172634545821654 338837832271340470))) (.seq (.seq (.w4 184443043570195722 239190630870487778 132651655345843438 220476500566020794) (.w4 329116401384761870 775076283099354 252694308523540482 346289488808056706)) (.seq (.w4 403998503254692646 197953309676601434 199782489167697450 138985577824982578) (.seq (.w4 140813962595469230 164176338282678206 184443043590776222 239190630870487778) (.w4 94367356251385070 311669934984071818 196265091452840254 172766049654085014)))))) (.seq (.seq (.seq (.seq (.w4 69175209344436898 69738314031896534 69315332654434234 315051452783203850) (.w4 154885332041926466 170086883432404866 5606665562428742 347139634553235657)) (.seq (.w4 172616198116287706 330112116337606658 14148539385321670 372462916481777902) (.w4 196266775126415238 184165786209555862 108865719538226734 78463273684371734))) (.seq (.seq (.w4 164176338282416054 184443043590776222 346854809462313698 404695138302103570) (.w4 83952461117691783 196262918097149342 215128033651004922 200064891734132858)) (.seq (.w4 69738313946961018 191619281048635322 154888905292847730 211927823274678146) (.w4 145454846640984413 69174805746752926 170086883418380246 120368300159472966)))) (.seq (.seq (.seq (.w4 378801240115318622 376543582080935694 7672755318106430 352346139808694274) (.w4 19493269874344186 35542682040080526 154885331824349606 196268041950926722)) (.seq (.w4 353325980856685974 199923699086464114 76353010318908054 200064891734134114) (.w4 69596816279145090 198512342661269686 215125233463398970 238204046797771898))) (.seq (.seq (.w4 404697947123558018 206114275908821755 95079733503138586 221180170995704778) (.w4 147991449930371770 199782489151579962 69176154255332914 140810745651337174)) (.seq (.w4 164176338282678206 154885331880060546 8381180204756186 338833850497571478) (.seq (.w4 170086883432406282 404695499153151302 172196365134637255 30900720158970042) (.w4 69176596654396058 215127591271208918 238204046797771898 404278564032589038))))))) (.seq (.seq (.seq (.seq (.seq (.w4 347980589068396746 134479938008589962 35547423663921350 116041381477684682) (.w4 154885332142199354 194580360513531098 198512351251466518 8381180204745778)) (.seq (.w4 338833850497571478 170086883432406282 41452041708049734 367302010467452434) (.w4 114490696523518617 89302426850497014 378799406024559226 196268553188350390))) (.seq (.seq (.w4 95782643525686778 108866552738809774 198512351251466882 215125233463398970) (.w4 238204046797771898 404697947123558018 230463927355482815 172199620927891250)) (.seq (.w4 367968319090272782 147991406978728594 199923699086333482 120547716892264374) (.w4 214697149588245998 65383148440852022 37800344471276942 14151425474374094)))) (.seq (.seq (.seq (.w4 215125233463402078 238204046797771898 304319791097123238 70603161931798) (.w4 14153667594626290 273534675284732366 69737923332609434 261570962427021242)) (.seq (.w4 191619281035532258 404695499154070130 231621446833186035 148831356595807757) (.w4 138985539161495522 184442583985620910 285491141915421934 394705229082077382))) (.seq (.seq (.w4 70375217758534 83950085757272286 156436785830757362 74665676502147334) (.w4 154885332129095070 239470933290724570 214697149533587422 261570962395043382)) (.seq (.w4 191619281035532258 239185356795222642 43709213540199662 273534799812174366) (.seq (.w4 252698887159742538 61431915817271434 36954025616549142 196263575235789782) (.w4 201476497233876418 94648291161740882 338831561331640254 65383148488301834)))))) (.seq (.seq (.seq (.seq (.w4 172481091575943198 197670812784334994 200064891734134638 238204046797771898) (.w4 376932054391526906 196259679619715258 215128811171161914 238204046797771898)) (.seq (.w4 2615803786013934 644547892413658 41589209856802822 32309739865441434) (.w4 273528082509933006 144470757884238842 199646909885257114 239470937623696498))) (.seq (.seq (.w4 215125233463396474 221314964220743710 166568858469471730 69175398404790910) (.w4 170086883418380246 346849535285859654 114923718392917230 80431476950377610)) (.seq (.w4 346292301861552266 184301889270251610 69738747860293202 261570962427021242) (.w4 164177034163197922 214697149591918066 191619281035531830 404695138338413170)))) (.seq (.seq (.seq (.w4 378798233655614479 331798178849691374 140810591052702114 94933494011856830) (.w4 95782445875404686 261570962277339706 65379227237558734 200064891734132858)) (.seq (.w4 61439625425128846 239189926627320758 238204046797771898 55665779703524590) (.w4 17241061769421594 45952187960328202 343620729281653894 273534799838778930))) (.seq (.seq (.w4 311667941849110590 61439625425128846 261570962313257910 312937087630252002) (.w4 69175398561813050 170086883418380246 346849535285859654 166563906619644558)) (.seq (.w4 338828426232142462 65383148488301834 332780545212881550 69176716990943802) (.seq (.w4 170086883418380246 404696688859092294 121953081909879487 81598259073822) (.w4 378799886989459966 166567260921203178 16222858 0))))))))
def a13 : List (Nat × Nat) := [(464,8966126503661385670700),(2870,2693517394577843167243),(2963,4929180184024112050021189128912913),(2285,601706565432554264701729865771),(676,330791682601159183003141500245378450292760),(2238,73450508475662946305572908),(1645,40380087468820774811290047509076451372),(2364,73450508475662946641117228),(2223,73450508475662942614159392),(123,1079418892366963206868164531684125491441725620865275127422089375344386813243280933219299013111675030493335785471117164550)]
noncomputable def s14 := ReplayFast.carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s13,ReplayFast.get4 s13 0) p13).1 a13 = true := by
  simp only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : ReplayFast.Good4 f s13) : ReplayFast.Good4 f s14 := ReplayFast.splice4 h ok13

def p14 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 35678175253692909 199642108111160442 201331078279403102 338828426125580950) (.w4 65383148488301834 332780545212881550 69176716990943802 170086883418380246)) (.seq (.w4 312935846451418438 132653055345536238 167551473939422467 70301573221127670) (.w4 191619281048635338 122099015028939378 417084546989232134 331800188739453990))) (.seq (.seq (.w4 94085890829523102 161784505590678202 353327449735501258 69175209362527022) (.w4 69738314031896534 70159783365511098 261570962395043338 191619281035532258)) (.seq (.w4 315042863018744434 404697947372594102 273523753293358027 76356652493642746) (.w4 184442583985620910 218396666965988066 147143498756331717 156433444425728699)))) (.seq (.seq (.seq (.w4 273530144072601906 200064891734132858 170086883432408478 14613864817169734) (.w4 95214024138365065 197812529238186126 94649283405223422 70301573101455294)) (.seq (.w4 166567247912175562 346850462929853054 266772635804045662 145462349965623710) (.w4 200064891734132858 261570962464900930 191619281035532258 221216497792391794))) (.seq (.seq (.w4 168674891394393289 30896992104287110 71633650389074 329116637594981462) (.w4 24986171995792614 3167085407443086 166563262246097202 145453425023588990)) (.seq (.w4 221319516747145918 197812572458394866 184301361150498298 95779168898848302) (.seq (.w4 214697149591914618 70159783378884150 261570962395043338 191619281035532258) (.w4 239185356795222642 187683101500091630 3177260407006582 62707933569025170)))))) (.seq (.seq (.seq (.seq (.w4 73437536913034 339821113452991262 239465431321748982 37933183693557826) (.w4 261570962303818382 199922870280067042 221314964092687478 69176716990943802)) (.seq (.w4 197952906112735190 238204046797772334 86489836280458478 166567544304504206) (.w4 294916495757222678 215122523211112438 69175617366329310 170086883418380246))) (.seq (.seq (.w4 404697947284510022 172194007395113667 167555335169182506 213157652930955910) (.w4 66217085065038910 108867755290461238 338831561331640254 239185356672539914)) (.seq (.w4 221314964244205634 69176716990943802 170086883418380246 145317497820222790) (.w4 287883644576574702 140249844318408890 172196365103078734 334040430812534906)))) (.seq (.seq (.seq (.w4 19493196586100214 150522615731917498 108867755313923906 198512351251468194) (.w4 239189926560998814 221314964244205634 69176716990943802 170086883418380246)) (.seq (.w4 404696688859092294 226244254974379843 81928805745150 67634935540688386) (.w4 100421452984686746 376553718005959478 221314963982065246 239470877492188614))) (.seq (.seq (.w4 214697149591917358 70159783365514806 261570962395043338 191619281035532258) (.w4 346852009187940978 320112675438832878 197812572305295246 214697149589425602)) (.seq (.w4 191619281035531830 37237466636851826 32864031330472634 217515047577783362) (.seq (.w4 197953314132403082 136308039378343510 59462866893868910 286481618259476494) (.w4 219341142981149190 199785675845871834 310125623544190506 200064891734134366))))))) (.seq (.seq (.seq (.seq (.seq (.w4 100421135100482334 65377414882857266 346852009118079638 215125233463401102) (.w4 238204046797771898 150531144731307246 150097534261596126 172616413106711839)) (.seq (.w4 406384757118406570 352400185959086 81598140450414 199642164127801358) (.w4 201331116934239790 59471778790707182 342906905452946582 69176425037899378))) (.seq (.seq (.w4 146440421279209430 403991687029527326 338832802573259174 239470465191582986) (.w4 191619281016661634 378766460693453426 55385349335619562 346576512874647710)) (.seq (.w4 493859166290946 172201781285692946 403991687029525286 346852009026064806) (.w4 69176424972098190 69739722781169622 338830513479681978 170086883432406282)))) (.seq (.seq (.seq (.w4 346895074824099142 289994033893806777 41874129510935746 342916994288787946) (.w4 201049603288274526 69174805769426522 164173280387471318 288872042361857438)) (.seq (.w4 346853168806696442 198512351251468194 238204046823592674 71632808422638) (.w4 168674934519441278 31744470659570146 172341818527908906 131662950722119746))) (.seq (.seq (.w4 195985802475277706 129411043490993606 200064891734134526 261570962395040490) (.w4 197956093046886098 140818442218182626 170087312793601982 404697917176354294)) (.seq (.w4 26951373122871347 334040430784218266 211986674121507798 289148002463849686) (.seq (.w4 172766049656050362 197956092945042454 140818442218182626 170087312793601982) (.w4 289186390996489542 287180104201867929 131667739610648626 196123670925479306)))))) (.seq (.seq (.seq (.seq (.w4 214697149588249238 146301629316273718 37093178098126546 273531291130863642) (.w4 184443043531530258 69596816279152258 191620127130719754 156403299266271858)) (.seq (.w4 145454352592347158 73266165983683458 161782469545627022 7678957020709622) (.w4 34552185426214914 273532158535082010 197953314072633362 214697149533592214))) (.seq (.seq (.w4 69739722686404150 338830513479681978 170086883432406282 404701232934491462) (.w4 334042410777354291 295092383158182082 303783713359856801 166563966650614774)) (.seq (.w4 92828595188994714 172334061935727290 70725361985198790 73266165983678502) (.w4 161782469545627022 194151834124223222 123921688605825686 98311241112160174)))) (.seq (.seq (.seq (.w4 164176338282678206 184443043590776222 346854809462313698 166529792768152350) (.w4 298867307345421138 108866591380936186 338831561331640254 143486235278386450)) (.seq (.w4 290000446151398186 214697149602535394 191619281035531830 168676712568396402) (.w4 318184627300799034 167550718035040805 301389556944405358 70159783378879634))) (.seq (.seq (.w4 493859277575690 172197584846005778 95774878329541246 320116881381722702) (.w4 197810321898410786 136308636324533746 164179130277760606 69177065022232546)) (.seq (.w4 170086883418380246 404697917176356106 160519354109960567 35686151192511534) (.seq (.w4 98877562570086978 172342823618814574 197670949999813458 123922281406600694) (.w4 69739722721791582 70159783378880442 318176741733373450 0))))))))
def a14 : List (Nat × Nat) := [(1856,35352914526025445551066941749861896071249394761772),(1551,330791683250211167667126136515304966594593),(174,133595712001371641075720349),(2460,73450803839716166210420801),(2464,1094497866431070252),(2054,9408933975453067591724),(2060,77077987126929126394167340),(502,5192898569937734213592748260728876),(2260,14908634927337421867198630628069461853474258071110468054929793181106520108)]
noncomputable def s15 := ReplayFast.carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s14,ReplayFast.get4 s14 0) p14).1 a14 = true := by
  simp only [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : ReplayFast.Good4 f s14) : ReplayFast.Good4 f s15 := ReplayFast.splice4 h ok14

def p15 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 355577630460285737 346854105062121522 214697149596111026 191619281035531830) (.w4 318184627221371506 305334707712109761 298016070611833954 34563081456124962)) (.seq (.w4 493614187881298 333479637198382274 172618895462441738 184159592955586426) (.w4 201049603302691958 143484199621039706 164176385662453678 184443043590776222))) (.seq (.seq (.w4 346854809462313698 404132780102495470 70586943684153694 73265689158420594) (.w4 154886074918178190 95777116094144526 261570962313250782 221314551727072898)) (.seq (.w4 164176845294085646 214697149591918066 191619281035531830 404692406739212914) (.w4 331929798163737807 89723376734248542 397658886759584094 256221331527377198)))) (.seq (.seq (.seq (.w4 403568469540540098 332914535153074550 196123671072810910 199782489151575542) (.w4 70301573162407474 131811242976544714 72204881297658 338826553557984534)) (.seq (.w4 342772906873527562 197670812674760754 200064891734134638 238204046797771898) (.w4 230422653976385018 161780025753274402 14148586517762354 172200664540589234))) (.seq (.seq (.w4 6555853447307282 353327501403684866 69596816279149206 338826553657988618) (.w4 342772906873527562 197670812674760754 200064891734134638 238204046797771898)) (.seq (.w4 378759966702900730 37085464349974546 140813898155229370 338831561331640254) (.seq (.w4 170086883432406282 404701232934491462 92819743172624571 342772906731573946) (.w4 353327505571651634 214697149591918562 81842171807602230 170087312793601982)))))) (.seq (.seq (.seq (.seq (.w4 346852550352901446 110415196683087086 289150437665089038 138984310806483642) (.w4 164176385662453678 184443043590776222 150666750694986466 172165958091612210)) (.seq (.w4 346851661273176382 150666029114920610 69176716946907186 170086883418380246) (.w4 41271469471765830 14144119755965594 115201981798879898 378806454247297118))) (.seq (.seq (.w4 166563017209743214 217514639555890274 197671791867009170 239475619136345590) (.w4 200064891734134638 198512351251468194 215125233463398970 238204046797771898)) (.seq (.w4 289154019746457218 132653807196548334 172336776202881798 66219043573410318) (.w4 289998418927093634 164178262678775426 214697149588248546 191619281035531830)))) (.seq (.seq (.seq (.w4 41276279990196850 19076765114248114 167553127549567870 199921117746374546) (.w4 69174805746752150 170086883418380246 35962931769840966 164175217255059550)) (.seq (.w4 359936145827731679 168674161432666974 376552150354693302 273530144281788950) (.w4 161782289205494482 244113672921354130 378806454138769082 67626383999570718))) (.seq (.seq (.w4 197812572347761662 239470933471729146 69176635317884898 140813485840472022) (.w4 170087312793601982 150664491585574214 213717174353767662 184443043667712854)) (.seq (.w4 69739722816689478 66264523006609338 184441750667208457 78463290864765858) (.seq (.w4 67384130666039222 156434204482543485 167548493405815282 101401362524211066) (.w4 145316183495484558 18789187338044506 273811546220340654 201471699800365710))))))) (.seq (.seq (.seq (.seq (.seq (.w4 172762575030522998 200064891734134038 70159783365514362 164175440631371274) (.w4 161785012275057378 147285369141701870 282816757031177186 154881659645929702)) (.seq (.w4 194437187635321710 184301889576048026 215124559025215026 200064891734134038) (.w4 69739134302753914 150523204304439226 170086264914249562 283624491026289990))) (.seq (.seq (.w4 281548569030887766 107033159939857510 198094051619310734 69176072762102574) (.w4 98310764357162966 90425960194575742 198512368431860642 169103361669534434)) (.seq (.w4 107078394581029366 1759998507810937 418632143965065222 107036007657047014) (.w4 99998042276828518 129131582837297214 172197576303780746 169098113102448462)))) (.seq (.seq (.seq (.w4 197671787614766978 199923750783489526 215122523246499410 69176635328236994) (.w4 98310764357162966 90425960194574978 170087312794126286 164174740711871814)) (.seq (.w4 246890804129763514 246971458009506294 327717487320572825 329536844064556514) (.w4 38358385442882498 172342823683033818 246929178273711678 135041569414780406))) (.seq (.seq (.w4 166567312351629090 111257835718642766 109710019998980758 197672367571802150) (.w4 200064891734134638 184157067429090426 66223085163451510 191619281016656058)) (.seq (.w4 68296249961814642 340795830255159198 338554398759657310 239191717669438554) (.seq (.w4 2041275856915534 111256332619944634 184301361123493722 164177588239537710) (.w4 215127711546544218 69176716990943418 170086883418380246 67630404248081734)))))) (.seq (.seq (.seq (.seq (.w4 216955133058591982 70546995872046 8799518569730122 184160632204624922) (.w4 21712184026402906 304914466540160766 172586044193443898 286615943202801510)) (.seq (.w4 166569515620703302 2044118974663738 138842074267455910 146160002782929398) (.w4 342772790898530258 138984302172772322 184442583985620910 18791837045167610))) (.seq (.seq (.w4 170087776729504406 404695658066941254 13164682776840495 8948321695770830) (.w4 291964771013437098 228072317707815358 172342518678887110 66922752652159502)) (.seq (.w4 154884129388701002 199924124139061782 129411902332541590 198512351251468194) (.w4 342775058703913530 69176716990945250 170086883418380246 150666750700885318)))) (.seq (.seq (.seq (.w4 82730809062524802 236512387944491781 244116533123029330 393302471273945014) (.w4 149815883197777806 201331112639272542 69739722710255738 291825729967294394)) (.seq (.w4 215127711546544218 69176716990943418 197952906112735190 82690573808895874) (.w4 191619281086775354 27139501211851378 336292578635749741 225391240072462342))) (.seq (.seq (.w4 154886148061856190 172201652327878506 135044928151033438 217514283136258618) (.w4 197670400357901838 200064891734134638 238204046797771898 239186743809611258)) (.seq (.w4 229097796984047918 229054834579809905 69176424899740370 170086883418380246) (.seq (.w4 110835782381016390 305896987774065007 135044610161447710 150666046461122514) (.w4 214697149591914370 191619281035531830 229087970186435186 0))))))))
def a15 : List (Nat × Nat) := [(1166,133605695946796),(470,9445827446560069853229),(478,73449364827074921023914057),(480,1094497863411408992),(1754,1228112992421455364058135257161),(787,1094497863411171392),(587,1094497863411171375),(1627,8966126515208472756253)]
noncomputable def s16 := ReplayFast.carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s15,ReplayFast.get4 s15 0) p15).1 a15 = true := by
  simp only [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : ReplayFast.Good4 f s15) : ReplayFast.Good4 f s16 := ReplayFast.splice4 h ok15

def p16 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 28752623506495853 29204826567156842 27515121853726886 330949317246386178) (.w4 172337553576630982 66922752682437082 166566826838266654 110552705288966842)) (.seq (.w4 239190351871413738 217514283039656238 196263025336985102 184165786212701682) (.w4 123925923577402486 200064891734134638 238204046797771898 167514860697358906))) (.seq (.seq (.w4 267483156874857674 166572904223419562 110552705475220154 150384644316793946) (.w4 195982942005960534 199787647420143090 138982300778044054 184442583985620910)) (.seq (.w4 146163151067615970 404695219821417018 150381831105317979 111717650798548466) (.w4 299145011376098653 346014675160338130 197807637271751850 239470933280495098)))) (.seq (.seq (.seq (.w4 214697149574748130 69739722766620214 191619281048635322 54118136401435250) (.w4 367932109336547898 26108563221446658 390767813487827258 199923699100747610)) (.seq (.w4 76356652513302098 172478364035125818 69176716910464102 170086883418380246) (.w4 168648873642366278 376969904594560298 207951916487617038 333487818825204450))) (.seq (.seq (.w4 111256392762066434 199782489309124042 239470980574549554 214697149591918562) (.w4 191619281035531830 149817120238934642 61293080026655982 403011390741488790)) (.seq (.w4 45952720878511998 492583611471794 368804347293275226 207944005201503762) (.seq (.w4 147564354212528866 184301833596769782 201331112639272494 69176854446152342) (.w4 140813485840472022 170087312793601982 67628823700116806 164171931721470114)))))) (.seq (.seq (.seq (.seq (.w4 35122209036740203 220467425645010 227221471719924930 169108017379868722) (.w4 184301889297393258 239470980574549554 214697149533591522 69738747809044022)) (.seq (.w4 191619281048635322 67629373370210930 367687916768824410 57633403788403862) (.w4 26117268831010830 141375533803705130 199782957495425710 239470980574549554))) (.seq (.seq (.w4 214697149591914618 149817120238933558 346013575631146074 191619281035532258) (.w4 59852932668398194 176697061275804766 177264280554640298 177827239117919158)) (.seq (.w4 178390163282793410 178812362863219610 179234566738744210 179797508102755210) (.w4 180219711978279810 180641915853804410 181064119729329010 181627061093340010)))) (.seq (.seq (.seq (.w4 181908527480509282 182049256402522970 331230985453114194 173744975763417358) (.w4 229196452492416358 73116627849391170 154886753523010958 305479817530774566)) (.seq (.w4 172342724803232010 133498323256811102 5419727231461902 58335691071367386) (.w4 197812572346189414 201471807159866874 239470980574680658 180923966359671778))) (.seq (.seq (.w4 199782338838729846 196123791192954262 69176716927372738 69596816279148502) (.w4 173323510618461706 200063624838976310 333903086434194222 45960846669317058)) (.seq (.w4 338826295956275214 180075680235327410 215127810447445482 238204046797771898) (.seq (.w4 304603465097096434 168675015821698222 322926730643180614 404838031963002646) (.w4 45952287051023718 25976531289834434 342769977689449886 199640643526403690))))))) (.seq (.seq (.seq (.seq (.seq (.w4 199923699086464114 138985577825244754 164176385662453678 184443043699427202) (.w4 404697917176353506 287038546563868267 398650792180782818 101685165494310386)) (.seq (.w4 214697149591915874 122091835016156726 239189883511965726 215127591201608250) (.w4 238204046797771898 114920084901833966 359805643364307642 23162546077762778))) (.seq (.seq (.w4 57633764565647366 330534157036624946 342776656584713630 342637727237604022) (.w4 239189849207013910 197953266843199082 184161096253117950 201049607597790766)) (.seq (.w4 108865719538226778 146161939773196222 215128793738711610 238204046797771898) (.w4 79750348778734 147282939369171134 352906104832070330 239468661389860954)))) (.seq (.seq (.seq (.w4 200064891734134638 172196038944163714 213715504822560362 24143748663546594) (.w4 305580097710527034 146869720262706566 395686976878486690 184301369691285966)) (.seq (.w4 167516325281206454 252275437688528886 168681806263685586 197953266738996654) (.w4 76356652513302014 108866552738809774 198512351251467490 353325925037574018))) (.seq (.seq (.w4 213714602850849582 147570525951169250 164171377753391790 156436382234083595) (.w4 287883469763578686 114493453773905502 198094055888723158 200064891734132858)) (.seq (.w4 198512351251467286 346008370127636354 172766049607686042 24143001305024542) (.seq (.w4 9370603033003006 378239299368588070 191619281035532258 41130818037815922) (.w4 41448987784193278 77569272382054 36954025624536566 125331996896329994)))))) (.seq (.seq (.seq (.seq (.w4 184159519808488110 18790518563345526 191619281086782094 282639886884608626) (.w4 332634627879665674 376548774406202530 55709211231589498 64529974569928497)) (.seq (.w4 256640069258518594 161786519775812474 145031680778240682 259734481735455386) (.w4 172483423759700666 206114645200411646 273807470361913874 154883837287273158))) (.seq (.seq (.w4 196265727006414778 198094055915853198 199782489151579962 76355359728145970) (.w4 69176635317882210 69738747823593430 164174740674906042 172196038944163714)) (.seq (.w4 170086883432408682 125374268152812870 243689441536183569 69176072783603514) (.w4 81844478219589590 243728203575527358 341931106061067569 168674461770524151)))) (.seq (.seq (.seq (.w4 166563927944535798 156432400784493530 197670237244827878 108863589340485118) (.w4 390762363031718682 164177588405602426 121956569340650250 200064891734134526)) (.seq (.w4 184301842174121954 169105534905291890 172196141855348218 69596816279152234) (.w4 191619281049818634 290665536012360306 353327454098365734 243660649420757618))) (.seq (.seq (.w4 309416636017607766 273527605917586938 172196141828612166 164174740842292842) (.w4 69738425616108162 184443043532048314 404697917176353506 282813093424044815)) (.seq (.w4 161786605553259134 273534550922432862 154886869419106374 197670963162192746) (.seq (.w4 184301889576048126 76357395506861618 214697149588245358 94649283167721014) (.w4 146161939773196222 8263 0 0))))))))
def a16 : List (Nat × Nat) := [(480,133605696217184),(2458,1094497862337429532),(821,40741499272142619417717513966192088993609881477131),(890,1094497866431070236),(2429,1538921580154281171141430817426798348416942091),(2065,1489766023795019987018349673971569841681919945766726762500)]
noncomputable def s17 := ReplayFast.carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s16,ReplayFast.get4 s16 0) p16).1 a16 = true := by
  simp only [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : ReplayFast.Good4 f s16) : ReplayFast.Good4 f s17 := ReplayFast.splice4 h ok16

def p17 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 121960576655233593 184443043669414686 125334002791027426 393863216945671406) (.w4 35964533756985394 100136954477324519 243725867226957902 367963311100994709)) (.seq (.w4 81138405803278 306607860463511054 161778518333002034 239470937623696938) (.w4 214697149533587422 121960576537400886 184443043669414686 125334002791027426))) (.seq (.seq (.w4 329510508727574598 45539806832042266 342766155365548982 25834686042538122) (.w4 200064440884205098 121960576537402006 184443043669414686 290700551608537826)) (.seq (.w4 139830375441870062 97470475473718490 262546916577715270 69464733201535674) (.w4 135039950162692018 98311241112160174 69738313958755554 164174740674906042)))) (.seq (.seq (.seq (.w4 147567313273425290 290414850340888646 125329016477782814 378241356685445150) (.w4 191619281035532258 41697023576447602 289013806111196858 116047403006362666)) (.seq (.w4 73121902169624926 99721867230251086 214697149533593662 69596816239564342) (.w4 378234063839630858 215121075743296906 238204046797771898 290697785793385246))) (.seq (.seq (.w4 100141458817789166 161787202690392587 304919019262118086 60308528809056382) (.w4 4151762484396546 193737172342220078 147285138220062074 213008643360235466)) (.seq (.w4 197671727523630266 201190375150917214 136306785132680794 67628823558425622) (.seq (.w4 288868198246321546 69596816279148026 239464890307909130 160520462199751390) (.w4 346008370130788414 214697149533596158 170086883432404534 290698292499125574)))))) (.seq (.seq (.seq (.seq (.w4 267481188542426350 21604469466268254 75482164953562 19080141261179606) (.w4 201189387366761422 184306523699353034 90426724725363502 67628823543613390)) (.seq (.w4 75369428411289662 140813898240037674 197812597999601598 154882394284556338) (.w4 125335596194931210 76361630479618846 215123356447082414 238204046797771898))) (.seq (.seq (.w4 201231774425223738 156438353410853733 41166207272816722 17945294637048282) (.w4 334604514583707786 201471759931212750 147565320368232018 140813898240037674)) (.seq (.w4 197812597999601598 154882394284556338 378240862769455626 256784418959591546) (.w4 69175209426227258 170086883418380246 99717447786501446 125337292717889110)))) (.seq (.seq (.seq (.w4 352510546521326 287456824641396590 259734391412691582 237498010048860966) (.w4 99717447596577466 154881659646187094 290702145012441610 378242559292411370)) (.seq (.w4 215124559022462458 200064891734132858 69596816249394298 238204046797772298) (.w4 378279534658392122 336292892168487517 17944581668667398 2045154172404182))) (.seq (.seq (.w4 238453263326315514 197668939964156054 775994385733118 53693222286601186) (.w4 8945148019940386 184160632434263378 35817753249649782 327708704325544887)) (.seq (.w4 393718735066834158 166565955044709158 184159455485698026 89581780198823030) (.seq (.w4 200064891734133614 145172783106430074 191619281086775354 164181822924462706) (.w4 47929430923783406 183874119404037218 184160632228228022 2042757499130998))))))) (.seq (.seq (.seq (.seq (.seq (.w4 238204046797773462 183913723339932666 336292393980205329 145311458874949738) (.w4 21328199874183798 94509666710522882 215261126049073782 196262905186159674)) (.seq (.w4 199646909931918842 77621997087561310 200064891734133614 94648458543830138) (.w4 146161939773196222 170088562566172702 35822181396583750 146766366313884158))) (.seq (.seq (.w4 336292393980205329 22166156564037738 200064488128709222 148978436624717394) (.w4 189508283321618114 367970170192991334 196259816977016150 200064440884205098)) (.seq (.w4 69739134356101090 239464898898495418 378233093202580194 192603794878435898) (.w4 228031344879932782 225391416310304806 193585843309445442 69174805685015918)))) (.seq (.seq (.seq (.w4 145176347979487190 191619281086775354 164181822924462706 100138779828061491) (.w4 54118291044502926 46802067659106550 75370536408649882 145036452253736978)) (.seq (.w4 94226632660683778 197812529415786550 172766049656051194 214697149591918562) (.w4 81842171807602230 69596816279145090 145172783106430474 191619281086775354))) (.seq (.seq (.w4 35822194196683378 8941767728376318 62980375092899054 5709156155457758) (.w4 2045123985605046 238204046797773462 11088087639589882 336292389685231717)) (.seq (.w4 41869404933652586 200064488128709786 300409281067325010 3594060860170634) (.seq (.w4 196258541641346246 67627363375715882 197956092952904698 198512351251468194) (.w4 215119550994126326 378236464708785274 191619281086779962 15420041782598258)))))) (.seq (.seq (.seq (.seq (.w4 154885332108251486 70516927698870 215123386499531198 200064891734132858) (.w4 238204046797771898 351597910598554170 248195674010487286 104784688796082218)) (.seq (.w4 69456345012963278 67629553807591346 273523740415689722 378239269365547454) (.w4 347703825886781483 121958368864179466 172193882830220074 330532623594094598))) (.seq (.seq (.w4 273532149847360670 215123352123670974 200064891734134526 2042757449061498) (.w4 238204046797773462 404695658197353466 336294210591031743 37788447618309006)) (.seq (.w4 37835550207317114 183456571298480441 199919168037528902 214697149533592214) (.seq (.w4 122101314025756214 170086883432400970 319519529878754630 11013652317668206) (.w4 114357458024075290 198094055915853258 69738313946965818 70159783378880442))))) (.seq (.seq (.seq (.w4 37792914170648074 94227160820030094 112524082296983650 184442583985620910) (.w4 161782220522983454 164172344250532094 238204046797773462 335739497524341998)) (.seq (.w4 41448459483545606 160519354109985646 239189883511964722 166565693053272510) (.w4 199917875089838154 200064891734133886 145172783106430074 191619281086775354))) (.seq (.seq (.w4 378233093161556594 62992070305878586 224970127163589790 172340366702482214) (.w4 192886635784775466 8375025380562306 194575511403299218 198512342661273134)) (.seq (.w4 214697149591916286 2045123902903862 378233093161556630 215120972684530234) (.seq (.w4 238204046797771898 3736435029606639 31596818157338626 172619303359021494) (.w4 8378315379909238 7836314 0 0))))))))
def a17 : List (Nat × Nat) := [(1731,8113934459296886414876487112171665),(2178,990424876846811381984379773073),(2687,133605695946780),(2042,180758892735805327196450693131),(730,1079605824730597073328278831156),(2797,343025896039720489174205780036642352111627),(671,53338153613792360488794338062793678859),(268,2596329188159965147648107221327883),(219,792320313167195500771056934941),(799,8966126528950153257008),(59,19165942414328134100611419572858283152724695697139893922303454058465168708334858633425658236425810792333577379846)]
noncomputable def s18 := ReplayFast.carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s17,ReplayFast.get4 s17 0) p17).1 a17 = true := by
  simp only [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : ReplayFast.Good4 f s17) : ReplayFast.Good4 f s18 := ReplayFast.splice4 h ok17

def p18 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 132928840811872493 172197043764923786 25966854751722126 35821124749165230) (.w4 199642168287760482 69174805746752150 98310764357162966 198512351251468194)) (.seq (.w4 164177549577097954 117695159889495938 97322947547171818 369936303040435942) (.w4 122096099863896694 76353684628772246 98311241112160174 78463273684371854))) (.seq (.seq (.w4 146302677261289398 215119551041440910 99438304933647482 12034345948588307) (.w4 172334173613662274 172200235013968678 71758541694102 156437271021162598)) (.seq (.w4 123925451088795082 214697149589425918 2045123902903862 75369935316658686) (.w4 215123292091650858 69596816279147642 238204046797772298 63090087889802742)))) (.seq (.seq (.seq (.w4 58619008646578186 142783441153104918 205839977849626454 107321966490231614) (.w4 172484566042086434 106756907661987090 196261401913919914 147991449928799630)) (.seq (.w4 199782489151579962 125471068064781874 200064891734134442 164174740570180330) (.w4 146308162005174146 288868962696891534 140813485854496250 170087312793601982))) (.seq (.seq (.w4 99437072321418566 404695374482051782 132937039779630763 184443043529953438) (.w4 164177549577097954 227195973871273858 403288536364680806 193168093475707566)) (.seq (.w4 369933214876503434 138985577823671754 164176385662453678 112524782695548802) (.seq (.w4 288868962946585242 140813485854496250 170087312793601982 369969709312447814) (.w4 259600066306975245 78479843595042 310119782578070802 146440408300983070)))))) (.seq (.seq (.seq (.seq (.w4 369933425469098702 288865994965067298 197812572347635146 172762575028950522) (.w4 136308206809978850 184442583985620910 69596816279145194 198512368431860234)) (.seq (.w4 164177549577097954 113087036864268162 404695761029108422 239477160989468947) (.w4 378239269365551842 345872584783342807 281557171782752270 97326529644797246))) (.seq (.seq (.w4 150529225867208490 122092054016371218 109710136031514634 273534675350261850) (.w4 196123627996522770 172766049656051194 76352202768848866 200064891734134526)) (.seq (.w4 127159642977801338 90425960194574614 145176777355233230 170088562916524090) (.w4 147146054376691014 112524782448611390 25691104213576942 172486116720055070)))) (.seq (.seq (.seq (.w4 166567312253977046 284504133482778678 273534675577020290 353327509866878362) (.w4 215122523210978898 200064891734132858 69737923104937082 70159783378880442)) (.seq (.w4 198512342661269686 164177549577097954 147152586935306114 146862552104242318) (.w4 284539451066231058 203163543142730633 238204046823855606 69174638203573854))) (.seq (.seq (.w4 104784688821508054 146865627215497166 96795933693616299 197809759034084233) (.w4 102645139002299902 402729941663158354 156436996143251574 96761749879598294)) (.seq (.w4 161786425276178602 369932970031389826 198094047277943950 215123395089077854) (.seq (.w4 102952206549715102 184442583985620910 198512368431860642 378232062367174714) (.w4 238204046797773462 404694081749586490 108449601659377243 212592332220076066))))))) (.seq (.seq (.seq (.seq (.seq (.w4 147144478059337306 198094055912838602 108866075958388538 69596816236153110) (.w4 238204046797772298 378236430366609466 145462739538521326 305902987915370610)) (.seq (.w4 172202687511334866 217373644554708142 184161044568549906 69741526667170934) (.w4 69176716991727546 2042757499262934 376550457989727202 342772674941488526))) (.seq (.seq (.w4 164177579499267590 215120685129732794 238204046797771898 24145650117749998) (.w4 71633647904158 239472136084202838 191619281035532258 378234063839631986)) (.seq (.w4 376590684750025402 167554660792605601 161790007303931982 308576373179093298) (.w4 11330632891441110 334040430763376806 184165343659885598 98310764371188374)))) (.seq (.seq (.seq (.w4 196266439908198274 69738314174631994 191619281048635322 112524769490967154) (.w4 376547614866090494 304490818478648558 263400266346729510 247074820732425570)) (.seq (.w4 218505432575321262 74805022612990482 184160941486313482 215123352138224758) (.w4 214697149591914618 127159320935470646 262545846939094398 94656743570478538))) (.seq (.seq (.w4 34979323972487102 112524769466585658 376554692977695382 238204046894104978) (.w4 14013032307338478 4855789443813682 191622438016979682 378911995660278386)) (.seq (.w4 336302328336680010 273523740613476354 19081472429331578 239469846620738234) (.seq (.w4 404697917176353506 146305331741498975 99999239561129198 308719988026970822) (.w4 239192177041024546 144328186378788786 336303457925276822 197953313979434254)))))) (.seq (.seq (.seq (.seq (.w4 200064440884205098 140810857305937890 353325925022375206 198512351251466882) (.w4 168674462114186210 170088562717166718 273527743394157894 15274790582201582)) (.seq (.w4 281550072442454134 97465179692141334 201471699723558746 90426836463851090) (.w4 2042834687822754 112527634424605182 353326474731525578 336292230577064578))) (.seq (.seq (.w4 288868962946584638 273528937373570554 198512351251468194 197813809294021346) (.w4 211223590317294 338832416297648230 146305434726508066 184301833596769782)) (.seq (.w4 215124559024297522 69596816279147642 238204046797772298 112524769810649658) (.w4 70517175291938 199683661917005142 23303026084352501 234257555970262542)))) (.seq (.seq (.seq (.w4 199923226606249886 200064891734132858 54677096196018234 285772033642661478) (.w4 24137735753892454 36954042528764002 215123773003206030 238204046797771898)) (.seq (.w4 239192121060036958 67627797138182714 273815046419711130 378240347359221290) (.w4 291826209759407342 15422315102015402 122099621974971170 395403230131195942))) (.seq (.seq (.w4 24137606949179698 239191717517791330 197953309787756074 76356652513301622) (.w4 214697149591915338 69739722766620214 191619281048635322 34975329724209778)) (.seq (.w4 164181822995894970 21603713670909986 404700910590166170 141098237905376811) (.seq (.w4 122095812203846282 43709286459218546 317725250446886414 172340083365848238) (.w4 145456757918606862 285779536854459910 267362270 0))))))))
def a18 : List (Nat × Nat) := [(687,990414600903503638146028019848),(2869,132386343234720911441780889),(799,133605696692320),(1943,133605696454752),(2028,777463220450757659197264076811),(2389,282590797627488),(2440,8966126532253990371424),(1418,133605695946767),(2039,117489922537373529403207416024664364216081786454995438683295870659727632736122083619762728210401370271738971932485627458557856063563380875707332202547773686121356165131)]
noncomputable def s19 := ReplayFast.carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s18,ReplayFast.get4 s18 0) p18).1 a18 = true := by
  simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : ReplayFast.Good4 f s18) : ReplayFast.Good4 f s19 := ReplayFast.splice4 h ok18

def p19 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 147563993161867229 146303141308207410 184301361295069294 76356652476470830) (.w4 214697149591915338 69739722766620214 67628823663151034 164170862167130170)) (.seq (.w4 239468270420033786 378239269365551842 21603713670909986 336292230623462554) (.w4 327682321538291242 329538162571806142 305762353483285442 172624869909267490))) (.seq (.seq (.w4 336299527991010850 184165786212701686 215123352138224758 69596816279147642) (.w4 19070996973426186 112524769466585658 238204046797773462 404696740431604222)) (.seq (.w4 154888128065607211 273529401099225182 170086883432403514 67062570925593315) (.w4 495929175249602 200914651286803202 42861345046995726 15840408470880914)))) (.seq (.seq (.seq (.w4 148130722830549054 294078483424025294 194575562869250674 147288290609403338) (.w4 67061913927588927 110554453348651778 254387840143530530 144329616603549806)) (.seq (.w4 146162416647739310 196123623749396774 213998800860812974 74665925599500942) (.w4 283517798579246406 196264365632853442 404697917271775950 248472519125670975))) (.seq (.seq (.w4 643362483672926 209629148203384834 147288196334425234 213294194299706138) (.w4 108866681523995314 195985604811362210 74665925663729466 239190862965445958)) (.seq (.w4 238207173600413790 196264365486445974 361207983550344430 106752647085494610) (.seq (.w4 117735127579430994 148130722788475582 153625678105218326 244114149373839434) (.w4 113231523584742726 197950165921765214 75372224540125478 108866385217787286)))))) (.seq (.seq (.seq (.seq (.w4 294078350198900670 238208981739312586 148836870273346798 171207161250382150) (.w4 254390593193836686 210476369387261978 69176716991337978 69738313946965750)) (.seq (.w4 144337077006311290 75372224540125478 196264365486445974 15837397926089242) (.w4 294078350004392206 254430544974648646 185286553484601313 215403954311366066))) (.seq (.seq (.w4 283517798579246406 370638478777324994 241437461451316042 194575562869250674) (.w4 356953039056606666 16396679812547638 210480677239298827 196123627996519178)) (.seq (.w4 196267079788071958 153619373357864386 239190630870485066 294078564908075102) (.w4 387948544434089198 105346496360944270 362613731646967954 131662997966753522)))) (.seq (.seq (.seq (.w4 57633837943302790 191620071177258402 135041569409142894 353328832859277230) (.w4 245809334404975654 196123623742316710 1169810761520538 187260864310088858)) (.seq (.w4 331655263827596530 71706627736210 238208981694619582 15841941998997618) (.w4 66082789063109870 69176716985307322 353330439075079926 187292350603926130))) (.seq (.seq (.w4 36522853886263605 171071641928926498 106897331653775982 161360016592145350) (.w4 25263133036194438 117872167129124930 241445870838943598 370638598809265978)) (.seq (.w4 194436109668916042 15838956953081286 38922116925925415 146020858959437758) (.seq (.w4 215262414481197410 113231519313763810 197953314144329178 94648458543830526) (.w4 90429817274304446 369367679295228834 206114456514401966 74665925720872686))))))) (.seq (.seq (.seq (.seq (.seq (.w4 75372224540125478 194575562869250766 191621540168406474 254391984767834738) (.w4 90009768371924206 197811021778586498 70301573120857598 238208981900789706)) (.seq (.w4 324481176905559278 331655263827596530 67066006942712466 131668653407568950) (.w4 313082231759377150 71633968901066 191624812931917010 69176596685721710))) (.seq (.seq (.w4 238208981781653238 294078483260052938 24981404684193974 404697947097991026) (.w4 294072457607556043 84521075176476702 198094055838124930 69738313946961582)) (.seq (.w4 353327445440798586 84560396378118770 171211610715658213 191618920454368202) (.w4 69737923104936046 353327445482872698 238207173604485414 196264365486445974)))) (.seq (.seq (.seq (.w4 37930799686943186 155984359566285454 147001270961905514 357972997887558646) (.w4 223141858574274694 73397965359092482 84517962398374034 16396679812547638)) (.seq (.w4 163051963261325410 239190862965447450 74667514737398030 197953309835990422) (.w4 148130722830554622 69176716902730034 69738747818485494 196267402070531962))) (.seq (.seq (.w4 404697917326955970 166008502692120651 40885329278337922 102955518082488878) (.w4 353328832859277230 394984590941165002 147990625129138034 40926694149922982)) (.seq (.w4 131662989248634825 386828250435758726 187393411327001870 40885505568473090) (.seq (.w4 213151382469939690 69176996115844158 283517798549497590 158263895157183938) (.w4 210193485547908058 16396679974948034 245809334314406594 194575562869250702)))))) (.seq (.seq (.seq (.seq (.w4 170090229149406666 110315356898792774 285627830150966073 147988834486917038) (.w4 67065912317519674 16403285516818262 245809334314406594 194575562869250702)) (.seq (.w4 191619281137636810 64957722216340082 235818305435141274 402023170478379098) (.w4 204284985129898094 241438668310122590 370635631042298566 196123623743232842))) (.seq (.seq (.w4 238204046822151578 193033501071089830 171214351008078506 138984310806481982) (.w4 210202221700908974 113228465714957506 194436139688732966 294076971431564742)) (.seq (.w4 110310275909096162 401605360375243929 45389401238608490 492600579007698) (.seq (.w4 41448468112539650 401630094935269542 166005088080964645 86908124489912658) (.w4 266770806415108742 76353010294391498 73258323126193918 289290737107930786))))) (.seq (.seq (.seq (.w4 196123623749396774 241445870838942002 191620028370855738 89301073009810034) (.w4 30900943377076714 15978161330920862 110413389444093926 148130722921519786)) (.seq (.w4 138981411596601502 81842171962656686 353327445522057150 194436341668448330) (.w4 67067402714420678 241439849344078530 238204046797775014 15985757928795374))) (.seq (.seq (.w4 240741268659284955 252274587284614650 76354603958735250 194580287216617778) (.w4 196267079788071310 69315332654437826 353328832722708738 294075669943486538)) (.seq (.w4 320999376966718790 131668658659202849 25128378684352306 76354603771695170) (.seq (.w4 350931038307290466 210196595029387066 241438887340479898 238204046797775014) (.w4 383018764864102347 100979261733143006 2871 0))))))))
def a19 : List (Nat × Nat) := [(1208,133605696798816),(2552,18963824918256771522565),(1765,1094462130223038536),(1730,38386973733874591393234949),(1330,1094478072202125409),(2569,22198674923258934112994864462757927523916649283601),(736,8965973404369034592390),(2356,5731464395583237649141841935607983419307589661),(600,73449881335908984421474362),(530,133601334255713),(290,435601808853861347796657870699509735358481),(2943,53336855547007483154355698798220910634),(783,73450508543216941252665361),(2853,240221180440981569261803128390657699532400736803725328),(1895,344406135168096864329542651789543668572176),(2806,316950432567930967145507586077),(2280,3568450014973327548132210029132092943228076048),(2034,42208100635097765208564876166891446319),(717,14190779157131807814438188233993449589118996498375389773276806990480523280)]
noncomputable def s20 := ReplayFast.carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s19,ReplayFast.get4 s19 0) p19).1 a19 = true := by
  simp only [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : ReplayFast.Good4 f s19) : ReplayFast.Good4 f s20 := ReplayFast.splice4 h ok19

def p20 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 220746752726864361 320956671923657730 266773134271917018 69174805684359278) (.w4 67065912314898166 114918573881234114 204287287006007566 245809334538017486)) (.seq (.w4 194575562869250702 191619281137636810 18941825055300210 166004289408151042) (.w4 86486543261576698 394984590994901022 69174805684359278 283517798528263926))) (.seq (.seq (.w4 69315332654437826 353328832722708738 245809334278492194 196264365486445974) (.w4 191623064873011058 404695142471506546 329688680033978779 45541267301409550)) (.seq (.w4 70383794061970 250584362923535870 289290737019984978 24140974016762626) (.w4 122099566195578822 168957401425187086 147426025998456662 204284984938666194)))) (.seq (.seq (.seq (.w4 241445870838942002 245809334344296250 191619281137638030 194575562869250674) (.w4 364169187257062858 415819971328156826 493154608940302 41448468459225090)) (.seq (.w4 402017728793750390 353326152721304974 147567682729218162 394984986037125574) (.w4 80436304348251174 239190862965442866 196264365486445974 191619281137635438))) (.seq (.seq (.w4 110413534625241714 191618546622994406 283517798524324886 370642958281677518) (.w4 196123623742315338 18835989428770202 171070138807689157 255096252155499034)) (.seq (.w4 75292962794122 391461897547360002 148130723019952898 241445870838943486) (.seq (.w4 15974845379585850 370634703246922130 196123623743232842 150527718312973722) (.w4 238204046797768562 266776646579367150 24137241761485070 170090229151771510)))))) (.seq (.seq (.seq (.seq (.w4 37370306653394246 28225512670993038 250309485339944594 231312063117465210) (.w4 42855490958727642 42574355095422386 60729495388358286 22977197825785878)) (.seq (.w4 331508955795227158 3730250017609954 41448468073480206 141094552900535174) (.w4 383017841578545922 126882901103808670 150523973269788650 197953313983103430))) (.seq (.seq (.w4 69739722732802158 353327445482872698 80436304361623586 239190862965442866) (.w4 196264365486445974 238204046797775014 394287761342049518 222161334611809858)) (.seq (.w4 214138627816102610 171210502840189462 138984504033875270 353328832859277230) (.w4 238205498567239974 196264365486445974 315897749317452434 294072345901082658)))) (.seq (.seq (.seq (.w4 361531773405958154 212865487665835565 350234403300382330 315746417050195974) (.w4 353325980968360682 191619190898364530 42855271727563998 196264365499549490)) (.seq (.w4 239193006030789326 213297242454600942 1342574762596522 383024288152364618) (.w4 69739722732677154 353327445482872698 294078281444305190 194575562869250674))) (.seq (.seq (.w4 48344033790727626 66087753780276462 196265799824117946 294075811834046266) (.w4 241623433534313798 131668834752859485 191618490591810074 69176596660031598)) (.seq (.w4 196270116594067190 292141779470719602 315750312704419553 4859852337257614) (.seq (.w4 165971403703654754 205970429089750538 101546115902416662 144185623664071194) (.w4 210193455683278962 148268307991173694 353046967008045442 147991394053064030))))))) (.seq (.seq (.seq (.seq (.seq (.w4 125471149604147314 350931038316203614 241443813550133154 245809334538016194) (.w4 196264365486445974 294075811623931914 4862712758866658 316073564699689282)) (.seq (.w4 148841582902192973 214280155602686138 316031255031781318 11330662792496742) (.w4 69176716997103726 145040764490426102 158259788874192734 245809334286092526))) (.seq (.seq (.w4 194575562869250702 191619281137636810 361489462807599730 236379390053526150) (.w4 241577086479968730 204284980718796802 241443813550133154 81421063306417602)) (.seq (.w4 370634703246922130 37372226504694602 191619281137635982 196264361191479922) (.w4 161327324652311962 207521994506308150 171352210862838526 69176424834864454)))) (.seq (.seq (.seq (.w4 283517798579250934 370642958281677518 196123623742315338 149819654299522458) (.w4 22596081916685550 38925806198790334 212869541861354 79480520770194)) (.seq (.w4 149827016056178178 148138475203399790 89582746657689690 109710097045722562) (.w4 244254311343263930 370639591044222198 196123623743232842 69174805627737774))) (.seq (.seq (.w4 194575567312201462 238204046782434702 404692926519777998 83058585805075) (.w4 352618964844879346 263394609928415878 147990066876848926 122094291975735370)) (.seq (.w4 48347822076398002 242989808540390146 204291173913135226 245809334538017486) (.seq (.w4 194575562869250702 294078251329066442 91557825935220031 193729544450281618) (.w4 101409458757508990 117873880825145990 135041569370474462 122100553990473646)))))) (.seq (.seq (.seq (.seq (.w4 191618778433919694 194434825421657950 329650481516058058 82323828059690) (.w4 66084349308634662 263399957236352082 214135436619089246 197813517284093090)) (.seq (.w4 76354608023672314 69739722921674670 69457582080728954 90432123477231538) (.w4 204291736554768334 81421063306418894 370634703246922130 37372226504694602))) (.seq (.seq (.w4 191619281137635982 196264361191479922 163017484477601178 191614861365156602) (.w4 241445870838941818 194575567204984634 166000982396011215 171067892515934546)) (.seq (.w4 214283900768553386 109427415388985834 24277970659906026 191625594712818114) (.w4 138982390881783922 74672020414728110 121953502802290982 196124113170279046)))) (.seq (.seq (.seq (.w4 238204137016464790 24746964030790350 156013959064266793 361628551970364026) (.w4 15833708473682982 69175617367511154 245809334538020598 48347684653699258)) (.seq (.w4 383017828458500866 194434825395831502 158265243672712650 361667430111715494) (.w4 228910480804876625 244254835375280130 87328343850552354 242987961976690630))) (.seq (.seq (.w4 142501927651977254 121949787559628986 271557452718615174 81421466739087198) (.w4 167128295145277678 69174805736657010 74672020312762102 294078281444305190)) (.seq (.w4 194436109573493474 82865185782306246 36665451095593581 402023170439054686) (.seq (.w4 142504122353783554 24710465481543866 76356321715749582 15555918753892270) (.w4 198096229059989906 69738747821623938 23568250 0))))))))
def a20 : List (Nat × Nat) := [(133,76473523910846245585117201),(2568,2596457948432968574097509897707537),(2245,85740134908316235184802470924866764817),(1885,5192898553917069094516175428648976),(588,1094497866968580255),(179,450252569853097021959114212074739494081891188170980037919225206698109670424698905)]
noncomputable def s21 := ReplayFast.carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s20,ReplayFast.get4 s20 0) p20).1 a20 = true := by
  simp only [s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : ReplayFast.Good4 f s20) : ReplayFast.Good4 f s21 := ReplayFast.splice4 h ok20

def p21 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 353327445281544909 194436139688732966 294076971431564742 404695151260800326) (.w4 279867535967290063 116603326334180430 197812572305296630 76352250086757886)) (.seq (.w4 196269137076883234 70159783378883994 146870351804442882 153618694569263546) (.w4 294078350156698950 417466134665039962 116610756777808034 171212220677817694))) (.seq (.seq (.w4 122093119177042790 197813955287521222 140818566664882298 369367653524639030) (.w4 84656148381501514 158263731809618818 198091504771729646 69738747821623938)) (.seq (.w4 353327445482872698 194436139688732966 294076971431564742 404695151260800326) (.w4 209776006293523767 71844428186258 109712313554899714 213294194102308954)))) (.seq (.seq (.seq (.w4 148130723026507718 269162901200770734 108866488202499582 195984320815237054) (.w4 239190862965450554 196264365486445974 404697917176357030 100849442386778055)) (.seq (.w4 376973581179225942 138981866923824454 353328832859277230 245809334310867042) (.w4 196123623742316710 109470931929601434 383021432140272381 196259902866794530))) (.seq (.seq (.w4 238202715377964442 15560467022286962 193029270645608634 236235203768423778) (.w4 109434437569161014 119000081394897518 138981411703554766 83529977943756158)) (.seq (.w4 77624002785118566 156007980762597294 158265539897133226 198091504771729646) (.seq (.w4 69738747821623938 353327445482872698 194436139688732966 294076971431564742) (.w4 25309913932174662 255510454192902909 357263478172618666 196123628172154910)))))) (.seq (.seq (.seq (.seq (.w4 69739512279404654 170090229236440954 353327445440795974 150666780604570226) (.w4 41456941094907118 37938874232930306 239046955641803518 192605143600139998)) (.seq (.w4 147986042607440006 140811565933203570 156007980514609226 198096229059989906) (.w4 69738747821623938 168956117309792122 103655541963555534 239190862965443762))) (.seq (.seq (.w4 123925592824550806 353328832859277230 82829936985707978 238204046797775014) (.w4 211564204198924474 37940442024840890 18793679891015714 84657896498335930)) (.seq (.w4 198096229059989906 69738747821623938 168956117309792122 103655541963555534) (.w4 239190862965443762 123925592824550806 353328832859277230 82829936985707978)))) (.seq (.seq (.seq (.w4 238204046797775014 110415097646263534 67062571062858498 138982785926506970) (.w4 198096229059989906 69738747821623938 168956117309792122 103655541963555534)) (.seq (.w4 239190862965443762 123925592824550806 353328832859277230 82829936985707978) (.w4 238204046797775014 80488778411246 35817757585517018 18800723468163010))) (.seq (.seq (.w4 15556013054165702 269162901200769362 108866488202499582 168961335776577470) (.w4 103655541963555534 239190862965443762 123925592824550806 353328832859277230)) (.seq (.w4 82829936985707978 238204046797775014 138842756039814382 376967409146997722) (.seq (.w4 147991316787959282 241445870838943598 196265697072717990 386786040808412570) (.w4 41452909113835522 24137636962179742 32304318453089274 171217069759202438))))))) (.seq (.seq (.seq (.seq (.seq (.w4 147991509922162022 195985604811361302 15557477681277222 148132196200285178) (.w4 168966137467181774 404699622321755462 392025925494809959 496886934475522)) (.seq (.w4 216948365171561214 24143980455732582 148132196200285178 168966137467181774) (.w4 150668455840388422 11336813352756583 352629466141491202 138842130060350214))) (.seq (.seq (.w4 212588543880922106 73259770616556706 390902774281344362 168956117270334862) (.w4 156012335547089614 84658025284443002 103661374371334470 245809334286093490)) (.seq (.w4 196123615111617166 148130722836583930 350931038305851054 69738313946961306) (.w4 196267402070531962 170083533486626242 245845558184973638 146022589629536673)))) (.seq (.seq (.seq (.w4 396394577197994754 147991316788085058 241443813550132246 15978135516157378) (.w4 294078513488790522 194575562869250674 356382852083291594 396424650523091338)) (.seq (.w4 197809278023699341 28889602658342398 29354811141330178 324892494015955730) (.w4 16537919788361498 145035047907558290 198094055831969014 69738747775096134))) (.seq (.seq (.w4 353327445482872698 146156369273229342 294078513488790522 194575562869250674) (.w4 404695237075080650 230749740396354807 42855228816304082 70375187218718)) (.seq (.w4 41448459522614290 102783466910584890 324900469924629562 256780471927246902) (.seq (.w4 383021440526388162 89581780150587502 350931038324067182 369367679295228834) (.w4 197956092927481518 241443813550133154 150665518189974978 146156369273229342)))))) (.seq (.seq (.seq (.seq (.w4 246794496734200826 238204046797775014 196264365486445974 155980283642321738) (.w4 147001305263835306 104784907863004662 204291736554768334 146866838659996366)) (.seq (.w4 358675619096145134 250583113049647166 32722709474641066 11329370000010094) (.w4 396392060275851326 148130722895045002 69738425841551278 353327445482872698))) (.seq (.seq (.w4 147567854372589602 370635673867977158 191619281137638246 194575562869250674) (.w4 260904469446071754 358675620309314457 492600874173634 41870685066821634)) (.seq (.w4 260862035220038810 148130722881930234 288870109519220770 69739722779204426) (.w4 197817322581335930 294078350117639578 191619280878637242 198616874961279602)))) (.seq (.seq (.seq (.w4 194440151066020930 69738747819922842 195982942091550586 110456094387152698) (.w4 198798675320055977 358818092970217482 145323364843983938 41728676172206110)) (.seq (.w4 71676592849462 212405462959258 644264469398686 33469312205522090) (.w4 401319800769417837 186977014094958726 69176716944676166 353330439075079926))) (.seq (.seq (.w4 42573985909380554 634879956942854 187012207007040682 89301993050548289) (.w4 148270347839679110 257768112453527398 390205181387678418 171211176923960514)) (.seq (.w4 167126916693567050 77621245418870214 69176596668287854 197956092987909878) (.seq (.w4 195985604811362210 196264365488023354 163044867873643214 77638154789030) (.w4 3027138047968410 492742309249030 302902421824668838 282167330))))))))
def a21 : List (Nat × Nat) := [(1746,133605696585887),(80,10466325051770910026375935167799308),(2816,89731611748361060049996948618809057422),(752,132386564820829777325056169),(232,601696289821350951392001859625),(254,636374630701084503120493781021),(784,76473523996470171358789690),(237,6314440979135124265671866495694307566759927806965840660889853077442275060381217169412),(37,3579600389068298885894066031703999906278899741),(2152,10953016230993072492733756202950798)]
noncomputable def s22 := ReplayFast.carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s21,ReplayFast.get4 s21 0) p21).1 a21 = true := by
  simp only [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : ReplayFast.Good4 f s21) : ReplayFast.Good4 f s22 := ReplayFast.splice4 h ok21

def p22 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 153618200595079585 56088461466079198 255661521173942390 222718095563888546) (.w4 148130696916968814 350931038324066782 70301573116791062 74667472061532106)) (.seq (.w4 197956092987904062 195985604811362210 196264365488023354 147567686939646670) (.w4 64811333561946650 212405498740738 644264469398686 294075498091447466))) (.seq (.seq (.w4 115060166141088482 143026194126150474 355613046597953402 150667055511699605) (.w4 355576633766248902 163055089825026146 245806839028712442 283517798579246586)) (.seq (.w4 194575614556837314 170090229236438474 34422666303182150 35822666837199938) (.w4 194580287216619618 140813898199932946 294078350198900670 195982942045147874)))) (.seq (.seq (.seq (.w4 404696684564129594 202311640939660283 390345308993164434 148840723737420562) (.w4 236231896665107078 191615166294332162 69176716944805998 353330439075079926)) (.seq (.w4 145176657213594226 368487006226284994 363454570494240862 145179693810658878) (.w4 8805727926327826 234826673638020890 148840723737420562 236231896665107078))) (.seq (.seq (.w4 138982790341791922 294078350261684142 15838905415051066 238204046797767658) (.w4 244542030240132334 270435340103419126 142786001083770622 244543074884456130)) (.seq (.w4 325033248732284538 275084076250895570 61151914223666922 243265824731501314) (.seq (.w4 291540728652305066 76354603861744378 108871156808223598 197954778801182550) (.w4 195985604811362210 150666849485006650 294072075183656990 196124959433757410)))))) (.seq (.seq (.seq (.seq (.w4 404696585740817814 323209833482721851 391191743982675678 83023905228594) (.w4 2190955354855754 48347757782696386 246366885590248303 153621297255491474)) (.seq (.w4 97324429385608046 132929609551253466 147991316743130506 350931038316202106) (.w4 210195903546723050 69739722779205650 150665518043438970 148132196200287394))) (.seq (.seq (.w4 353330439031429838 327683953625864818 63544760821684954 278172568899782146) (.w4 22316390482907474 166001806693564758 260439122497313098 122092436223236954)) (.seq (.w4 54116835033284610 383021449309531010 147990693878377286 69176854316911894) (.w4 288870109452510966 283517798579246586 145175317185238466 245799116677778594)))) (.seq (.seq (.seq (.w4 236240143008344358 294081764658712690 194436109573493474 404696637278852550) (.w4 153617633770646343 76355935168824566 294078350261684142 194575567204984634)) (.seq (.w4 11893621522733915 51309086285824018 218608736417677314 391292075419044274) (.w4 2192261193077822 246367645740761538 142500007998853146 389777063375080494))) (.seq (.seq (.w4 147991514356454898 350931038319872122 195985604811361302 113790689734365246) (.w4 370639676777502558 148133415971003238 170090229340641998 196123623742313798)) (.seq (.w4 389820008733414810 246508164123794041 102816571504003566 36663221830095470) (.seq (.w4 236240143141507162 194429933428083874 77620322001032646 350931038286318066) (.w4 191619281137638094 194575567204984634 89626946023922506 50877488951395137))))))) (.seq (.seq (.seq (.seq (.seq (.w4 32585828875043598 156010243888842018 255934698215508530 150662292406474414) (.w4 129412460800447230 138560599228488538 34695220499386410 95775883314270830)) (.seq (.w4 110413028552937962 218640376141124122 150384047363266594 350931038261546862) (.w4 142508395796703034 245803961429726666 238204046797775014 48068146638527999))) (.seq (.seq (.w4 270158358738051902 26111780081047738 142503379548180750 197953309793392674) (.w4 76353684658137346 194580287216619374 86063471754152682 294078350198900670)) (.seq (.w4 145322239424796106 238204046797768778 89583880386842686 217416585544273058) (.w4 36666679455720449 264528378050052822 205829051356614926 156010458903416970)))) (.seq (.seq (.seq (.w4 265932171207846214 121953090347140438 147003577364058090 70865845977814470) (.w4 143485548086233210 86063471754152682 369367679295228426 146298897760851630)) (.seq (.w4 69739722779205650 150665518043438970 245801495977070658 125473395911370546) (.w4 353328832859277230 171208630086735306 191619281137637410 20872449440029298))) (.seq (.seq (.w4 350507580495567806 149544218193625386 205832994205664086 317436018528158586) (.w4 107317555431936654 142778184365314102 312231042209880798 26106870685706886)) (.seq (.w4 147992141380387266 69176154237243506 145314083190941430 197956092987902026) (.seq (.w4 195985604811362210 150666849485006650 171208630011498526 109287725757960282) (.w4 196123623750314278 238204046822151578 356392034723373222 76355935154542606)))))) (.seq (.seq (.seq (.seq (.w4 247495412943392510 143341915871715958 264522438199945862 146165410222380406) (.w4 123921602688390642 288865973463093026 283517798579246586 353044587486057922)) (.seq (.w4 125473395911366690 245801496141303058 350931038300213346 191619281137638094) (.w4 194575567204984634 404695095287812162 362198631826231343 414684751097697490))) (.seq (.seq (.w4 62284733249563270 61160126122105158 168117726953282306 242992170773316034) (.w4 69174805684359278 86063471754159862 140813898240038742 353327445522057150)) (.seq (.w4 241441150786672118 171208630040727738 147290756119860550 206260475512859886) (.w4 370635162824149994 110702303395385390 196123623768132882 350931038300213362)))) (.seq (.seq (.seq (.w4 69738051944125850 196267402070531962 170083533486626242 146441821474067782) (.w4 245801496031070706 203549709325244450 161358088176214410 25555165033605766)) (.seq (.w4 194575511378395878 98311180967024070 241443813550132246 146448139331638730) (.w4 191616755566054562 362155301014018674 362761160838808950 414684751097697490))) (.seq (.seq (.w4 227644788193962630 351217826098647002 83814150306730666 238486127488205838) (.w4 145455769856576762 217374275637550470 148130722836583922 350931038286317726)) (.seq (.w4 288870109452504086 69739722779204426 197817322581335930 294078350117639578) (.seq (.w4 150666750694986466 217416585398784030 310408356990622001 26674334776234254) (.w4 194159054072775406 226978166134871538 0 0))))))))
def a22 : List (Nat × Nat) := [(2526,89728102923699670448988535156838359213),(250,2709803268356210068973152118182806496993320977),(2779,8638076720653097862827351882291464317912003254937907005464593),(1916,95792573233492599640803246310880963704293297829920780),(1553,990414600903503638146028019852),(636,9482720951752133574685),(1544,9482720951754416185373),(1612,36914128468150190953619983293735766114549412630870768650881612375023656200648288890254777889266868273)]
noncomputable def s23 := ReplayFast.carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s22,ReplayFast.get4 s22 0) p22).1 a22 = true := by
  simp only [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : ReplayFast.Good4 f s22) : ReplayFast.Good4 f s23 := ReplayFast.splice4 h ok22

def p23 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 69176854372751665 288865973510678262 69739722779204426 195982942091550586) (.w4 146441954580440890 294077615652801010 404697917176353506 90707886168512819)) (.seq (.w4 132934376864947302 193587312399552674 196121918597829998 138982390861207026) (.w4 146298897738697450 131805118251733058 288870328757457074 283517798579246586))) (.seq (.seq (.w4 69179976871253442 194575567312201462 191619281137638094 257589017908288114) (.w4 27514181309629278 313634758031115922 302094009027596942 132930889464746750)) (.seq (.w4 147991316786253194 98315845181575282 210192574909583546 69739722779205650) (.w4 197817322581335930 238205567240574362 313638592132001006 304070363822893906)))) (.seq (.seq (.seq (.w4 32299427614360718 143911634688614162 214988339736155870 161360218469894178) (.w4 383021436122890998 138418723713650626 147991501468012386 123923037207466098)) (.seq (.w4 74664237740789538 89583880391954494 34414338275869126 69183326864344098) (.w4 245806839028721398 283517798579246586 194575614556837314 217374207097902538))) (.seq (.seq (.w4 238204046797775014 73260782987095278 89301072972582286 161359862028504162) (.w4 153615782460598918 131804027278661934 102951802823976826 74667175691618222)) (.seq (.w4 140813898199932946 196265795791947710 145176756144117186 168955842332790850) (.seq (.w4 191619281137637410 349207263106767474 51159449597712926 492600537318666) (.w4 308990433476019374 167130528428262274 161359256652685942 25966841986230918)))))) (.seq (.seq (.seq (.seq (.w4 15976073977201374 147988202954756802 350931038261547122 288870109452503786) (.w4 69739722779204426 197817322581335930 294078350117639578 150666750694986466)) (.seq (.w4 316458719149403374 391043657638420818 182192484779098118 300410050890761374) (.w4 99717610898785326 135042136413512074 121529821556311982 288870109519218762))) (.seq (.seq (.w4 283517798579246586 149822587763627458 25825829600693642 241439681909435554) (.w4 238208981830669722 328840624541904110 42585702613849926 212001791738474)) (.seq (.w4 32166494006346910 16396705612763626 146019089381658894 171211524846719598) (.w4 147285138300015298 213009687127071326 194441108966811942 76354608023672262)))) (.seq (.seq (.seq (.w4 108871156808224750 197954778801182550 195985604811362210 196264365488023354) (.w4 89584241169210062 238204046797775014 90708207260118254 131672098826820722)) (.seq (.w4 267194693748854466 113788902991006462 221311940595355746 89584241162260538) (.w4 95777893290021050 143486110784228630 98311073735313326 245806838969206858))) (.seq (.seq (.w4 283517798579246586 191619281137638094 238208981739312586 227330608235746806) (.w4 131699676834762398 82289629932477 383159176030002270 153615468928378794)) (.seq (.w4 147990002563883638 69176257316458610 288870109445170934 69739722779204426) (.seq (.w4 197817322581335930 294078350117639578 404697917176353506 64819674679119999) (.w4 355291791540421902 357273807280088934 66788912574038774 92819099054146295))))))) (.seq (.seq (.seq (.seq (.seq (.w4 95777708688476810 353328832859277230 146161819632081522 364447123368282874) (.w4 224833268043023394 33013440258703362 353041400469722914 171211688146834174)) (.seq (.w4 98308964691809678 66784398684391498 145461666910898938 153622667416115502) (.w4 143485887676875510 245806839028715262 283517798579246586 147989989642933698))) (.seq (.seq (.w4 241445870838941818 294076919893534522 404697917176353506 304064754494901743) (.w4 37226051370291966 110413625753276506 232435514858870822 145457024039980526)) (.seq (.w4 226806161574400338 26674442068370038 147991501468013250 123921688605823090) (.w4 210195903546724206 69739722779205650 146161918416068474 135041998918724230)))) (.seq (.seq (.seq (.w4 196269210353731502 191619281137638094 98872537484434034 217477528056961866) (.w4 197953309793389654 214417142394362482 238204046863961054 214453251270053142)) (.seq (.w4 86662581016534289 48354045592804873 214418784122769810 168118353794896642) (.w4 98871008400842846 108864688618933526 140813898240038742 197812520889419710))) (.seq (.seq (.w4 135045121370951326 196269210353731502 170090229236438426 95819395598193990) (.w4 255514633491523653 295207711971548810 243266614800221534 168116154815546346)) (.seq (.w4 111114890633610486 147994344781848670 138980599880421490 131671609172102166) (.seq (.w4 350931038316204014 197954778801182550 195985604811362210 196264365488023354) (.w4 191619281137638094 297422374267460210 26674442092480546 147990393456497346)))))) (.seq (.seq (.seq (.seq (.w4 74663567658258546 140813898240038742 197812520889419710 245802402254367366) (.w4 353332174081429246 170090229236438474 404696585779877190 329677805057772291)) (.seq (.w4 298584479340363782 348546889168388098 33004351961105410 171071178214543354) (.w4 310404229657464870 148553107143334598 76354608023667446 383019112657127498))) (.seq (.seq (.w4 69176596681395870 197956092987909878 195985604811362210 196264365488023354) (.w4 149541082630003406 95775883222128002 191619281137634050 301075690629306994)) (.seq (.w4 168115759757723338 98874508964727198 95776424351306498 117873631715592962) (.w4 131671609172102166 350931038316204014 197954778801182550 195985604811362210)))) (.seq (.seq (.seq (.w4 196264365488023354 191619281137638094 203544619788999282 89729836204492118) (.w4 290836989863596522 99017720186210718 153615782632164514 99155829242531214)) (.seq (.w4 196123623643097734 204291736627384430 69176716932615446 81842171727390454) (.w4 146298897760848270 197954778801182550 195985604811362210 196264365488023354))) (.seq (.seq (.w4 191619281137638094 99197095230511730 240032474673124097 121954924321254022) (.w4 69176716944805998 196269210251765494 191623064877340058 155978213468084850)) (.seq (.w4 87046456677433506 362900270555401250 218779395702984858 15844656317275314) (.seq (.w4 148130722978398270 350931038316203286 114635148953455338 210197329498935394) (.w4 197810837182554130 2065426 0 0))))))))
def a23 : List (Nat × Nat) := [(1611,120900219836843575714513041),(1019,141303553458335),(935,149916247450661080362508461),(189,5152286674852688311862941199114257),(2019,2810231495502931572940889262883215074470363208),(789,18743045039498041237677),(615,135409137399095153818591389),(704,133605696577695),(1371,73449955149892031469068333),(15,558179690027859048121633161558079462643474863366859778200984677696009085795739763553436147729)]
noncomputable def s24 := ReplayFast.carry4 6 s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s23,ReplayFast.get4 s23 0) p23).1 a23 = true := by
  simp only [s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : ReplayFast.Good4 f s23) : ReplayFast.Good4 f s24 := ReplayFast.splice4 h ok23

def p24 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 158264530528305213 283517798549495258 370642958281677518 194575562869250918) (.w4 238204046913246666 348545887160478958 156010840898474606 310398182218993666)) (.seq (.w4 153623066782013510 171208273468260414 350931038261546262 158263809035536458) (.w4 108868652957635910 196123623750314278 140813898240038742 353327445522057150))) (.seq (.seq (.w4 241441150786672118 36709650488959142 36666704991295525 69176716991206898) (.w4 370642958324016886 194436109668916070 36703289601758662 46232284259745989)) (.seq (.w4 241154929849205930 350931038329963234 194575567312198350 191623064875242178) (.w4 131385447256660594 5704259888949894 247491634604999574 76356012629232398)))) (.seq (.seq (.seq (.w4 67063691807231426 197810837267224406 15978199811432550 69738747858456978) (.w4 36667272007327610 217513149219674954 69176716990943410 370636554487277302)) (.seq (.w4 148129232672856934 196123623849532110 170090229194364314 217557323025552710) (.w4 218217532413911461 217514476234812038 147991454182610898 350931038319873790))) (.seq (.seq (.w4 140813898240038742 197812520889419710 99161829154558658 194576945805596106) (.w4 294078483212478266 404697917176353506 72226637256659 41459248580077466)) (.seq (.w4 31745471470049982 167130331004208174 132935777058233414 26670254763743290) (.seq (.w4 69176596685587166 74664946368325366 197956092987901810 195985604811362210) (.w4 214559525858907638 99161829154558658 194576945805596106 294078483212478266)))))) (.seq (.seq (.seq (.seq (.w4 404697917176353506 193727934073307871 132933560936503574 69176596618881670) (.w4 69738425695938294 195982942091550586 99576237851748154 33004183431392494)) (.seq (.w4 241164443201775554 15554531292152546 252279500722213266 194148153455747702) (.w4 69176257316458606 246794496696985334 210193485593253270 69739722779205650))) (.seq (.seq (.w4 35964465033846650 36667272024625922 148132195918228642 143492652074867406) (.w4 191619281137638218 153586333296040562 121952759900734198 147986588001966034)) (.seq (.w4 197954778801182550 195985604811362210 99161829254043126 194576945805596106) (.w4 353327312272433318 192987401196870258 153615782632168922 147989190708505222)))) (.seq (.seq (.seq (.w4 245806839028714518 283517798579246586 246794496811668930 241439681818995874) (.w4 191619281137641274 194575562869250674 214243533647189450 158269998136101934)) (.seq (.w4 147986283097955802 108871156808224622 197954778801182550 195985604811362210) (.w4 246794496761075190 241439681818995874 191619281137641274 194575562869250674))) (.seq (.seq (.w4 283631917179803082 146862792568539478 192748582605102182 100000662093765810) (.w4 197812525101422430 129411717756294654 98315845181574910 195985604811361662)) (.seq (.w4 70159783378881034 146307401851021570 196270116388801722 404698015963355762) (.seq (.w4 21744446629251415 41591284326142574 32726295771289510 35962884565574654) (.w4 171210128939749514 192743999779576934 108863447415328922 70159783365512574))))))) (.seq (.seq (.seq (.seq (.seq (.w4 114635149074180354 383021131305910998 288870109445427298 283517798579246586) (.w4 84091149840225730 370633294602512102 148129232672856934 196123623849532110)) (.seq (.w4 245802402314524058 191619281137633354 200871676957104754 354036213686020050) (.w4 250583100164603922 40744767785731242 259732033476825490 197950221834065834))) (.seq (.seq (.w4 108864967833753086 90429817274304446 204291736554768334 114635119148210894) (.w4 196123623750314278 161356310118733210 404695151260800326 312790843877660587)) (.seq (.w4 166000947714792710 104080133707989018 197811021712267814 70159783378884094) (.w4 353328832722708738 238204046789640918 150144066021298274 915298586668153)))) (.seq (.seq (.seq (.w4 25544388876375578 389079121329356982 6409644025389802 42865090061206026) (.w4 41869404933390350 31464258286716062 146019724906923054 134200533296941770)) (.seq (.w4 147991501585322130 69176635328236994 146301053790660342 132931481955404986) (.w4 210193485548038790 69739722779205650 16401954152456058 36668006590515542))) (.seq (.seq (.w4 99161829350254886 194439622903140466 143487858891363782 170090229081119562) (.w4 134240729919198534 166011024033780885 109987242690020782 395126998990782482)) (.seq (.w4 40748332608324778 171211700840637438 149539463457610854 134198415961818022) (.seq (.w4 84095152627974610 25554546814291650 108871156808224878 288870109452504446) (.w4 69739722779204426 143487906137317242 99161829350254886 194439622903140466)))))) (.seq (.seq (.seq (.seq (.w4 161361519912490438 191619281137632274 350413511990909554 366843132119295925) (.w4 53411184688039614 211129855186174 42152151551639554 52144023305782430)) (.seq (.w4 35964966327387046 69176716985307226 238208981781653238 264763498587559370) (.w4 167130597257971950 267757510459589070 32863468432327814 86065494720188514))) (.seq (.seq (.w4 246794496696979490 210193477003318678 69739722779205650 197817322581335930) (.w4 25691959824029082 238204046798688746 278704228186661030 166001518975058390)) (.seq (.w4 117453820115619930 158263697497071138 268885300230162866 320112638065973086) (.w4 356429378302182106 161361421273338126 246794496734200850 245802402224090274)))) (.seq (.seq (.seq (.w4 197671787613063242 117873880780576246 129411902332536798 194580287216619298) (.w4 241443813550132246 196264275267887270 404697917326955970 109714795854334027)) (.seq (.w4 158270672299822082 108864963585447418 241443813550131478 74667656730187202) (.w4 170090229241424166 196123623742313798 245845558145914266 323063361975299317))) (.seq (.seq (.w4 246091423416389902 76353538668305226 140818566664884078 195984320815237054) (.w4 370634454259803962 191619281137638246 194575562869250674 57606677657490890)) (.seq (.w4 55392156762832898 147425978844120446 148133716463519234 108871156808224622) (.seq (.w4 210338157353043902 194436371733219402 149821045867353542 146165740952427150) (.w4 235426001853032250 0 0 0))))))))
def a24 : List (Nat × Nat) := [(1514,2709781490617521002257202685088311302684934161),(1066,186346119414979022794172100998940553916377432284463121),(294,3579607192388534944700383734665376306752233513),(255,9445827380035522633773),(530,16309289119),(1746,601706566059892214986275954733),(2295,42540225045306470016418562803553927213),(1672,191584141662315596230080095667975075898101539990274093)]
noncomputable def s25 := ReplayFast.carry4 6 s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s24,ReplayFast.get4 s24 0) p24).1 a24 = true := by
  simp only [s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : ReplayFast.Good4 f s24) : ReplayFast.Good4 f s25 := ReplayFast.splice4 h ok24

def p25 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 191619281137637921 223533500663798386 235394816105712650 67907429717710746) (.w4 149824520612811518 123925592826123762 350931038317383262 283517798524324886)) (.seq (.w4 74672020270422734 194436371733221434 161361519912490438 238204046797775014) (.w4 212590544528321774 108866681493195786 196267079788071190 404697917326955970))) (.seq (.seq (.w4 149543509353860107 269163747365686318 158270672299822090 135042136419538426) (.w4 81842171962656686 146158160333048450 383024288152358282 196123623750314278)) (.seq (.w4 195985604811362210 241441150786676538 238204046797775014 64961398856330478) (.w4 915985860208726 352763275689529350 14995764579208122 258467981711054182)))) (.seq (.seq (.seq (.w4 243690012865270030 108164879571816130 147991514356457290 76352250058575986) (.w4 94649283201928798 204291736553981878 49472948896337978 66079594484406106)) (.seq (.w4 69176717057530706 383024288152364790 140815388669846126 353327445522057150) (.w4 194575511331215198 170090229236438474 243734495859643718 61020608591637657))) (.seq (.seq (.w4 21607665047903054 183036591069693110 281128903451022406 71663724077642) (.w4 66077760737716274 283660962839829311 284081714961521842 14988991476994386)) (.seq (.w4 16822556050788390 239189849163631610 243691460170812554 269171216339242026) (.seq (.w4 383020796368328534 198094055881908846 117873880780574830 138982390892529786) (.w4 140811179583539118 195984320815237054 210475192511440698 294078513488793658)))))) (.seq (.seq (.seq (.seq (.w4 194436109573493474 404696637278852550 283659665658126959 69176072697217442) (.w4 210342959087298294 170090229207599178 194434825421657414 153583043155400138)) (.seq (.w4 185427944074190730 281127696568622150 71663724077642 121952119693322290) (.w4 135039950234652782 239187860578181742 66078529458865534 138985779606787926))) (.seq (.seq (.w4 107879711114987438 204284924776617882 283517798549493246 109574917382544078) (.w4 196123623865653086 294078513326396826 197954546782376674 215546920647372014)) (.seq (.w4 21604499453582158 235395404491718658 101131574187197990 239189776039610198) (.w4 147989968089189526 370634454259798130 210480423725767526 69176716987930054)))) (.seq (.seq (.seq (.w4 170090229236442870 196265697072715078 317866635255453082 59191136923353266) (.w4 106893337348215438 153619729707372626 145454880799132426 281834566466608522)) (.seq (.w4 246082842161392090 148130722836583930 350931038319873302 283517798536252438) (.w4 210342959044958926 370636636103313482 191619281137638246 194575562869250674))) (.seq (.seq (.w4 404700111862044106 269167947990999663 146163250002463754 170090229241424166) (.w4 196123623742313798 269207981212898714 266067458086210829 198094055994104590)) (.seq (.w4 69738313946959126 109568595190685562 36385706883623206 210481128189534830) (.seq (.w4 69176716987930054 196269210251765494 191619281137636762 171038670910331506) (.w4 144616919742746398 191620127156410234 69176635298353266 238208981781653238))))))) (.seq (.seq (.seq (.seq (.seq (.w4 161324506958075338 147003543218225630 43138043995426594 70383777284314) (.w4 250734884320903558 6264327974359066 212589076630146042 113086018710346382)) (.seq (.w4 156007954892918878 36385706881653626 269167956331930222 148132251844810126) (.w4 138982051565475502 69738747964098478 353327445482872698 146162304850138970))) (.seq (.seq (.w4 170090229241424166 196123623742313798 123966893230200218 210192948576069681) (.w4 44684155057019454 254805439896158426 167125795382296754 148135460098740562)) (.seq (.w4 147004904480771350 145033252527082750 153615426055900162 116187397557136226) (.w4 370635497925447106 94650421426854758 210478894841399230 241445870838941818)))) (.seq (.seq (.seq (.w4 196260706187552570 194575562869252262 404697917176353506 36385204162301183) (.w4 142500763715841102 357548113956383366 69176596552286822 146166664397268726)) (.seq (.w4 74667656544190890 196123623794349514 238204046797772186 633569017572590) (.w4 17812992477830086 156007533802233374 314483018297314230 49480276191282262))) (.seq (.seq (.w4 147005230992003186 196260706187542954 194575562869252262 13025487083475682) (.w4 213393735712965090 171208518284936202 171357334887148166 16541179629863394)) (.seq (.w4 390762324484362862 146023263939399742 281830121273236038 197953314056506342) (.seq (.w4 129410450752738814 94649283402991534 241443813550133154 150663941936977346) (.w4 370638598809390530 194575562869250918 170090229161858506 94693495691351366)))))) (.seq (.seq (.seq (.seq (.w4 96486884915612945 197811640254008202 350931038300214782 78463290864765858) (.w4 204291736553981878 210475192644606670 238204046797775014 194575567164216774)) (.seq (.w4 39065700845202670 237188902401803646 171208806040808694 141522323118428926) (.w4 104086421601722970 113091082633678874 197806997496737258 204284984985327098))) (.seq (.seq (.w4 283517798579244054 210342959044958926 210476257607747658 170090229241424166) (.w4 196123623742313798 413604644265465242 260579864394274917 415815324120327322)) (.seq (.w4 145034480833989866 239189849108450310 413561797602650978 13019525532813106) (.w4 204284984985327098 108871156808222842 195984320815237054 146158160333055802)))) (.seq (.seq (.seq (.w4 210476257582846138 196123623750314278 294075906281248154 94653230329565922) (.w4 31039489215933678 254950382052377046 73118225544839646 112945388598922638)) (.seq (.w4 212590506759360782 204286509698587278 69175617366329310 283517798549497590) (.w4 146166664354929358 194436371733220394 161361519912490438 70908860159300934))) (.seq (.seq (.w4 387954064636318869 49470419144737674 142784596560777982 383024288051171010) (.w4 146870480725411062 281831508485276074 70865790110739298 4856738328151726)) (.seq (.w4 161358418777014274 76354603775366650 108863447604332462 195985604811362210) (.seq (.w4 369367679295228426 210342959087294126 109567916543641674 294078513488795486) (.w4 90466290050994914 0 0 0))))))))
def a25 : List (Nat × Nat) := [(770,601701428125163373457361305658),(1912,9445827463606997057581),(880,9445827463598339129389),(2572,10425475487313989447685046939148314),(642,2709859084136757388472481667529609964236963885)]
noncomputable def s26 := ReplayFast.carry4 6 s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s25,ReplayFast.get4 s25 0) p25).1 a25 = true := by
  simp only [s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : ReplayFast.Good4 f s25) : ReplayFast.Good4 f s26 := ReplayFast.splice4 h ok25

def p26 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.w4 194575562869246473 283061034421786058 182787273495221330 244676884521102089) (.w4 230748709296874978 366274890632468414 210196663845717374 383024288089313242)) (.seq (.w4 42433901407831286 102953988894556774 109568565083705250 281831276719837210) (.seq (.w4 69738747821755534 246794496809967482 390762324389336570 241445870838941818) (.w4 196260706187552570 194575562869252262 404697917176353506 104781798449647647)))) (.seq (.seq (.w4 69456345012963278 241441395762595762 353327312272433318 369413072808647282) (.seq (.w4 208934686519010257 199223615243490374 74667656544190890 196123623794349514) (.w4 238204046797772186 148971995373317358 353187184867742466 362052418041094746))) (.seq (.w4 71758510101134 153619394517602334 146300070515515126 148132251844810230) (.seq (.w4 350931038261548718 283517798579244054 210342959044958926 246794496823461962) (.w4 238204046797775014 196264365486445974 404693407397646522 243448098959300087))))) (.seq (.seq (.seq (.w4 44969985135547133 65661466515286662 775432770225354 13440848897310734) (.w4 156007954938406962 210199129132041598 122092002539412254 112945388596169962)) (.seq (.w4 108302185381302366 239189849207278586 197950621088028150 204284984938665470) (.seq (.w4 108871156808222842 195984320815237054 210475192511440698 294078513488793658) (.w4 194436109573493474 150665470797485510 153582545134882242 218500171475528558)))) (.seq (.seq (.w4 383024288089577302 69174805684359278 140811565922199286 195984320815237054) (.seq (.w4 370636635976836922 191619281137638246 194575562869250674 404695112524568010) (.w4 200912190257139231 211606194865115274 133490815569954410 298579810729000966))) (.seq (.w4 149816708072024962 171208630100889118 147285129599716598 107737848226582582) (.seq (.w4 158270672387506582 197951059230788106 204284984938665470 69739722671066134) (.w4 353327445482872698 146162304850138970 170090229241424166 196123623742313798)))))) (.seq (.seq (.seq (.seq (.w4 146203416390342042 156018305580213249 278172866405795166 116886802951377666) (.w4 171352348238351406 245798459616070658 390759919341087066 21467391297260942)) (.seq (.w4 198094055755547366 350931038261547118 69739134260546582 353327445482872698) (.seq (.w4 113087040876517210 170090229241424166 196123623742313798 404695245711021466) (.w4 167126959595097471 362619663181479938 149539351685432822 195981782238831646)))) (.seq (.seq (.w4 69176596668289134 121953502902429430 49474452209471170 294076971319891802) (.seq (.w4 170087192652354966 225500698609521990 328843378798437330 200480558645576978) (.w4 339539509485963066 383722400703521786 49473747747804414 74667656625985366))) (.seq (.w4 196123623794349514 238204046797772186 156008483283309823 147991917932911402) (.seq (.w4 350931038286319730 191619311257590478 294078513488792618 194575562869250674) (.w4 244676883600086474 389925050599670670 308854188681139350 21604499442435758))))) (.seq (.seq (.seq (.w4 167126959612559362 25543938038638850 153619394639626666 109576059921047370) (.w4 171212375163080386 236372960480139094 197951875247450758 76354608023672318)) (.seq (.w4 108871156808223598 241443813550133154 74667656730187202 246794496732762174) (.seq (.w4 238204046797775014 196264365486445974 317866635251657966 361203955772489906) (.w4 369368800371872510 145456955210273258 147002744042623246 246227745991892746)))) (.seq (.seq (.w4 113087036762691430 76353684605833326 140818566664884078 195984320815237054) (.seq (.w4 210475192511440698 170090229241424166 196123623742313798 146160350753265050) (.w4 91557623185779950 88037601901354878 117875860863387678 350931038316202106))) (.seq (.w4 246794496823469882 383021543655150998 161361468374450870 24281904811803306) (.seq (.w4 241439621974006414 238204046797775014 46243275409627763 59180304993158030) (.w4 144333984602984786 258607366170420114 4517369678890 0)))))))
def a26 : List (Nat × Nat) := [(1298,11068609420570451591173),(2624,8966126530605260071081),(1038,1094497859048701997),(2875,1094497866497916973),(1692,1153055110302531629),(1051,456345794786937090983434117920063192095995140507230862000546443458482926374216318734550949904)]
noncomputable def s27 := ReplayFast.carry4 6 s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s26,ReplayFast.get4 s26 0) p26).1 a26 = true := by
  simp only [s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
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
  let v : Nat := (if page < 49 then (if page < 24 then (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then 0x280e5018a02940428065008a00940027fe4ff89fe93fc27f64fe89fc93f827ee4fd89fa93f427e64fc89f890511dec33cc58f8a8f14f029dc5360a6a14b629185188889104a1f143dc860d0b6216a82d405460a7814e0227844c07f80de016b81f303e407c0098812f025c04b009180a70036006400c0014 else (if page < 2 then 0x288e5118a22944428865108a209440287e50f8a1e943c287650e8a1c9438286e50d8a1a9434286650c8a189430285e50b8a16942c285650a8a149428284e5098a12942428465088a109420283e5078a0e941c28365068a0c9418282e5058a0a941428265048a089410281e5038a06940c28165028a049408 else 0x2910521ca4314852908520ca411481290051fca3f147d28f851eca3d147928f051dca3b147528e851cca39147128e051bca37146d28d851aca35146928d0519ca33146528c8518ca31146128c0517ca2f145d28b8516ca2d145928b0515ca2b145528a8514ca29145128a0513ca27144c28965128a249448)) else (if page < 4 then 0x2990531ca6314c52988530ca6114c1298052fca5f14bd297852eca5d14b9297052dca5b14b5296852cca5914b1296052bca5714ad295852aca5514a92950529ca5314a52948528ca5114a12940527ca4f149d2938526ca4d14992930525ca4b14952928524ca4914912920523ca47148d2918522ca451489 else (if page < 5 then 0x2a125420a8395062a0a5410a8195022a025400a7f94fe29fa53f0a7d94fa29f253e0a7b94f629ea53d0a7994f229e253c0a7794ee29da53aca7514e929d0539ca7314e529c8538ca7114e129c0537ca6f14dd29b8536ca6d14d929b0535ca6b14d529a8534ca6914d129a0533ca6714cd2998532ca6514c9 else 0x2a925520aa395462a8a5510aa195422a825500a9f953e2a7a54f0a9d953a2a7254e0a9b95362a6a54d0a9995322a6254c0a97952e2a5a54b0a95952a2a5254a0a9395262a4a5490a9195222a425480a8f951e2a3a5470a8d951a2a325460a8b95162a2a5450a8995122a225440a87950e2a1a5430a85950a))) else (if page < 9 then (if page < 7 then 0x2b18562cac515892b10561cac315852b08560cac115812b0055fcabf157d2af855ecabd15792af055d8aba95742ae655c8ab895702ade55b8ab6956c2ad655a8ab495682ace5598ab295642ac65584ab0155f2abc5574aae155b2ab45564aac15572aac5550aa995522aa25540aa7954e2a9a5530aa5954a else (if page < 8 then 0x2b9c5734ae615cb2b945724ae415c72b8c5714ae215c32b845704ae015bf2b7c56f4ade15bb2b7456e4adc15b72b6c56d4ada15b32b6456c4ad815af2b5c56b4ad615ab2b5456a4ad415a72b4c5694ad215a32b445684ad0159f2b3c5674ace159b2b345660acb95962b2a564cac915912b20563cac7158d else 0x2c1e5838b06960c2c165828b0496072c0c5814b0216032c045804b0015ff2bfc57f4afe15fb2bf457e4afc15f72bec57d4afa15f32be457c4af815ef2bdc57b4af615eb2bd457a4af415e72bcc5794af215e32bc45784af015df2bbc5774aee15db2bb45764aec15d72bac5754aea15d32ba45744ae815cf)) else (if page < 10 then 0x2ca0593cb27164d2c98592cb2516492c90591cb2316452c88590cb2116412c8058fcb1f163d2c7858ecb1c96382c6e58d8b1a96342c6658c8b1896302c5e58b8b16962c2c5658a8b1496282c4e5898b1296242c465888b1096202c3e5878b0e961c2c365868b0c96182c2e5858b0a96142c265848b089610 else (if page < 11 then 0x2d205a3cb47168d2d185a2cb4516892d105a1cb4316852d085a0cb4116812d0059fcb3f167d2cf859ecb3d16792cf059dcb3b16752ce859ccb3916712ce059bcb37166d2cd859acb3516692cd0599cb3316652cc8598cb3116612cc0597cb2f165d2cb8596cb2d16592cb0595cb2b16552ca8594cb291651 else 0x2da05b3cb6716cd2d985b2cb6516c92d905b1cb6316c52d885b0cb6116c12d805afcb5f16bd2d785aecb5d16b92d705adcb5b16b52d685accb5916b12d605abcb5716ad2d585aacb5516a92d505a9cb5316a52d485a8cb5116a12d405a7cb4f169d2d385a6cb4d16992d305a5cb4b16952d285a4cb491691)))) else (if page < 18 then (if page < 15 then (if page < 13 then 0x2e205c3cb87170d2e185c2cb8517092e105c1cb8317052e085c0cb8117012e005bfcb7f16fd2df85becb7d16f92df05bdcb7b16f52de85bccb7916f12de05bbcb7716ed2dd85bacb7516e92dd05b9cb7316e52dc85b8cb7116e12dc05b7cb6f16dd2db85b6cb6d16d92db05b5cb6b16d52da85b4cb6916d1 else (if page < 14 then 0x2ea45d44ba8174f2e9c5d34ba6174b2e945d24ba417472e8c5d14ba217432e845d04ba0173f2e7c5cf4b9e173b2e745ce4b9c17372e6c5cd4b9997322e625cc0b97972e2e5a5cb0b9597292e505c9cb9317252e485c8cb9117212e405c7cb8f171d2e385c6cb8d17192e305c5cb8b17152e285c4cb891711 else 0x2f305e5cbcb17952f285e4cbc917912f1e5e38bc6978c2f165e28bc497882f0e5e18bc297842f065e08bc097802efe5df8bbe977c2ef65de8bbc97782eee5dd8bba97742ee65dc8bb897702ede5db8bb6976c2ed65da8bb497682ecc5d90bb197622ec25d80baf175d2eb85d68bac17572eac5d54baa1753)) else (if page < 16 then 0x2fb65f68bec97d82fae5f58bea97d42fa65f48be897d02f9e5f38be697cc2f965f28be497c82f8e5f18be297c42f865f08be097c02f7e5ef8bde97bc2f765ee8bdc97b82f6e5ed8bda97b42f665ec8bd817af2f5c5eb4bd617ab2f545ea4bd417a72f4c5e94bd217a32f445e84bcf979e2f3a5e6cbcd1799 else (if page < 17 then 0x30366068c0c9818302e6058c0a981430266048c089810301e6038c06980c30166028c049808300e6018c02980430066008c0098002ffe5ff8bfe97fc2ff65fe8bfc97f82fee5fd8bfa97f42fe65fc8bf897f02fde5fb8bf697ec2fd65fa8bf497e82fce5f98bf297e42fc65f88bf097e02fbe5f78bee97dc else 0x30b66168c2c985830ae6158c2a985430a66148c289850309e6138c26984c30966128c249848308e6118c22984430866108c209840307e60f8c1e983c307660e8c1c9838306e60d8c1a9834306660c8c189830305e60b8c16982c305660a8c149828304e6098c12982430466088c109820303e6078c0e981c))) else (if page < 21 then (if page < 19 then 0x31366268c4c9898312e6258c4a989431266248c489890311e6238c46988c31166228c449888310e6218c42988431066208c40988030fe61f8c3e987c30f661e8c3c987830ee61d8c3a987430e661c8c38987030de61b8c36986c30d661a8c34986830ce6198c32986430c66188c30986030be6178c2e985c else (if page < 20 then 0x31b66368c6c98d831ae6358c6a98d431a66348c6898d0319e6338c6698cc31966328c6498c8318e6318c6298c431866308c6098c0317e62f8c5e98bc317662e8c5c98b8316e62d8c5a98b4316662c8c5898b0315e62b8c5698ac315662a8c5498a8314e6298c5298a431466288c5098a0313e6278c4e989c else 0x32366468c8c9918322e6458c8a991432266448c889910321e6438c86990c32166428c849908320e6418c82990432066408c80990031fe63f8c7e98fc31f663e8c7c98f831ee63d8c7a98f431e663c8c7898f031de63b8c7698ec31d663a8c7498e831ce6398c7298e431c66388c7098e031be6378c6e98dc)) else (if page < 22 then 0x32b8656ccad195932b0655ccab195532a8654cca9195132a0653cca7194d3298652cca519493290651cca319453288650cca11941328064fcc9f193d327864ecc9d1939327064dcc9b1935326864ccc991931325e64b8c96992c325664a8c949928324e6498c92992432466488c909920323e6478c8e991c else (if page < 23 then 0x3338666cccd19993330665cccb19953328664ccc919913320663ccc7198d3318662ccc519893310661ccc319853308660ccc11981330065fccbf197d32f865eccbd197932f065dccbb197532e865cccb9197132e065bccb7196d32d865accb5196932d0659ccb3196532c8658ccb1196132c0657ccaf195d else 0x33ba6770ced99da33b26760ceb99d633aa6750ce999d233a26740ce799ce3398672cce519c93390671cce319c53388670cce119c1338066fccdf19bd337866eccdd19b9337066dccdb19b5336866cccd919b1336066bccd719ad335866accd519a93350669ccd319a53348668ccd119a13340667cccf199d))))) else (if page < 36 then (if page < 30 then (if page < 27 then (if page < 25 then 0x343a6870d0d9a1a34326860d0b9a16342a6850d099a1234226840d079a0e341a6830d059a0a34126820d039a06340a6810d019a0234026800cff99fe33fa67f0cfd99fa33f267e0cfb99f633ea67d0cf999f233e267c0cf799ee33da67b0cf599ea33d267a0cf399e633ca6790cf199e233c26780cef99de else (if page < 26 then 0x34ba6970d2d9a5a34b26960d2b9a5634aa6950d299a5234a26940d279a4e349a6930d259a4a34926920d239a46348a6910d219a4234826900d1f9a3e347a68f0d1d9a3a347268e0d1b9a36346a68d0d199a32346268c0d179a2e345a68b0d159a2a345268a0d139a26344a6890d119a2234426880d0f9a1e else 0x353a6a70d4d9a9a35326a60d4b9a96352a6a50d499a9235226a40d479a8e351a6a30d459a8a35126a20d439a86350a6a10d419a8235026a00d3f9a7e34fa69f0d3d9a7a34f269e0d3b9a7634ea69d0d399a7234e269c0d379a6e34da69b0d359a6a34d269a0d339a6634ca6990d319a6234c26980d2f9a5e)) else (if page < 28 then 0x35ba6b70d6d9ada35b26b60d6b9ad635aa6b50d699ad235a26b40d679ace359a6b30d659aca35926b20d639ac6358a6b10d619ac235826b00d5f9abe357a6af0d5d9aba35726ae0d5b9ab6356a6ad0d599ab235626ac0d579aae355a6ab0d559aaa35526aa0d539aa6354a6a90d519aa235426a80d4f9a9e else (if page < 29 then 0x363a6c70d8d9b1a36326c60d8b9b16362a6c50d899b1236226c40d879b0e361a6c30d859b0a36126c20d839b06360a6c10d819b0236026c00d7f9afe35fa6bf0d7d9afa35f26be0d7b9af635ea6bd0d799af235e26bc0d779aee35da6bb0d759aea35d26ba0d739ae635ca6b90d719ae235c26b80d6f9ade else 0x36ba6d70dad9b5a36b26d60dab9b5636aa6d50da99b5236a26d40da79b4e369a6d30da59b4a36926d20da39b46368a6d10da19b4236826d00d9f9b3e367a6cf0d9d9b3a36726ce0d9b9b36366a6cd0d999b3236626cc0d979b2e365a6cb0d959b2a36526ca0d939b26364a6c90d919b2236426c80d8f9b1e))) else (if page < 33 then (if page < 31 then 0x373a6e70dcd9b9a37326e60dcb9b96372a6e50dc99b9237226e40dc79b8e371a6e30dc59b8a37126e20dc39b86370a6e10dc19b8237026e00dbf9b7e36fa6df0dbd9b7a36f26de0dbb9b7636ea6dd0db99b7236e26dc0db79b6e36da6db0db59b6a36d26da0db39b6636ca6d90db19b6236c26d80daf9b5e else (if page < 32 then 0x37ba6f70ded9bda37b26f60deb9bd637aa6f50de99bd237a26f40de79bce379a6f30de59bca37926f20de39bc6378a6f10de19bc237826f00ddf9bbe377a6ef0ddd9bba37726ee0ddb9bb6376a6ed0dd99bb237626ec0dd79bae375a6eb0dd59baa37526ea0dd39ba6374a6e90dd19ba237426e80dcf9b9e else 0x383c7074e0e1c1b38347064e0c1c17382c7054e0a1c1338247044e081c0f381c7034e061c0b38127020e039c06380a7010e019c0238027000dff9bfe37fa6ff0dfd9bfa37f26fe0dfb9bf637ea6fd0df99bf237e26fc0df79bee37da6fb0df59bea37d26fa0df39be637ca6f90df19be237c26f80def9bde)) else (if page < 34 then 0x38c0717ce2f1c5d38b8716ce2d1c5938b0715ce2b1c5538a8714ce291c5138a0713ce269c4c38967128e249c48388e7118e229c4438867108e209c40387e70f8e1e9c3b387470e4e1c1c37386c70d4e1a1c33386470c4e181c2f385c70b4e161c2b385470a4e141c27384c7094e121c2338447084e101c1f else (if page < 35 then 0x39447284e501c9f393c7274e4d9c9a39327260e4b9c96392a7250e499c9239227240e479c8e391a7230e459c8a39127220e439c86390a7210e419c8239027200e3f9c7e38fa71f0e3d9c7a38f271e0e3b9c7638ea71d0e399c7238e271c0e379c6e38d871ace351c6938d0719ce331c6538c8718ce311c61 else 0x39c47384e701cdf39bc7374e6e1cdb39b47364e6c1cd739ac7354e6a1cd339a47344e681ccf399c7334e661ccb39947324e641cc7398c7314e621cc339847304e601cbf397c72f4e5e1cbb397472e4e5c1cb7396c72d4e5a1cb3396472c4e581caf395c72b4e561cab395472a4e541ca7394c7294e521ca3)))) else (if page < 42 then (if page < 39 then (if page < 37 then 0x3a447484e901d1f3a3c7474e8e1d1b3a347464e8c1d173a2c7454e8a1d133a247444e881d0f3a1c7434e861d0b3a147424e841d073a0c7414e821d033a047404e801cff39fc73f4e7e1cfb39f473e4e7c1cf739ec73d4e7a1cf339e473c4e781cef39dc73b4e761ceb39d473a4e741ce739cc7394e721ce3 else (if page < 38 then 0x3ac47584eb01d5f3abc7574eae1d5b3ab47564eac1d573aac7554eaa1d533aa47544ea81d4f3a9c7534ea61d4b3a947524ea41d473a8c7514ea21d433a847504ea01d3f3a7c74f4e9e1d3b3a7474e4e9c1d373a6c74d4e9a1d333a6474c4e981d2f3a5c74b4e961d2b3a5474a4e941d273a4c7494e921d23 else 0x3b447684ed01d9f3b3c7674ece1d9b3b347664ecc1d973b2c7654eca1d933b247644ec81d8f3b1c7634ec61d8b3b147624ec41d873b0c7614ec21d833b047604ec01d7f3afc75f4ebe1d7b3af475e4ebc1d773aec75d4eba1d733ae475c4eb81d6f3adc75b4eb61d6b3ad475a4eb41d673acc7594eb21d63)) else (if page < 40 then 0x3bc8778cef11de13bc0777ceef1ddd3bb67768eec9dd83bae7758eea9dd43ba67748ee89dd03b9e7738ee69dcc3b967728ee49dc83b8e7718ee29dc43b867708ee09dc03b7e76f8ede9dbc3b7676e8edc9db83b6e76d8eda9db43b6676c8ed81daf3b5c76b4ed61dab3b5476a4ed41da73b4c7694ed21da3 else (if page < 41 then 0x3c48788cf111e213c40787cf0f1e1d3c38786cf0d1e193c30785cf0b1e153c28784cf091e113c20783cf071e0d3c18782cf051e093c10781cf031e053c08780cf011e013c0077fceff1dfd3bf877ecefd1df93bf077dcefb1df53be877ccef91df13be077bcef71ded3bd877acef51de93bd0779cef31de5 else 0x3cc8798cf311e613cc0797cf2f1e5d3cb8796cf2d1e593cb0795cf2b1e553ca8794cf291e513ca0793cf271e4d3c98792cf251e493c90791cf231e453c88790cf211e413c8078fcf1f1e3d3c7878ecf1d1e393c7078dcf1b1e353c6878ccf191e313c6078bcf171e2d3c5878acf151e293c50789cf131e25))) else (if page < 45 then (if page < 43 then 0x3d487a8cf511ea13d407a7cf4f1e9d3d387a6cf4d1e993d307a5cf4b1e953d287a4cf491e913d207a3cf471e8d3d187a2cf451e893d107a1cf431e853d087a0cf411e813d0079fcf3f1e7d3cf879ecf3d1e793cf079dcf3b1e753ce879ccf391e713ce079bcf371e6d3cd879acf351e693cd0799cf331e65 else (if page < 44 then 0x3dc87b8cf711ee13dc07b7cf6f1edd3db87b6cf6d1ed93db07b5cf6b1ed53da87b4cf691ed13da07b3cf671ecd3d987b2cf651ec93d907b1cf631ec53d887b0cf611ec13d807afcf5f1ebd3d787aecf5d1eb93d707adcf5b1eb53d687accf591eb13d607abcf571ead3d587aacf551ea93d507a9cf531ea5 else 0x3e4a7c90f919f223e427c80f8f9f1e3e3a7c70f8d9f1a3e327c60f8b9f163e2a7c50f899f123e227c40f879f0e3e1a7c30f859f0a3e127c20f839f063e0a7c10f819f023e027c00f7f9efe3dfa7bf0f7d9efa3df27be0f7b9ef63dea7bd0f799ef23de27bbcf771eed3dd87bacf751ee93dd07b9cf731ee5)) else (if page < 47 then (if page < 46 then 0x3ece7d98fb29f643ec67d88fb09f603ebe7d78fae9f5c3eb67d68fac9f583eae7d58faa9f543ea67d48fa89f503e9e7d38fa69f4c3e967d28fa49f483e8e7d14fa21f433e827d00f9f9f3e3e7a7cf0f9d9f3a3e727ce0f9b9f363e6a7cd0f999f323e627cc0f979f2e3e5a7cb0f959f2a3e527ca0f939f26 else 0x3f4e7e98fd29fa43f467e88fd09fa03f3e7e78fce9f9c3f367e68fcc9f983f2e7e58fca9f943f267e48fc89f903f1e7e38fc69f8c3f167e28fc49f883f0e7e18fc29f843f067e08fc09f803efe7df8fbe9f7c3ef67de8fbc9f783eee7dd8fba9f743ee67dc8fb89f703ede7db8fb69f6c3ed67da8fb49f68) else (if page < 48 then 0x3fd07f9cff31fe53fc87f8cff11fe13fc07f7cfef1fdd3fb87f6cfed1fd93fb07f5cfeb1fd53fa87f4cfe91fd13fa07f3cfe71fcd3f987f2cfe51fc93f907f1cfe31fc53f887f0cfe11fc13f807efcfdf1fbd3f767ee8fdc9fb83f6e7ed8fda9fb43f667ec8fd89fb03f5e7eb8fd69fac3f567ea8fd49fa8 else 0x4050809d01320254048808d01120214040807d00f201d4038806d00d20194030805d00b20154028804d00920114020803d007200d4018802d00520094010801d00320054008800d001200140007ffcfff1ffd3ff87fecffd1ff93ff07fdcffb1ff53fe87fccff91ff13fe07fbcff71fed3fd87facff51fe9)))))) else (if page < 74 then (if page < 61 then (if page < 55 then (if page < 52 then (if page < 50 then 0x40d0819d033206540c8818d031206140c0817d02f205d40b8816d02d205940b0815d02b205540a8814d029205140a0813d027204d4098812d02520494090811d02320454088810d0212041408080fd01f203d407880ed01d2039407080dd01b2035406880cd0192031406080bd017202d405880ad0152029 else (if page < 51 then 0x415282a1053a0a6414a8291051a0a24142828104fa09e413a827104da09a4132826104ba096412a8251049a09241228241047a08e411a8231045a08a41128221043a086410a8211041a081410081fd03f207d40f881ed03d207940f081dd03b207540e881cd039207140e081bd037206d40d881ad0352069 else 0x41d283a1073a0e641ca8391071a0e241c2838106fa0de41ba837106da0da41b2836106ba0d641aa8351069a0d241a28341067a0ce419a8331065a0ca41928321063a0c6418a8311061a0c24182830105fa0be417a82f105da0ba417282e105ba0b6416a82d1059a0b2416282c1057a0ae415a82b1055a0aa)) else (if page < 53 then 0x425284a1093a126424a8491091a1224242848108fa11e423a847108da11a4232846108ba116422a8451089a11242228441087a10e421a8431085a10a42128421083a106420a8411081a1024202840107fa0fe41fa83f107da0fa41f283e107ba0f641ea83d1079a0f241e283c1077a0ee41da83b1075a0ea else (if page < 54 then 0x42d485a50b4216742cc85950b2216342c485850b0215f42bc85750ae215b42b485650ac215742ac85550aa215342a485450a8214f429c85350a6214b429485250a42147428c85150a22143428485050a0213e427a84f109da13a427284e109ba136426a84d1099a132426284c1097a12e425a84b1095a12a else 0x435486a50d421a7434c86950d221a3434486850d0219f433c86750ce219b433486650cc2197432c86550ca2193432486450c8218f431c86350c6218b431486250c42187430c86150c22183430486050c0217f42fc85f50be217b42f485e50bc217742ec85d50ba217342e485c50b8216f42dc85b50b6216b))) else (if page < 58 then (if page < 56 then 0x43d687a90f4a1e843ce87990f2a1e443c687890f0a1e043be87790eea1dc43b687690eca1d843ae87590eaa1d443a687490e8a1d0439e87350e621cb439487250e421c7438c87150e221c3438487050e021bf437c86f50de21bb437486e50dc21b7436c86d50da21b3436486c50d821af435c86b50d621ab else (if page < 57 then 0x445688a9114a228444e8899112a22444468889110a220443e887910ea21c4436886910ca218442e885910aa21444268849108a210441e8839106a20c44168829104a208440e8819102a20444068809100a20043fe87f90fea1fc43f687e90fca1f843ee87d90faa1f443e687c90f8a1f043de87b90f6a1ec else 0x44d689a9134a26844ce8999132a26444c68989130a26044be897912ea25c44b6896912ca25844ae895912aa25444a68949128a250449e8939126a24c44968929124a248448e8919122a24444868909120a240447e88f911ea23c447688e911ca238446e88d911aa234446688c9118a230445e88b9116a22c)) else (if page < 59 then 0x45628ac1157a2ad45588aad15522a945508a9d15322a545488a8d15122a1453e8a7914ea29c45368a6914ca298452e8a5914aa29445268a49148a290451e8a39145228945108a1d143228545068a09140a28044fe89f913ea27c44f689e913ca27844ee89d913aa27444e689c9138a27044de89b9136a26c else (if page < 60 then 0x45e48bc517822ef45dc8bb517622eb45d48ba517422e745cc8b9517222e245c28b8116fa2de45ba8b7116da2da45b28b6116ba2d645aa8b51169a2d245a28b41167a2ce459a8b31165a2ca45928b21163a2c6458a8b11161a2c245828b0115fa2be457a8af115da2ba45728ae115ba2b6456a8ad1159a2b2 else 0x46648cc5198232f465c8cb5196232b46548ca51942327464c8c95192232346448c85190231f463c8c7518e231b46348c6518c2317462c8c5518a231346248c45188230f461c8c35186230b46148c251842307460c8c15182230346048c0518022ff45fc8bf517e22fb45f48be517c22f745ec8bd517a22f3)))) else (if page < 67 then (if page < 64 then (if page < 62 then 0x46e48dc51b8236f46dc8db51b6236b46d48da51b4236746cc8d951b2236346c48d851b0235f46bc8d751ae235b46b48d651ac235746ac8d551aa235346a48d451a8234f469c8d351a6234b46948d251a42347468c8d151a2234346848d051a0233f467c8cf519e233b46748ce519c2337466c8cd519a2333 else (if page < 63 then 0x47648ec51d823af475c8eb51d623ab47548ea51d423a7474c8e951d223a347448e851d0239f473c8e751ce239b47348e651cc2397472c8e551ca239347248e451c8238f471c8e351c6238b47148e251c42387470c8e151c2238347048e051c0237f46fc8df51be237b46f48de51bc237746ec8dd51ba2373 else 0x47e88fcd1f923f147e08fbd1f723ed47d88fad1f523e947d08f9d1f323e547c88f8d1f123e147c08f7d1ef23dd47b68f691eca3d847ae8f591eaa3d447a68f491e8a3d0479e8f391e6a3cc47968f291e4a3c8478e8f191e2a3c447868f091e0a3c0477e8ef91dea3bc47768ee91dca3b8476e8ed91daa3b4)) else (if page < 65 then 0x486e90d921aa434486690c9218a430485e90b9216a42c485490a5213a426484a9091211a4224842908120f241d4838906d20d24194830905d20b24154828904d20924114820903d207240d4818902d20524094810901d20324054808900d201240148008ffd1ff23fd47f88fed1fd23f947f08fdd1fb23f5 else (if page < 66 then 0x48f091dd23b247548e891cd239247148e091bd237246d48d891ad235246948d0919d233246548c8918d231246148c0917d22ea45c48b6916922ca45848ae915922aa45448a69149228a450489e9139226a44c48969129224a448488e9119222a44448869109220a440487e90f921ea43c487690e921ca438 else 0x497292e125ba4b6496a92d1259a4b2496292c1257a4ae495a92b1255a4aa495292a1253a4a6494a9291251a4a24942928124fa49e493a927124da49a4932926124ba496492a9251249a49249229241247a48e4918922d24524894910921d24324854908920d2412481490091fd23f247d48f891ed23d2479))) else (if page < 70 then (if page < 68 then 0x49f293e127ba4f649ea93d1279a4f249e293c1277a4ee49da93b1275a4ea49d293a1273a4e649ca9391271a4e249c2938126fa4de49ba937126da4da49b2936126ba4d649aa9351269a4d249a29341267a4ce499a9331265a4ca49929321263a4c6498a9311261a4c24982930125fa4be497a92f125da4ba else (if page < 69 then 0x4a7294e129ba5364a6a94d1299a5324a6294c1297a52e4a5a94b1295a52a4a5294a1293a5264a4a9491291a5224a42948128fa51e4a3a947128da51a4a32946128ba5164a2a9451289a5124a229441287a50e4a1a9431285a50a4a129421283a5064a0a9411281a5024a02940127fa4fe49fa93f127da4fa else 0x4af495e52bc25774aec95d52ba25734ae495c52b8256f4adc95b52b6256b4ad495a52b425674acc95952b225634ac495852b0255f4abc95752ae255b4ab495652ac25574aac95552aa25534aa495452a8254f4a9c95352a6254b4a9495252a425464a8a95112a1a5424a82950129fa53e4a7a94f129da53a)) else (if page < 72 then (if page < 71 then 0x4b7496e52dc25b74b6c96d52da25b34b6496c52d825af4b5c96b52d625ab4b5496a52d425a74b4c96952d225a34b4496852d0259f4b3c96752ce259b4b3496652cc25974b2c96552ca25934b2496452c8258f4b1c96352c6258b4b1496252c425874b0c96152c225834b0496052c0257f4afc95f52be257b else 0x4bf497e52fc25f74bec97d52fa25f34be497c52f825ef4bdc97b52f625eb4bd497a52f425e74bcc97952f225e34bc497852f025df4bbc97752ee25db4bb497652ec25d74bac97552ea25d34ba497452e825cf4b9c97352e625cb4b9497252e425c74b8c97152e225c34b8497052e025bf4b7c96f52de25bb) else (if page < 73 then 0x4c7698e931ca6384c6c98d531a26334c6498c5318262f4c5c98b5316262b4c5498a531426274c4c989531226234c449885310261f4c3c987530e261b4c34986530c26174c2c985530a26134c249845308260f4c1c9835306260b4c14982530426074c0c981530226034c04980530025ff4bfc97f52fe25fb else 0x4cf899ed33d26794cf099dd33b26754ce899cd33926714ce099bd337266d4cd899ad33526694cd0999d33326654cc8998d33126614cc0997d32f265d4cb8996d32d26594cb0995d32b26554ca8994d32926514ca0993d327264d4c98992d324a6484c8e9919322a6444c869909320a6404c7e98f931ea63c))))) else (if page < 86 then (if page < 80 then (if page < 77 then (if page < 75 then 0x4d7a9af135da6ba4d729ae135ba6b64d6a9ad1359a6b24d629ac1357a6ae4d5a9ab1355a6aa4d529aa1353a6a64d4a9a91351a6a24d429a8134fa69e4d3a9a7134da69a4d329a6134ba6964d2a9a51349a6924d229a41347a68e4d1a9a31345a68a4d129a21343a6864d0a9a11341a6824d029a0133fa67d else (if page < 76 then 0x4dfa9bf137da6fa4df29be137ba6f64dea9bd1379a6f24de29bc1377a6ee4dda9bb1375a6ea4dd29ba1373a6e64dca9b91371a6e24dc29b8136fa6de4dba9b7136da6da4db29b6136ba6d64daa9b51369a6d24da29b41367a6ce4d9a9b31365a6ca4d929b21363a6c64d8a9b11361a6c24d829b0135fa6be else 0x4e7c9cf539e273b4e749ce539c27374e6c9cd539a27334e649cc5398272f4e5c9cb5396272b4e549ca539427274e4c9c9539227234e449c85390271f4e3c9c7538e271b4e349c6538c27174e2c9c5538a27134e229c41387a70e4e1a9c31385a70a4e129c21383a7064e0a9c11381a7024e029c0137fa6fe)) else (if page < 78 then 0x4efc9df53be277b4ef49de53bc27774eec9dd53ba27734ee49dc53b8276f4edc9db53b6276b4ed49da53b427674ecc9d953b227634ec49d853b0275f4ebc9d753ae275b4eb49d653ac27574eac9d553aa27534ea49d453a8274f4e9c9d353a6274b4e949d253a427474e8c9d153a227434e849d053a0273f else (if page < 79 then 0x4f7e9ef93dea7bc4f769ee93dca7b84f6e9ed93daa7b44f669ec93d8a7b04f5e9eb93d6a7ac4f569ea93d4a7a84f4e9e993d2a7a44f469e893d0a7a04f3e9e793cea79c4f369e693cca7984f2e9e593caa7944f269e493c8a7904f1e9e393c6a78c4f169e293c4a7884f0e9e193c227834f049e053c0277f else 0x4ffe9ff93fea7fc4ff69fe93fca7f84fee9fd93faa7f44fe69fc93f8a7f04fde9fb93f6a7ec4fd69fa93f4a7e84fce9f993f2a7e44fc69f893f0a7e04fbe9f793eea7dc4fb69f693eca7d84fae9f593eaa7d44fa69f493e8a7d04f9e9f393e6a7cc4f969f293e4a7c84f8e9f193e2a7c44f869f093e0a7c0))) else (if page < 83 then (if page < 81 then 0x5080a0fd41f283d5078a0ed41d28395070a0dd41b28355068a0cd41928315060a0bd417282d5058a0ad41528295050a099412a8245046a089410a820503ea07940ea81c5036a06940ca818502ea05940aa8145026a049408a810501ea039406a80c5016a029404a808500ea019402a8045006a009400a800 else (if page < 82 then 0x5100a1fd43f287d50f8a1ed43d287950f0a1dd43b287550e8a1cd439287150e0a1bd437286d50d8a1ad435286950d0a19d433286550c8a18d431286150c0a17d42f285d50b8a16d42d285950b0a15d42b285550a8a14d429285150a0a13d427284d5098a12d42528495090a11d42328455088a10d4212841 else 0x5182a30145fa8be517aa2f145da8ba5172a2e145ba8b6516aa2d1459a8b25162a2c1457a8ae515aa2b1455a8aa5152a2a1453a8a6514aa291451a8a25142a28144fa89e513aa27144da89a5130a25d44b28955128a24d44928915120a23d447288d5118a22d44528895110a21d44328855108a20d4412881)) else (if page < 84 then 0x5202a40147fa8fe51faa3f147da8fa51f2a3e147ba8f651eaa3d1479a8f251e2a3c1477a8ee51daa3b1475a8ea51d2a3a1473a8e651caa391471a8e251c2a38146fa8de51baa37146da8da51b2a36146ba8d651aaa351469a8d251a2a341467a8ce519aa331465a8ca5192a321463a8c6518aa311461a8c2 else (if page < 85 then 0x5286a5094a0a940527ca4f149da93a5272a4e149ba936526aa4d1499a9325262a4c1497a92e525aa4b1495a92a5252a4a1493a926524aa491491a9225242a48148fa91e523aa47148da91a5232a46148ba916522aa451489a9125222a441487a90e521aa431485a90a5212a421483a906520aa411481a902 else 0x5308a6094c0a98052fea5f94bea97c52f6a5e94bca97852eea5d94baa97452e6a5c94b8a97052dea5b94b6a96c52d6a5a94b4a96852cea5994b2a96452c6a5894b0a96052bea5794aea95c52b6a5694aca95852aea5594aaa95452a6a5494a8a950529ea5394a6a94c5296a5294a4a948528ea5194a2a944)))) else (if page < 92 then (if page < 89 then (if page < 87 then 0x5388a70d4e129c15380a6fd4df29bd5378a6ed4dd29b95370a6dd4db29b55368a6cd4d929b15360a6bd4d729ad5358a6ad4d529a95350a69d4d329a55348a68d4d129a15340a67d4cf299d5338a66d4cd29995330a65d4cb29955328a64d4c929915320a63d4c7298d5318a62d4c529895310a61d4c32985 else (if page < 88 then 0x540aa811501aa025402a8014ffa9fe53faa7ed4fd29f953f0a7dd4fb29f553e8a7cd4f929f153e0a7bd4f729ed53d8a7ad4f529e953d0a79d4f329e553c8a78d4f129e153c0a77d4ef29dd53b8a76d4ed29d953b0a75d4eb29d553a8a74d4e929d153a0a73d4e729cd5398a72d4e529c95390a71d4e329c5 else 0x5490a91d5232a455488a90d5212a415480a8fd51f2a3d5478a8ed51d2a395470a8dd51b2a355468a8cd5192a315460a8bd5172a2d5458a8ad5152a295450a89d5132a255448a88d5112a215440a87d50f2a1c5434a86550c2a16542aa851509aa125422a841507aa0e541aa831505aa0a5412a821503aa06)) else (if page < 90 then 0x551caa355462a87550caa155422a825502aa0153faa7e54f8a9ed53d2a7954f0a9dd53b2a7554e8a9cd5392a7154e0a9bd5372a6d54d8a9ad5352a6954d0a99d5332a6554c8a98d5312a6154c0a97d52f2a5d54b8a96d52d2a5954b0a95d52b2a5554a8a94d5292a5154a0a93d5272a4d5498a92d5252a49 else (if page < 91 then 0x55a2ab41567aace559aab31565aaca5592ab21563aac6558aab11561aac25582ab0155faabe557aaaf155daaba5572aae155baab6556aaad1559aab15560aabd5572aad5558aaad5552aa95550aa9d5532aa55548aa8d5512aa15540aa7d54f2a9d5538aa6d54d2a995530aa5d54b2a955528aa4d5492a91 else 0x5628ac4d5892b115620ac3d5872b0d5618ac2d5852b095610ac1d5832b055608ac0d5812b015600abfd57f2afd55f8abed57d2af955f0abdd57b2af555e8abcd5792af155e0abbd5772aed55d8abad5752ae955d0ab9d5732ae555c6ab89570aae055beab7956eaadc55b6ab6956c2ad655aaab51569aad2))) else (if page < 95 then (if page < 93 then 0x56a8ad4d5a92b5156a0ad3d5a72b4d5698ad2d5a52b495690ad1d5a32b455688ad0d5a12b415680acfd59f2b3d5678aced59d2b395670acdd59b2b355668accd5992b315660acbd5972b2d5658acad5952b295650ac9d5932b255648ac8d5912b215640ac7d58f2b1d5638ac6d58d2b195630ac5d58b2b15 else (if page < 94 then 0x572aae515c9ab925722ae415c7ab8e571aae315c5ab8a5712ae215c3ab86570aae115c1ab825702ae015bfab7e56faadf15bdab7a56f2ade15bbab7656eaadd15b9ab7156e0adbd5b72b6d56d8adad5b52b6956d0ad9d5b32b6556c8ad8d5b12b6156c0ad7d5af2b5d56b8ad6d5ad2b5956b0ad5d5ab2b55 else 0x6f5ab9558f637426fe0cf95b57b5506ff4af5d5eaabd4579eaf355e62bcb5792af1d5e2abc45786af095e0abc0577eaef55de2bbb5774aee55dbabb6576aaed15d9abb25762aec15d7abae575aaeb15d5abaa5752aea15d3aba6574aae915d1aba25742ae815cfab9e573aae715cdab9a5732ae615cbab96)) else (if page < 97 then (if page < 96 then 0x6a0ec2b180cb0a96048bf05868b0d65e44d3218482eeb67f6de1580b37876db4d985949b6856f34d21da50acc16018bacd8c4afae6b14cd4d6d0375f65cadced7f4aee461a8c33585ab4706d4ec2ed8d0b0b4655ac2c9b73b6a2654eccd1bdb37246fc0b689b93307e69c2d231842b4f160f2c7adbf4af54 else 0x6cacb43d68733366d72b9956d834716aacb83990c2fbc5900debd815b38062f4baa99f53485653cd4997db2f8d6b84c57dbbdb71f58a8da55b3f2f985f66d5ed95c31cb693cb92d6ceb4735cfabf7da4b33c96a8ecf09b852d7e62fcd7358ec31d560d0be65ae9ad765ca2b9097f7aeb56016da81803b4a4) else (if page < 98 then 0x6772dc61b0dad255e5ab235a8136456e66dd89bde2d5f5d2ad5c578eb16f65fecc89b1ab0f56852ddc968c2d495db8dca978bb4376b74bdc998bae1b5c26b3ad9beb2aa6ee6ca11b15b33a6ac2d1a197ab5956416b6496de33f35f36de497ee30605cbad8b9b7c35676b60dba58b237c95cb8c8e58a5b740 else 0x60b0cb65bbc304b6cfac53db24af3f5c9eb4f16b1b067644eba917a9342059f4bf91944324e)))))))
  (v >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := outDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet) i)
noncomputable def outRhs (i : Nat) : Nat :=
  let r := outRef i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r)
  else if r<11325 then prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet) (r-5054)) else get4 s27 (r-11325)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg1 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg2 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg3 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg4 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg5 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg6 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg7 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg8 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg9 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg10 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg11 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg12 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg13 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg14 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg15 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg16 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg17 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg18 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg19 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg20 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg21 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg22 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg23 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg24 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg25 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg26 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg27 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg28 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg29 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg30 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg31 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg32 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg33 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg34 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg35 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg36 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg37 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg38 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg39 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg40 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg41 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg42 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg43 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg44 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg45 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg46 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg47 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg48 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg49 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg50 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg51 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg52 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg53 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg54 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg55 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg56 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg57 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg58 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg59 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg60 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg61 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg62 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg63 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg65 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg66 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg67 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg68 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg69 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg70 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg71 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg72 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg73 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg74 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg75 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg76 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg77 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg78 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg79 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg80 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg81 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg82 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg83 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg84 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg85 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg86 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg87 : ∀ i : Fin 64, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg88 : ∀ i : Fin 64, wantedMask (5632+i.val)=outRhs (5632+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg89 : ∀ i : Fin 64, wantedMask (5696+i.val)=outRhs (5696+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg90 : ∀ i : Fin 64, wantedMask (5760+i.val)=outRhs (5760+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg91 : ∀ i : Fin 64, wantedMask (5824+i.val)=outRhs (5824+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg92 : ∀ i : Fin 64, wantedMask (5888+i.val)=outRhs (5888+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg93 : ∀ i : Fin 64, wantedMask (5952+i.val)=outRhs (5952+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg94 : ∀ i : Fin 64, wantedMask (6016+i.val)=outRhs (6016+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg95 : ∀ i : Fin 64, wantedMask (6080+i.val)=outRhs (6080+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg96 : ∀ i : Fin 64, wantedMask (6144+i.val)=outRhs (6144+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg97 : ∀ i : Fin 64, wantedMask (6208+i.val)=outRhs (6208+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg98 : ∀ i : Fin 20, wantedMask (6272+i.val)=outRhs (6272+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outEq (i : Nat) (hi : i<6292) : wantedMask i=outRhs i := by
  by_cases he0_49 : i<3136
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
  · by_cases he49_74 : i<4736
    · by_cases he49_61 : i<3904
      · by_cases he49_55 : i<3520
        · by_cases he49_52 : i<3328
          · by_cases he49_50 : i<3200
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
        · by_cases he55_58 : i<3712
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
      · by_cases he61_67 : i<4288
        · by_cases he61_64 : i<4096
          · by_cases he61_62 : i<3968
            · have h := outPg61 ⟨i-3904,by omega⟩
              rw [show 3904+(i-3904)=i by omega] at h
              exact h
            · by_cases he62_63 : i<4032
              · have h := outPg62 ⟨i-3968,by omega⟩
                rw [show 3968+(i-3968)=i by omega] at h
                exact h
              · have h := outPg63 ⟨i-4032,by omega⟩
                rw [show 4032+(i-4032)=i by omega] at h
                exact h
          · by_cases he64_65 : i<4160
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
        · by_cases he67_70 : i<4480
          · by_cases he67_68 : i<4352
            · have h := outPg67 ⟨i-4288,by omega⟩
              rw [show 4288+(i-4288)=i by omega] at h
              exact h
            · by_cases he68_69 : i<4416
              · have h := outPg68 ⟨i-4352,by omega⟩
                rw [show 4352+(i-4352)=i by omega] at h
                exact h
              · have h := outPg69 ⟨i-4416,by omega⟩
                rw [show 4416+(i-4416)=i by omega] at h
                exact h
          · by_cases he70_72 : i<4608
            · by_cases he70_71 : i<4544
              · have h := outPg70 ⟨i-4480,by omega⟩
                rw [show 4480+(i-4480)=i by omega] at h
                exact h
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
    · by_cases he74_86 : i<5504
      · by_cases he74_80 : i<5120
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
      · by_cases he86_92 : i<5888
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
        · by_cases he92_95 : i<6080
          · by_cases he92_93 : i<5952
            · have h := outPg92 ⟨i-5888,by omega⟩
              rw [show 5888+(i-5888)=i by omega] at h
              exact h
            · by_cases he93_94 : i<6016
              · have h := outPg93 ⟨i-5952,by omega⟩
                rw [show 5952+(i-5952)=i by omega] at h
                exact h
              · have h := outPg94 ⟨i-6016,by omega⟩
                rw [show 6016+(i-6016)=i by omega] at h
                exact h
          · by_cases he95_97 : i<6208
            · by_cases he95_96 : i<6144
              · have h := outPg95 ⟨i-6080,by omega⟩
                rw [show 6080+(i-6080)=i by omega] at h
                exact h
              · have h := outPg96 ⟨i-6144,by omega⟩
                rw [show 6144+(i-6144)=i by omega] at h
                exact h
            · by_cases he97_98 : i<6272
              · have h := outPg97 ⟨i-6208,by omega⟩
                rw [show 6208+(i-6208)=i by omega] at h
                exact h
              · have h := outPg98 ⟨i-6272,by omega⟩
                rw [show 6272+(i-6272)=i by omega] at h
                exact h

end CollectiveLeaf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  unfold OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2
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
