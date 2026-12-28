import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
def prevDec (w : Nat) : Nat := (List.range 33).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
def refAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 18 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x3680d703540d4034c0d203440cf03380cb03200c603140c002f40ae029c0a602940a402880a1026809502500930248091024008b022808902200870188061015c0560154053013404b012804901200470118044010c041010003f00f403c00ec03000b8024006c01a00640180058014 else 0x5b416b05901630588161058015f057815c055c14c0514144050c142050414004fc13e04f413b04e813904e013704d413404c413004bc12e04b412c04a81270490123043410c042c10a04241080418105040810103fc0fe03f40fc03e00f503cc0f203c00ef03b40eb03a80e9039c0e6) else (if page < 3 then 0x8e823908d423308c823008a420a080c20108001fe07f41fc07e41f807dc1f607d01f307c81f107bc1ee07b41eb07a81e8079c1e5078c1da07301cb07281c9071c1c607101bf06f41b006bc1a8069c1a606901a306841970650192064418e063418c062c186061017405c817005bc16e else 0xb242c80b1c2c60b142c40b082c10ae82b80ad82b50ad02b30ac82b10ac02af0ab82ad0ab02ab0aa82a90aa02a70a982a50a902a30a882a10a8029e0a7429a0a5c2960a502930a1827009bc26e09a826909a02650990263098825e097425c096c25a09642580950252094024e090423d)) else (if page < 6 then (if page < 5 then 0xdac36a0da43680d9c3660d943640d8c3620d843600d7c35e0d4c3520d443500d3c34e0d343410cf833d0cc03280c9c3260c943240c5c3160c543140c4c3060c143040c0c3020c043000bf82fd0bf02fb0be82f90bd42f20bc42f00bbc2ee0ba82e90ba02e70b982e50b542cd0b302cb else 0x117445c116c45a1164458114444d112c447111044310ec43a10e4438108041e107041b10583fc0fec3fa0fe43f80fdc3f60fd43f30fc83f10fc03e20f783dc0f6c3da0f643d80f5c3d60f483d00f3c3ca0f243c20f043bc0ee43b80edc3b60e7839d0e703990e503770dcc36e0db436c) else (if page < 7 then 0x14e0537148c5221484520147c51e147451c146c51914605171458515144c512143c50e143450b1428509141c50613b84ed13b04eb13a84e913a04e713984e312e04b712d84b512d04b312c84b112c04af12b84aa11f847d11f047b11e847911e047611d047311c847011a84691190463 else (if page < 8 then 0x17c85f117c05ef17ac5d517445cd17205c316fc5bb16d85b416cc5b216c45b016b85ad16ac5aa169c5a2165c590163c5851610583160458015f857815dc57615d457315b456c15a856915a056715985651590560157c55e157454e153454a1518541150053f14f853d14f053b14e8539 else 0x1a546941a4c6921a446901a3868a1a246841a0c67c19d067219b0668199c66519906631988661197c65e197465b19686591960657195865519506531948651192c64a192464818c863118c062f18b862d18a8628189c6261878613183460017fc5fe17f45fc17ec5fa17e45f817d05f3)))) else (if page < 13 then (if page < 11 then (if page < 10 then 0x1cec73a1ce07341cbc72a1ca47271c987251c907231c887211c8071f1c7871d1c7071b1c687191c607171c587151c507131c487111c287091c1c6f01bbc6ee1bb46eb1ba06e61b806db1b546d11b306c61b0c6c01afc6be1af46bc1aec6ba1ae46b81adc6b41ac86b11aac6a81a7c696 else 0x1fc87f01fb47e51f747dc1f6c7da1f647d81f5c7d61f547d21f447d01f3c7ce1f347cc1f287c81f187c51f107c31f087bc1eec7ba1ee47b21eac7a11e747961e547941e2c78a1e247881e1c7861e147841e0877d1df07781dcc7701da87691d9075f1d5474c1d2c74a1d1c7431cf873d) else (if page < 12 then 0x23308cb22ec8b622ac8aa22a48a82264898225c8942248891224088f223888c222c88a2224888221c8852210883220888121c887021bc85721588552144850213c84620dc83620d483420ac82920a08272098825208c8222084820207c80720188031ff47fc1fec7f91fe07f61fd47f3 else 0x25b496a2598965259095d257095b2568959256095725589552550951254094f253894d24fc93e24f493824bc92e24b492c24ac92a247091b246891924609172454914244c90c242c8fa23e48f123c08ee23b48eb23a88e923908e2237c8de236c8da23648d723588d523508d323388cd)) else (if page < 15 then (if page < 14 then 0x28a0a272888a212870a172848a112840a0f2838a0d2830a0a2824a08281ca06280c9ff27e89f927b49ea27989e327889e127789dd27709db27649d727589d427489be26e89b926e09b726d89b026a89a926989a5268099d267099b2668998265c9962654994264c98a25f097525cc970 else 0x2ac4a8f2a38a8d2a2ca882a1ca862a14a832a00a7f29f8a7929e0a7729d0a7329c8a7129c0a6f29b8a6c29aca6a29a4a68299ca662990a632988a612980a5e2970a5b2968a592914a422900a3f28f4a3c28eca3a28e4a3828dca3628d4a3428cca3228c4a3028bca2e28b0a2b28a8a29) else (if page < 16 then 0x3d18f313cacf263c84f1c3c5cf103c24ef53bbceea3b74ed83a58de33784ddf3774dc9370cdbe36b8da935f0d7a35e0d763584d5a3554d503528d453500d3b3458d0d342cd0933c8cec3370cd7325cc953214c613144c3f30b0c012f9cbcd2e74b7b2ce4b352cc8b1e2c44b002be4acf else (if page < 17 then 0x43710da433d0cd43190c343050bb42e90b842cd0b142b50ab42a50a742990a542850a04259092424108c42290884151052414104b411903040b902c40a5015403500b40250073fc8fec3f94fe23f80fcc3f18fba3ed8fa03e64f933e18f843e08f803db0f653d7cf593d50f4d3d2cf49 else 0x49d1265499125849552504919243490923a48e52234885213484520248051f647c91ef47a11e447751d8474d1cf471d1c346e91b646bd1a746911a04665195462d18745f517745b916a458115a454914b452514344fd13344bd126448d119445910c44210ff43f50f543c10ee43990e4))))) else (if page < 27 then (if page < 22 then (if page < 20 then (if page < 19 then 0x503140b4fdd3f54fcd3f04fbd3ee4fa53ba4ed93b14eb13a84e913a24e7539c4e6d3974e4d3924e3d38d4e253854dfd37b4dcd36f4d9d3624d713564d513484d1933b4ce53304cb132a4c8931f4c793164c513094c192ff4be12e74b592c64ae52b44a9d2a34a612974a352874a15276 else 0x53214c753054bd52d94b552d14b352914a3527d49a52654975251493524148f523948d5231486520d482520147c51ed47951dd47651d547451cd47151a9463516945951614575159455513d44e513144b5129446511544450f143b50e943950a9429509d4165055413504140f503940d) else (if page < 21 then 0x560957455bd56d5589561555d549551d541550153f54ed53954e153754d153254bd52e54b552554915235489520547d51e546d519545d5155451513544950f5425507540d50154014ff53f94fd53f14fb53e94f953e14f753d94f553d14f353b94ed53ad4ea53a54e8537d4d8533d4cd else 0x5c157025bf56fb5bc16e95b9d6d25b456cd5b096b25ab16a65a916a15a6d6995a5d6965a216865a0967559bd668599d6615979658595d6565955654594164e593564c5929648591d6465915642588961c586961857f15fa57dd5f257c15e0575d5d556dd5b356a95a656955a25675593)) else (if page < 24 then (if page < 23 then 0x6229888621588061f587a61d987461bd86d61ad8676195862614d84560e983460cd82f608580b60017fc5fd57e85f917e25f7d7d65f517d25f3d7b15ec17a95e7979d5e657945e257875df17775dc576e5da97615d717595d597455d117425cf57305c897205c7971d5c617175c59715 else 0x683da0c6821a0668099fc67d99f567cd9f167bd9ec67ad9d2673d9c667119c267019bd66ed9b666c99af66b19a36665997661598065e997965d196c65799556551952653194364c59296499923646991264218ec63898d863558c162fd8a762858a0627d89d6265891624188f623988d) else (if page < 25 then 0x6c0daff6bcdaf26bb9aed6badae96b9dae66b95ae46b89ae16b75adc6b69ac16b01abd6ae1ab76ad9ab56ac9ab16ab9aa66a71a9a6a61a966a41a8f6a35a8c6a29a836a05a8069e9a7969d5a7269c5a6c69a9a666981a5f6979a55694da496915a4368f9a3d68d9a326895a1f6851a13 else (if page < 26 then 0x7159c557151c537119c4070f9c3c70d5c217071c1a7055c137019c006ffdbfe6fedbf96fd9bee6fb5be86f9dbd26f45bcd6f21bb46ec1bac6ea1ba36e7db966e49b856dedb766db1b696d89b5d6d71b576d49b4e6d35b4c6d15b436d01b3b6cc1b296c79b196c51b116c3db0e6c31b09 else 0x7641d8c762dd897619d847605d7d75e5d7875d9d7075a1d567555d537535d4b74edd3874cdd3274bdd2974a1d277485d1f7479d167451d137449d0c7415d0373cdcef73b5ce07371cd17341cc072e5cb872ddcb572c9cb172bdcae72a9ca87299ca47245c8b7219c827205c7f71f9c62)))) else (if page < 31 then (if page < 29 then (if page < 28 then 0x7da9f667d71f547d31f487d19f357c9df227c81f137c49f0b7c29f097c21f067c15f037c09ef77bd5eeb7ba5ede7b6ded77b49ecb7b29ea07a79e947a49e8f79f5e4a790de3c78ede2a7895e237885e1d7869e18782dded775ddd5772ddca770ddb07699da57691da0766dd98765dd94 else 0x83420cc832e0ca831e0c683060b582ba0a382720988256094824e08381de07681d206d81aa068818205f813604b811e0458112042810603c80ee03080b2027808201c80320058011ffa7fd9ff57fd1fee7fb5fe67f81fdd7f61fd77f19fb27eb9fa97e9df987e31f8b7e21f847e0df6c) else (if page < 30 then 0x896625488ee23288b2217883e20988121cc86d21ac868a19d866e19a865a193864218d862617c85ee16d85a6168859a165856e155854e14d851e146850213e84ea13784d213384c612e849a120847e117845a1148426108841e10383fe0fe83ee0f983d20e183820db836a0d783520d3 else 0x8ebe3ac8ea63a48e8e3a18e7639c8e623978e4a38b8e263878e163838e0a3818e0237e8df23788dde3738d963648d8e3518cce3308caa3298ca23238c7e31c8c5a3138bee2e38b862da8b522d08b362c28ad62a88a9a2a58a8229f8a322878a1a28289fe27989d227389aa263898a25f)) else (if page < 33 then (if page < 32 then 0x91e247791b6469919e463918645d916e45991624579126448911e446911644190fe43a90e643890d243390c64279096424908641e9072419905e40e902a40990124028ffe3f98fde3f48fc63ee8fb63ec8fa23e78f923de8f763da8f5a3d38f3a3ca8f263c88f1e3c48f063bc8eea3b4 else 0x9af66bb9ad66b49ace6b29ac667098565eb976a5c596d25b0967e5929626567959655f952a54994a651694064f693b64eb93aa4e2937e4db93664d693524d3934a4cf932a4c893064bc92d24b392c64ae92b24a4927a49d926a4989256493924a490923648a9226488921e48391fe47d) else (if page < 34 then 0x9dba76a9da27669d927619d8275d9d6a7599d627579d4e7519d427449cfe73c9cde7369cc67309cb672c9cae7259c927239c8a7219c767199c627159c4e70f9c0a7009bf26fb9bea6f49bce6e89b9e6e69b966e49b8a6e09b7e6dd9b6e6da9b666d89b5e6d69b4e6d29b266c89b0a6be else (if page < 35 then 0x9f6e7da9f667d89f5a7d59f527d39f467cf9f3a7c59f0e7c29f067b79ed67b29ec67ae9eb67ac9eae7aa9ea67a89e9e7a59e927a39e8a7a09e7e79e9e7679c9e5a7959e4e7929e467909e3e78e9e3278b9e267869e167849e0e7819dfe77d9df277a9de67779dda7749dce7729dc676f else 0xa1f6815a052813a04a811a04280fa03a80ba02a809a022807a01a804a00e8029ffe7fb9fea7f79fd27f39fca7f09fba7ed9fb27eb9faa7e99fa27e79f9a7e59f927e29f827df9f7a7dc))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def rhs (i : Nat) : Nat :=
  let r := refAt i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r) else prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet) (r-5054))

noncomputable def seedValue (i : Nat) : Nat := rhs (if i<2282 then i else 0)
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
theorem inPg0 : ∀ i : Fin 64, refAt (0+i.val)<10366 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg1 : ∀ i : Fin 64, refAt (64+i.val)<10366 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg2 : ∀ i : Fin 64, refAt (128+i.val)<10366 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg3 : ∀ i : Fin 64, refAt (192+i.val)<10366 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg4 : ∀ i : Fin 64, refAt (256+i.val)<10366 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg5 : ∀ i : Fin 64, refAt (320+i.val)<10366 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg6 : ∀ i : Fin 64, refAt (384+i.val)<10366 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg7 : ∀ i : Fin 64, refAt (448+i.val)<10366 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg8 : ∀ i : Fin 64, refAt (512+i.val)<10366 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg9 : ∀ i : Fin 64, refAt (576+i.val)<10366 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg10 : ∀ i : Fin 64, refAt (640+i.val)<10366 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg11 : ∀ i : Fin 64, refAt (704+i.val)<10366 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg12 : ∀ i : Fin 64, refAt (768+i.val)<10366 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg13 : ∀ i : Fin 64, refAt (832+i.val)<10366 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg14 : ∀ i : Fin 64, refAt (896+i.val)<10366 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg15 : ∀ i : Fin 64, refAt (960+i.val)<10366 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg16 : ∀ i : Fin 64, refAt (1024+i.val)<10366 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg17 : ∀ i : Fin 64, refAt (1088+i.val)<10366 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg18 : ∀ i : Fin 64, refAt (1152+i.val)<10366 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg19 : ∀ i : Fin 64, refAt (1216+i.val)<10366 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg20 : ∀ i : Fin 64, refAt (1280+i.val)<10366 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg21 : ∀ i : Fin 64, refAt (1344+i.val)<10366 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg22 : ∀ i : Fin 64, refAt (1408+i.val)<10366 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg23 : ∀ i : Fin 64, refAt (1472+i.val)<10366 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg24 : ∀ i : Fin 64, refAt (1536+i.val)<10366 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg25 : ∀ i : Fin 64, refAt (1600+i.val)<10366 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg26 : ∀ i : Fin 64, refAt (1664+i.val)<10366 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg27 : ∀ i : Fin 64, refAt (1728+i.val)<10366 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg28 : ∀ i : Fin 64, refAt (1792+i.val)<10366 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg29 : ∀ i : Fin 64, refAt (1856+i.val)<10366 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg30 : ∀ i : Fin 64, refAt (1920+i.val)<10366 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg31 : ∀ i : Fin 64, refAt (1984+i.val)<10366 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg32 : ∀ i : Fin 64, refAt (2048+i.val)<10366 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg33 : ∀ i : Fin 64, refAt (2112+i.val)<10366 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg34 : ∀ i : Fin 64, refAt (2176+i.val)<10366 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg35 : ∀ i : Fin 42, refAt (2240+i.val)<10366 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inEq (i : Nat) (hi : i<2282) : refAt i<10366 := by
  by_cases he0_18 : i<1152
  · by_cases he0_9 : i<576
    · by_cases he0_4 : i<256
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
          · have h := inPg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
      · by_cases he4_6 : i<384
        · by_cases he4_5 : i<320
          · have h := inPg4 ⟨i-256,by omega⟩
            rw [show 256+(i-256)=i by omega] at h
            exact h
          · have h := inPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
        · by_cases he6_7 : i<448
          · have h := inPg6 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
          · by_cases he7_8 : i<512
            · have h := inPg7 ⟨i-448,by omega⟩
              rw [show 448+(i-448)=i by omega] at h
              exact h
            · have h := inPg8 ⟨i-512,by omega⟩
              rw [show 512+(i-512)=i by omega] at h
              exact h
    · by_cases he9_13 : i<832
      · by_cases he9_11 : i<704
        · by_cases he9_10 : i<640
          · have h := inPg9 ⟨i-576,by omega⟩
            rw [show 576+(i-576)=i by omega] at h
            exact h
          · have h := inPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
        · by_cases he11_12 : i<768
          · have h := inPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
          · have h := inPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
      · by_cases he13_15 : i<960
        · by_cases he13_14 : i<896
          · have h := inPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
          · have h := inPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
        · by_cases he15_16 : i<1024
          · have h := inPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
          · by_cases he16_17 : i<1088
            · have h := inPg16 ⟨i-1024,by omega⟩
              rw [show 1024+(i-1024)=i by omega] at h
              exact h
            · have h := inPg17 ⟨i-1088,by omega⟩
              rw [show 1088+(i-1088)=i by omega] at h
              exact h
  · by_cases he18_27 : i<1728
    · by_cases he18_22 : i<1408
      · by_cases he18_20 : i<1280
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
          · have h := inPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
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
    · by_cases he27_31 : i<1984
      · by_cases he27_29 : i<1856
        · by_cases he27_28 : i<1792
          · have h := inPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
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
          · by_cases he34_35 : i<2240
            · have h := inPg34 ⟨i-2176,by omega⟩
              rw [show 2176+(i-2176)=i by omega] at h
              exact h
            · have h := inPg35 ⟨i-2240,by omega⟩
              rw [show 2240+(i-2240)=i by omega] at h
              exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedOk (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 5312, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet) j))) (i : Nat) (iok : i<2282) : Sat f (rhs i) := by
  have e := inEq i iok
  unfold rhs
  split
  · exact hr _ (by assumption)
  · exact hi _ (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem seedInit (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 5312, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet) j))) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  split
  · exact seedOk f hr hi _ (by assumption)
  · exact seedOk f hr hi 0 (by decide)

def p0 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 62982519566567177 63967144890533626 231446328056026122 318563898657939046) (.w4 4157075492111594 24849257160319166 308013787987911578 88315198624801703)) (.seq (.w4 321277591981461458 55663405369198173 321234234351879598 172760535032074346) (.w4 220471063023100843 55803962511662902 211121265508694 38352166057084010))) (.seq (.seq (.w4 130543231166907206 321410259100829430 119982396269205161 169382723500839602) (.w4 169805404118389458 150383278498975174 134620684136816914 125331885350490843)) (.seq (.w4 212026148071346858 167271618225312474 166004942174229130 164597524339692134) (.w4 163753069343609406 162908618643018282 161360467615224326 160375824886469086)))) (.seq (.seq (.seq (.w4 158967857296642502 176278542596246706 157984704922718610 185567186690705758) (.w4 142499402198359598 145879223517258670 172618496169282042 182194267351618350)) (.seq (.w4 171916367653704758 165160684755030558 181204569446880098 124765920468603682) (.w4 63404177745579198 62841210660129042 63967144890534410 169242449869476874))) (.seq (.seq (.w4 157138682331729298 156012275548885354 154745599497802058 153619665230172454) (.w4 152636916582125826 151367796694913258 178670839370027206 231446328041349254)) (.seq (.w4 181763817129583518 62703410867143362 319974245404189602 294916676310073462) (.seq (.w4 150387728233468710 297880293807296694 172055679358803558 174312182162596722) (.w4 131382424846766511 132508393478755866 493790278255686 259177823935070362)))))) (.seq (.seq (.seq (.seq (.w4 110835632048115470 62708268440424362 321096563562847110 172479042580841154) (.w4 317160930151441122 62987093705035418 63545396277610234 287043893751777034)) (.seq (.w4 231446328041083058 179655997651230310 44271730762391826 174312182150407074) (.w4 220475057432208295 502388819038222 312231806611952642 15693653763227898))) (.seq (.seq (.w4 122240187620068990 63404177798011318 320818167887369226 88317118425138410) (.w4 144891157960265482 318568064613426034 297876376769990834 320955942038740582)) (.seq (.w4 308013779510960134 57888101016740578 12879208921891954 8937915017790894) (.w4 140953037775897002 303650908738626278 88317118601695098 231451799865201450)))) (.seq (.seq (.seq (.w4 63404177751742902 62708070983472138 287038542351765526 179655997493158750) (.w4 134343701793284370 320675686803252130 321418827845018162 171770888639939649)) (.seq (.w4 37233987689226626 144608570321207462 172619771597359314 314205842570285878) (.w4 142361632400410358 26952167516480402 55803971101721694 774062628733814))) (.seq (.seq (.w4 12033426769117198 312226480852500838 15693653763227898 321382350450528122) (.w4 144891157960265482 320953193260584994 173042018567529374 182194267465125610)) (.seq (.w4 317157249594364982 63545065559237490 62841210624608010 180497780938049790) (.seq (.w4 150523333266710118 318568395477423090 4161519739708314 288442751549383430) (.w4 297880293807300798 16115355133060003 74524865984008042 66363710868228558))))))) (.seq (.seq (.seq (.seq (.seq (.w4 311244934911823938 272260714964788086 39205142523216738 211108409181826) (.w4 20064105101329046 4152514017559534 294920687671907114 75085587079176930)) (.seq (.w4 273810291949897486 179655997493158794 62708071154000146 320820899665747974) (.w4 320992346180756378 313775164444312453 315464066001998570 172897918151364654))) (.seq (.seq (.w4 308009476066054966 319268311943684370 31710915297485722 62145353124349042) (.w4 320956281182815126 297880293807300798 320680136418075362 134906457443378078)) (.seq (.w4 140386613331820566 110128070631039866 145456757757771894 174312181902287586) (.w4 112523721702056126 273810291949897486 308009475931574450 48036416699965714)))) (.seq (.seq (.seq (.w4 48775141368729298 211125589050590 35404491332059810 171910968750704098) (.w4 308009476066054938 174312182156173586 228773087947498334 313072434909356634)) (.seq (.w4 319413228277927982 294920000456172450 314205533338407922 134765866921041926) (.w4 320680136375739250 36108714848134046 133490927236485218 48204378869794426))) (.seq (.seq (.w4 55520941303858382 62003421473080870 24841784041473474 320956264000721006) (.w4 63546410117440414 273810292106528522 171914954754565002 134339209163248410)) (.seq (.w4 179660404129730738 288451071176155698 136138080115430234 232572691751838390) (.seq (.w4 131386358963442578 147989800619675358 23580008309003394 70383781217830) (.w4 36248731828815534 294920670334878402 174312181904772838 231448501218641614)))))) (.seq (.seq (.seq (.seq (.w4 63546478663375286 150523333136680714 139374840464872434 145737970814755522) (.w4 117589755962265634 273810291949897486 150382101848327646 297880293807296694)) (.seq (.w4 174312182032311010 319096612991214430 131803370242769334 297880293807300798) (.w4 5848788767580898 145593840141796078 172760534893662994 320147014996267830))) (.seq (.seq (.w4 320111521225970869 132647984115158342 27100880756082266 774058334027782) (.w4 313776014902232706 228773041518354050 174449642452617258 145316776312509282)) (.seq (.w4 134341000295026726 319268694038873790 95776282778737866 121108265953462030) (.w4 64109604643866366 314200619777066778 308009475931574450 282217498469671186)))) (.seq (.seq (.seq (.w4 274790983378212026 36389554944542334 95774929691283366 259318131695355662) (.w4 144894752773047998 150382105981423662 297880293807296694 317157249594368738)) (.seq (.w4 119601424037258078 142919664618119709 90006105740877770 94933133262264678) (.w4 81700871582195542 64108848764751158 62841240672470782 259318131904153354))) (.seq (.seq (.w4 173042250443987382 314201036360847082 294915533846815542 493300893684722) (.w4 132505966907557550 292100659283435138 174312182150398982 320152344943593150)) (.seq (.w4 62980509289880125 272678954578411646 137579323812679422 174312182118551334) (.seq (.w4 308009476066050166 228773092209828114 47788806468079714 43707376098152146) (.w4 70383781217918 276241381091378862 0 0))))))))
def a0 : List (Nat × Nat) := [(2276,468281709897582313672484069794122817675296),(2268,1148531168167436403),(2221,5152356023374419938588270719934522),(109,370267262381968730255258728306476339929102),(849,5111677312171312050559323365392430),(1962,258729184192072630936063174585493329619453920539607238360352033922535713562505949179455856654)]
noncomputable def s1 := ReplayFast.carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s0,ReplayFast.get4 s0 0) p0).1 a0 = true := by
  simp only [s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : ReplayFast.Good4 f s0) : ReplayFast.Good4 f s1 := ReplayFast.splice4 h ok0

def p1 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 150379859881696937 174312181902282934 294915533841310558 308005614893208562) (.w4 319268694014493702 100562632966839979 228770722263534242 180502896425902558)) (.seq (.w4 276201527955624098 179655997493153514 317161518800642610 186832664400175966) (.w4 17671932033213298 139127088242954114 139545461058504746 132505369680746622))) (.seq (.seq (.w4 23574863142782154 73291469883006 290842933950088878 259318131695357134) (.w4 231449867025589054 136308550422172682 150523333093691286 318564624477914270)) (.seq (.w4 294915533841305242 308005614893208562 319268694014493702 72152359607978) (.w4 60729263731973762 29770446756877502 143067781110498890 263394158819352518)))) (.seq (.seq (.seq (.w4 172198340821191134 301816816011121442 119000609617945314 62982519326574350) (.w4 63967144890533626 288445740972708874 179655997493154650 51300010950598930)) (.seq (.w4 36248817456186966 197428911623705790 147145375642492749 24425876538858066) (.w4 220610481984442338 197388371140871094 70383813067422 294924282670548654))) (.seq (.seq (.w4 276198942369981238 147994778588745890 312652911179533518 180497763757656738) (.w4 36244170431467342 288451225691557190 179655997493154650 276242227205317170)) (.seq (.w4 96483629317033921 186551696387938958 263394794513566174 276201437680312890) (.seq (.w4 118997203681873250 63544898050001570 305050440951465754 150102039842200778) (.w4 139826953269481582 134343474016355334 179660404129730738 181068367561040434)))))) (.seq (.seq (.seq (.seq (.w4 181908733632254814 318564624477918262 60133741845615806 316879163118913078) (.w4 308009476066050166 191583174321447186 60171029636514842 186830890592044686)) (.seq (.w4 15415008100713770 180363704991681826 310541316198174434 182049488316342178) (.w4 259312922056661426 118996469264622046 136872715780163342 5428115100340402))) (.seq (.seq (.w4 139827142154059790 179660404028278482 186830465635787026 319266641195631846) (.w4 145418138508140550 51866065994847390 58344100810788730 635107598737386)) (.seq (.w4 36945422552989702 46515674843383750 139826871672443914 119557842887312710) (.w4 150523333129605930 41593474928943842 179660404151885830 186838737727595058)))) (.seq (.seq (.seq (.w4 297593633675387762 128993572581609514 225254398293248518 109009798516907198) (.w4 57075049579749814 59743083134256546 174590178041857714 133634353491943430)) (.seq (.w4 97042675250693842 95774152298532886 282286152210647850 132649173999225485) (.w4 95780474561176186 97040433211442958 231449867253260766 139826871671657482))) (.seq (.seq (.w4 134335279164622150 41597516463673522 179660404151885830 318568983878509106) (.w4 282287866140759230 176562641853681573 145455684144145022 117589949211025666)) (.seq (.w4 63546783585733822 305051467449175254 231449867253255178 136871642114233354) (.seq (.w4 150523333093692198 314205533338407922 318564624477918238 282252681596707698) (.w4 71564928393699 292101548409949830 146862152590889118 130537673444890982))))))) (.seq (.seq (.seq (.seq (.seq (.w4 186691033609472538 244538260298599870 287743174477548170 174312968003194034) (.w4 131528861739455326 305190349715476210 122093299761222846 85223612397984182)) (.seq (.w4 124766852270327894 180497763757657278 308009475931574450 97048220163580178) (.w4 55943870222536006 28922398104290086 201188601165971958 94930191201013838))) (.seq (.seq (.w4 134339213458344590 141511976406260519 130402059795369874 287741379359087398) (.w4 181209105056074438 53137401961979734 319268694187377670 134341000117554390)) (.seq (.w4 95774461644049734 63404177791323610 180497780938050058 308009475931574450) (.w4 135574168089338130 5000173081273198 292104962786269650 147708111044412098)))) (.seq (.seq (.seq (.w4 174312182129954238 36248903359336178 124770846614426814 150383514662274830) (.w4 134343654509317130 297880293807296694 297452674027654411 310679876025782186)) (.seq (.w4 308009475931573994 318564624477921554 141063226365248518 211040002191727246) (.w4 132513422837488854 287742298316672266 63827884906318830 63404182084454158))) (.seq (.seq (.w4 134339441146272182 179660404129730738 174449664044114482 318564624477918258) (.w4 282252681768670398 71220489462242 17663437409026834 136308425865502558)) (.seq (.w4 214135423657118470 135044258204687678 76212740925754674 129269313899136918) (.seq (.w4 136449180534251022 36248684567142066 172758915793756642 179655997493154614) (.w4 288451071176155698 319268694199833434 185850774918434119 148554073365875398)))))) (.seq (.seq (.seq (.seq (.w4 124766212445114498 134898731628694734 229333676511398742 63404156266811270) (.w4 44129116360745706 4157264417593782 145034171628851290 172479042688327234)) (.seq (.w4 150527954493443818 288442751709684450 308009476066055002 131528904821907730) (.w4 316698183117378750 272542572301976806 288442751839707522 308009476066055002))) (.seq (.seq (.w4 119566239786541330 312085876622795231 118290776060922334 81003162784305102) (.w4 310397847085975826 62981982606397482 128986863748581134 62841240726998042)) (.seq (.w4 39195396949870346 231449867076706742 60026374973625354 136871654999654402) (.w4 310264707339325306 61433363514073898 134339209163375846 181772054865580210)))) (.seq (.seq (.seq (.w4 41593483511796574 318568395357888702 174312182151057074 119565805732700722) (.w4 140922879842260158 130822111958082178 286055815078939362 186834567199396910)) (.seq (.w4 122093299752833058 308712128271161782 319268311919698398 112523429644143942) (.w4 63827730235721486 314200619777066770 308009475931574450 139372169014485266))) (.seq (.seq (.w4 312793369309419878 145318326662537854 179655997493153586 288451071176155698) (.w4 132373351228183386 225154265535941958 311672082223267981 228773080272144078)) (.seq (.w4 297876376769990834 310682245963945150 55943870083993494 24848995181987502) (.seq (.w4 35686043763679422 239187511762322918 239046865495986106 35686374601464166) (.w4 41588054633816966 311668487548510398 139017102981798142 0))))))))
def a1 : List (Nat × Nat) := [(993,628935804359567783209728557103),(849,927852035767689274),(2167,927852035767689280),(2204,927852035767689313),(1599,927852035767689262),(1625,23204014888339437869643258988338651609909275639836),(2214,38387638032851622458515503),(987,20089165476225726904620519798458225032134561633964447443763204)]
noncomputable def s2 := ReplayFast.carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s1,ReplayFast.get4 s1 0) p1).1 a1 = true := by
  simp only [s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : ReplayFast.Good4 f s1) : ReplayFast.Good4 f s2 := ReplayFast.splice4 h ok1

def p2 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 70026643719525565 180497763757655962 308009475931574450 310260356778762514) (.w4 119565805909123738 139022853956244670 60171536187196061 134905620755058654)) (.seq (.w4 98314402109659394 172759839079468430 174590178041860914 63404177792636094) (.w4 80996342310045970 140283611303446302 263398810405900061 181209104894722750))) (.seq (.seq (.w4 63404177791323446 134341000133283730 150523333136685490 53129671140254598) (.w4 179660403993412154 35686421763137810 288450792013370558 319272391981339482)) (.seq (.w4 213010313113477982 52434315855602518 212061902275902 262272347763442330) (.w4 171773418312243850 314201706396062490 68470925121359514 138982549744846606)))) (.seq (.seq (.seq (.w4 180502892014541238 132373372546519218 4152367988802718 225118703089950910) (.w4 308713382309732978 119561815943487966 262309215878062642 286053018982094049)) (.seq (.w4 262268602483677038 112523863327707026 231585472030641626 172901276684982706) (.w4 150523333093692214 308717402535302190 53129014175925238 132373372703675582))) (.seq (.seq (.w4 225109739609984326 288450572957189278 139022853826220890 137575054615191177) (.w4 273813221185621838 225109739623878510 132372917427315314 288442751844420934)) (.seq (.w4 308009476066055002 58758856242209042 35401442181055130 270857587901927094) (.seq (.w4 297876376904470106 276482959916863190 319583691397176851 70645798607338) (.w4 33855691763548778 130542286242514382 174163911142740762 19774349409722034)))))) (.seq (.seq (.seq (.seq (.w4 179660404116881482 270889800297554194 58054894736180885 134617003235934818) (.w4 135010728373981994 132648456724486598 23300766836004030 21744622703280150)) (.seq (.w4 174312182023787286 23995868723613478 297876376904466994 282534628073508566) (.w4 119423414736424703 186556330576511802 192178988337012174 94368156104724278))) (.seq (.seq (.w4 63546006196783110 273389110469662542 637521328279294 285487814069520070) (.w4 133490974561862662 43981957668472010 172901276677116694 181205063376375530)) (.seq (.w4 276482960014382130 150526330983485142 171070503796015222 137856315024284606) (.w4 19773696602218026 270853456142992042 136876950813875846 308009476066058978)))) (.seq (.seq (.seq (.w4 288451161220915474 132653283194016602 285491632527971518 774230154350334) (.w4 133638510984896034 274939039523348486 23995868723613478 136727073675480894)) (.seq (.w4 294924995490554738 270893571297055730 38360468250234697 293094158196215034) (.w4 131106275563212598 22734806062007290 39905067546514562 172333615005106854))) (.seq (.seq (.w4 274939039657692906 137156948194951614 41588054650723226 2604672432279374) (.w4 308009476066050610 314200619631321362 319267165190164286 273210831656525830)) (.seq (.w4 99716232340507898 43141741874323930 137007968577200942 33710814159769422) (.seq (.w4 41592521401637786 136453385434112862 137290152186420914 314200619627389750) (.w4 294925150109237322 137572241616999410 308009312851271186 187958538707570487))))))) (.seq (.seq (.seq (.seq (.seq (.w4 76071887474067198 181067057389307662 174168171772711774 273848323989640018) (.w4 32018721346356089 99718478484538010 133493714880499386 316871771734348990)) (.seq (.w4 173042018341160134 136453385217838826 137290152186420914 314200619627389750) (.w4 294925150109237322 137572241616999410 308009312851271186 184719033867996967))) (.seq (.seq (.w4 2040987808635470 184686977106903722 9078279033390062 239330741119811586) (.w4 136446311489805918 137012151835100386 2611909327258854 136726596661084722)) (.seq (.w4 137297810366730034 314201036381033302 294920726434219166 317161020593869810) (.w4 55943870116766578 32018721528284030 173042018423473134 179660404007961258)))) (.seq (.seq (.seq (.w4 211040366116184338 147989976777958202 174312182032962606 141942216071226171) (.w4 130818804901286058 181766565861201062 217691029699236914 94934653672294909)) (.seq (.w4 186554393601314230 149538149185688738 134898744659611810 171912308882867870) (.w4 173042018461094682 182049488306507498 61048959406900590 26115761272068581))) (.seq (.seq (.w4 61010180127260990 43140114252897482 133916940862426762 249887702293616074) (.w4 130400406286042046 21884849126971982 6122362075021794 211125559951406)) (.seq (.w4 195555455203869334 41593182861726482 231590600459756342 112523429517790954) (.seq (.w4 63404177792633862 90425754029854066 107455024481635682 174168150194587414) (.w4 4161477705142450 294915486323901098 174312182140965874 317337251532965090)))))) (.seq (.seq (.seq (.seq (.w4 116887060478496849 134898791819054598 89445641417364670 41597516455420698) (.w4 319272671205203974 63545709797639934 150383321497798410 294915533846810806)) (.seq (.w4 43004393277690866 205410948352935386 45819701348863226 171774109610088934) (.w4 180497763757657630 231448501283262642 134343654455843254 297880293807296694))) (.seq (.seq (.w4 136166240978772763 63546607632457254 297875483444709130 217688663122681383) (.w4 138564636619247718 141656768419792862 130402931858149546 12455463361118526)) (.seq (.w4 231590600455028790 63404177752919786 150523333130785802 46658461145965406) (.seq (.w4 4161400551575262 319263595779399210 41589536314302274 179660404151885830) (.w4 293052244944298546 22730274870067726 18261245334455402 18225524074546649))))) (.seq (.seq (.seq (.w4 4161434907906850 49473416915911338 41589240183719622 231589238771622078) (.w4 127160368769076970 150383514662274830 179655997515307442 179936957230424338)) (.seq (.w4 48063276069626418 48915960241000146 174312182023656218 290702225442702762) (.w4 39618296644963982 70383793144470 52712178741215858 15693653790098814))) (.seq (.seq (.w4 179934345718079298 172056825976917714 41597516604576546 319272671205203974) (.w4 180497763757657630 19774349409718450 46374559378776254 122231601829315950)) (.seq (.w4 231452482637862078 134343654455843254 297880293807296694 149536890789594587) (.seq (.w4 18547414797195502 134342692340830377 149508042705670322 126140547144423510) (.w4 149821642980917774 171067763822235258 294356170 0))))))))
def a2 : List (Nat × Nat) := [(2268,113263187959923),(2270,94904919883652308499030027),(1930,28580937495325630797725376409940238348),(979,399600308151527972896255864254254189494273497131761675),(1237,113263187746931),(975,34760675953436913524138029),(2254,89062454391654372197275661550664130590),(433,5687030347042805381125193406740771001424420918),(1929,347128062039876620647783034917086053072912),(1546,64306576937012928878563783929151004831),(129,26716522072595049439842297322046743278325812126470673218519046),(374,5976880139275735998801420595899670306184478749),(1064,10060706583863921023214223625158752),(2245,86317714848213826386858873976721395793106806022279635991596415827214928808575715894791693653435559248097677996716775928215207947)]
noncomputable def s3 := ReplayFast.carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s2,ReplayFast.get4 s2 0) p2).1 a2 = true := by
  simp only [s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : ReplayFast.Good4 f s2) : ReplayFast.Good4 f s3 := ReplayFast.splice4 h ok2

def p3 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 271695329989436181 108307240461472606 63404177800236342 180497772347853806) (.w4 19774349409718450 174312182138208330 186832746094331106 231590600457913350)) (.seq (.w4 150522843638993750 52750464346297330 22173277619814669 316069540288073338) (.w4 224551243355066261 141758401168084218 56932602693753018 37367308817334802))) (.seq (.seq (.w4 22729660689744330 18085439438001610 9359332886380562 314201714986390306) (.w4 35819552725869366 18513914061854414 137299064288249294 4152488216821834)) (.seq (.w4 172060579657098098 63546281132105734 122234556767602442 231590600196166846) (.w4 150383321497800426 297880293807296694 223566011253498718 49330214228791470)))) (.seq (.seq (.seq (.w4 21749931299767334 1477801609854994 205413298696690254 172760534894051854) (.w4 52287282196718306 137299064288249542 4152488216821834 172060579657098098)) (.seq (.w4 122234582575423494 35821790548399294 63546856618918918 231447388940994314) (.w4 308009475931575126 141054713862758674 287636341640339334 287601350478073749))) (.seq (.seq (.w4 43140114002149902 316031250683200974 41593178566624730 63546607602836338) (.w4 150383321497798410 23995868762804406 179660403991970354 43985784696676626)) (.seq (.w4 308008183051781742 48951144613090494 146301126932631481 52746693346793702) (.seq (.w4 309556437331152961 33285547769011514 186830508416238530 137299103017927686) (.w4 231590600302466058 150522843638993750 56233717183091698 146440399837111099)))))) (.seq (.seq (.seq (.seq (.w4 217616835076493422 147708317116238610 33285908701319230 118997590147662734) (.w4 196506211750053646 223565350821367546 122234389208042258 203158791797052606)) (.seq (.w4 126173320966246138 314206168973776590 63404177800235130 149540648961772946) (.w4 63827730339141666 150383321497798418 297880293807296694 149996679908893534))) (.seq (.seq (.w4 228065978215892053 99998471766745238 39201379960819878 70894898184862) (.w4 31455780104110094 147705074241969674 141656845634831390 172901259541159902)) (.seq (.w4 41593251713585974 63546607684625206 63685661348529930 2604246999826550) (.w4 51022659114442942 48911772781973218 317294284601758910 180502892014541238)))) (.seq (.seq (.seq (.w4 179655997493154646 37129234489614898 271698284880007061 2604912837206822) (.w4 288450572849848510 133350055737660250 319829870159795366 63404177786606426)) (.seq (.w4 71319021786122 21747981400605550 52292268378366742 150524024619340570) (.w4 294915486323901098 17244913382170898 119000609640488966 150383514662274830))) (.seq (.seq (.w4 31174295479230738 316026032372646894 172052234792927850 24000335393264434) (.w4 297879894210445874 59884511311929350 147986545091876254 290699769983340630)) (.seq (.w4 130823782633377642 207242310433309974 134902880557014190 293512118786004138) (.seq (.w4 217377307976339158 181068367564706578 119003225281991518 107455007301240954) (.w4 19774349465159446 46374559378767946 37089823760125666 53134103468773542))))))) (.seq (.seq (.seq (.seq (.seq (.w4 134341000299349474 150383321497803186 319263119332282550 288450572957189278) (.w4 141943156709593946 186830508327375014 41597610862118374 180505572111360006)) (.seq (.w4 174169709423956146 4156349499122526 297880293807300798 70862246786671419) (.w4 318704034588463278 254814575084244542 319831622584175378 150100862943300858))) (.seq (.seq (.w4 181204840038081250 134341000219403062 63404177752919350 180497772347853806) (.w4 179655997493154646 134765867036123698 39055746144571331 146296960619578434)) (.seq (.w4 217375693024592318 287038430522839194 233417108151670870 196268179359470342) (.w4 172053072155188758 119003289833116510 107455007301242398 150383514662536982)))) (.seq (.seq (.seq (.w4 9640597427651242 39900046484636006 774118683643514 288442751550956346) (.w4 122234621342454618 318564620129999282 308009475931573994 249883616561307922)) (.seq (.w4 130393963762091490 41588054512441934 186830637407706047 774784415633574) (.w4 150523994411967290 294915533712465926 317336942454313970 131804998031319689))) (.seq (.seq (.w4 205165710985600186 80017210056973669 142222200857236634 24700174404095750) (.w4 174308939455860386 95777416534758242 81700540853323534 64108397758056190)) (.seq (.w4 131383034720356122 20059475173252298 174169709505749182 179655997478216542) (.seq (.w4 201571954095366706 44412416418709954 142224726091304710 297876376904475010) (.w4 144015788736323590 130819612209650978 143342031721923666 95071066167904758)))))) (.seq (.seq (.seq (.seq (.w4 201606991221033734 73536022999142030 20060291282312394 23856222090497686) (.w4 181772054726508706 231593280517379122 63546409907982058 62982519341647626)) (.seq (.w4 63685661348529914 150523333130785802 179660403993420638 308005614649549074) (.w4 185987900268385003 134898735991295998 172757086049604734 135289544778912562))) (.seq (.seq (.w4 211183582819065694 280428986951995090 20055777430806094 55807613381840898) (.w4 774221564151002 184579052132827150 314202144356107750 319268311919690910)) (.seq (.w4 63546409943898550 62982519341647626 150383321497798394 294915533846810806) (.seq (.w4 184621490935239666 131802013145436145 126178174265658130 262831187373000870) (.w4 139269299016633594 133639004986478602 288442751716496430 112521582687753050))))) (.seq (.seq (.seq (.w4 4153690848431646 231446529904943294 107458396173703606 150383514662536982) (.w4 134343023100760246 313775452243532911 95209402769545002 318702204982202194)) (.seq (.w4 73538380887300290 181205042025533426 127158650838000498 122234621126838030) (.w4 174450750609103282 180497772347853806 179655997493154646 134343654571057714))) (.seq (.seq (.w4 31706319441563378 32309005593019506 58759689359560434 132512903291012650) (.w4 116887923743723522 95777180411433706 150383514662274830 231585781424655762)) (.seq (.w4 150522843638993750 99721601084888050 254775238724227058 116889319809288758) (.seq (.w4 24840912005828554 99722236611858082 62141861157472298 181205042025537726) (.w4 63404177800235130 5200207743190 0 0))))))))
def a3 : List (Nat × Nat) := [(2245,1054460205841558473078210925215979759918984622816513589259),(1546,7849923942506461044746555454038175),(347,526799477902886920982867938553399209205790),(122,2035344913940047874920587390993123157561653534585057263628),(2085,152666635440979322223442063969192172605753017803849734),(2254,62267095819220728167112734),(1432,174444575805431458447304914314101194120365970921216394316828753932),(1311,628935807052990586249525190700),(1819,2843651300343225664851393427690543492586922028),(1457,38690238431636256213819403),(1210,36913085252118458145290986178765421151230232268270651673938006998834376004758298877972763392327335940)]
noncomputable def s4 := ReplayFast.carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s3,ReplayFast.get4 s3 0) p3).1 a3 = true := by
  simp only [s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : ReplayFast.Good4 f s3) : ReplayFast.Good4 f s4 := ReplayFast.splice4 h ok3

def p4 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 134758062861783785 217376118349041042 63685661348533086 179655997493154826) (.w4 256076256086663442 308013715086316670 23297690552345458 204000185678364674)) (.seq (.w4 2464329842497322 223565874806326198 288443726597527594 62699309237867354) (.w4 63546607591428098 45811776005310218 119701445196055386 123644757730597066))) (.seq (.seq (.w4 31315858835705526 211880295162123202 23433519875820570 143632371656757110) (.w4 144186314940159654 172619728660273238 288442751709680430 108301304847864666)) (.seq (.w4 4153690848431414 231590600276254910 63827730339141666 150523333136680722) (.w4 144048919155381234 318564620086221934 12003071311290930 38359544810636934)))) (.seq (.seq (.seq (.w4 33426057577301294 144189931373922038 288448171998517458 63404177792635738) (.w4 204034665585380754 144333001175797761 38352475285954110 51581992484013346)) (.seq (.w4 774071218930798 302947019369416338 62136093163721506 219801168472507690) (.w4 132505369855332329 137999333022046310 143484113795483614 23011659563732978))) (.seq (.seq (.w4 314205443015904954 63546856566498102 231590600276248330 63827730339141666) (.w4 150523333136680722 44125302423098354 174168274927816702 174312182160892766)) (.seq (.w4 57493013277286962 45816252297577882 70865730004386650 99720286834857678) (.seq (.w4 62141861157472298 180218754278166538 44126401782154722 122237142452080638) (.w4 317296964783771382 314205443018134314 288447012317107226 231590600459752282)))))) (.seq (.seq (.seq (.seq (.w4 63546856566492906 63685661348529930 150523333130785802 318568395477423090) (.w4 116891527370023739 61579649941835902 52293557142758194 181064042411790066)) (.seq (.w4 63546856534119454 272542670989231882 319267379645587842 174312182138217270) (.w4 231590600276250358 63827730339141666 150383321497798418 297880293807296694))) (.seq (.seq (.w4 317830108691112798 223565956411360202 148269188195620906 52146969895837250) (.w4 63546607591428218 143768663940597514 57640597991364819 55806410600421150)) (.seq (.w4 185005237515126038 70865858810546734 286758901240237818 314201715122441730) (.w4 127158650918343738 134758062861781266 224548279774678418 139965650620845082)))) (.seq (.seq (.seq (.w4 24284039434017690 63546607591428218 19783291666237194 301819861120255206) (.w4 143763471058934194 174312181902287730 231588787981590718 63827730339141666)) (.seq (.w4 150383321497798418 297880293807296694 42122517144740702 775351170965042) (.w4 184718668600639494 52996703332667066 219203167179048394 314201697941000322))) (.seq (.seq (.w4 63546607602828446 150383321497798410 44121329597616310 19782827925114998) (.w4 317161673275932746 297880293807300798 192010794138673158 36525379263202250)) (.seq (.w4 187674134495042026 17944753640381006 1618762456827566 351863170997978) (.seq (.w4 259311066415300622 43846743590244478 147283106601960662 229335854057588418) (.w4 316731339188929862 317016894382346118 141231416055234634 317300984839344118))))))) (.seq (.seq (.seq (.seq (.seq (.w4 172479051327144054 314205653471662894 174312181902283806 231593280517382334) (.w4 124765744174665450 64109389896025870 150383321497798426 297880293807296694)) (.seq (.w4 203158779173118814 225254286684131370 75087549674360254 133632180135333338) (.w4 310400951396700026 196544156754844642 31315424793658570 60306020203167762))) (.seq (.seq (.w4 174453593717671598 47500248923444066 288450482526954086 277893234046995854) (.w4 180497780938050714 179655997493154646 315046397731217970 186838694635570898)) (.seq (.w4 319272581144055782 310582174211707738 59462557382543029 132364584936481430) (.w4 35717839400276782 97186109888072337 63404177771007002 29766900274864791)))) (.seq (.seq (.seq (.w4 12034268767126594 50735870995136686 46661020787082646 294920648986002366) (.w4 319267362740704242 47504221905552614 317156356029751858 233413164365488866)) (.seq (.w4 50172916747534594 109009910191165078 174590178076987006 41597383220592714) (.w4 317156356241170622 144891488597773710 113513264987180966 174168150194849566))) (.seq (.seq (.w4 308009475931574450 143210008854602002 174313122754011962 214382106391809770) (.w4 128990351335034530 134057961769475702 134338371742671482 118999102113387566)) (.seq (.w4 64109389896025870 150383321497798426 174312993909051574 186830465400374262) (.seq (.w4 317297093758226406 179660404282172214 135434126366417458 310541363599844094) (.w4 63404177979155170 150523333130785802 318568395477423090 296045439876965178)))))) (.seq (.seq (.seq (.seq (.w4 130817872695862142 145735380933083154 52144852489537054 145452969498052302) (.w4 63546409981124614 143210073245419274 231586902369575794 145318249347485418)) (.seq (.w4 150383321497805434 297880293807296694 317302256142852958 46945639953237711) (.w4 61297616617932478 145318249320353658 181908750823531130 294920726434219166))) (.seq (.seq (.w4 63546409943898550 150383321497798410 297880293807296694 143210073245426526) (.w4 314206125888316274 135468231479173755 776433522639010 315050443448327470)) (.seq (.w4 288447033798762686 63404177786606426 140950538120006638 319267362588263790) (.w4 134341000299221018 145738258532604338 150524059114741050 310546358641169394)))) (.seq (.seq (.seq (.w4 248579082675102522 277186905114485630 126175592957155510 145735161818711782) (.w4 41593479299403002 63404177800236158 143200474153816090 174312182138217330)) (.seq (.w4 231590600276250358 107458396260472866 174168150194587414 308009475931574450) (.w4 140952694430834962 145699978687357754 62700443130732510 179655997493153514))) (.seq (.seq (.w4 174172363775615538 145461671355944986 319730072467604846 70865768719781717) (.w4 272125659955533518 56225569587400378 775007561123234 22166835168346130)) (.seq (.w4 19915331991700074 177968002437419030 72694239288170734 174590135128101658) (.seq (.w4 127158650849658014 294915486364534542 231590600276250358 63827730339141666) (.w4 224586148620863250 0 0 0))))))))
def a4 : List (Nat × Nat) := [(2254,927852031874818078),(253,628912229826375358838603096075),(2213,2372492437175151043307955746498297504834505167203692675130),(2206,1144027568539590686),(347,1085480773383774238),(2271,927852032814899230),(1595,643118630747688346982957138255423213956919692922373227968261017874361169382836034477669289545532603693031988333234929668)]
noncomputable def s5 := ReplayFast.carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s4,ReplayFast.get4 s4 0) p4).1 a4 = true := by
  simp only [s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : ReplayFast.Good4 f s4) : ReplayFast.Good4 f s5 := ReplayFast.splice4 h ok4

def p5 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 317156355996195053 48910716100740330 319267362625626118 287038542179804030) (.w4 179655997493158750 174172118962479666 319729977981210346 170644219674698573)) (.seq (.w4 33715044745544894 287038542352158586 41592521416576746 318568395357888702) (.w4 145030757280977750 52152639012807478 174312181909098534 319272581144055782))) (.seq (.seq (.w4 145318249347457659 310541715788473026 140948674090307622 294925089987432422) (.w4 317157249594368738 150383321497805682 297880293807296694 5700002791662430)) (.seq (.w4 210899118473285386 62001450162922198 181771947374871786 134341000173261662) (.w4 107455007301241982 174168150194587414 4020740216787122 179660403991978810)))) (.seq (.seq (.seq (.w4 174312182140969522 319267362599011266 314200877602377754 215824866322716939) (.w4 72152355541854 36382494290288242 135464270448268478 63546409943898378)) (.seq (.w4 63685661348529930 150523333130785802 140958316523754482 145039725016846382) (.w4 174312182159057718 225576598111330866 317716686043283809 46936384018646642))) (.seq (.seq (.w4 317297944025173882 308009476066050122 174312181912248594 319267362599011266) (.w4 48951050385428506 134757637895297289 288450882055901094 317156356268036954)) (.seq (.w4 145778596989964262 310682444651896769 134341000172609502 113506719300521434) (.seq (.w4 150383514662799134 143209845612027082 41597610816512882 317156356134871046) (.w4 174172230515237054 297880293807296694 285881753952265054 248194999663793106)))))) (.seq (.seq (.seq (.seq (.w4 231448325236007550 63404177785424902 259312810311881738 231586863608958706) (.w4 286053044925174614 143209845612022474 41597610816512882 317156356134871046)) (.seq (.w4 308009475931578558 145743257867460882 177968002437390275 66786837261946610) (.w4 74137455642347586 90567342079940381 178107067948042742 134618313390755310))) (.seq (.seq (.w4 90004658406590995 95775960533244162 64108685521389326 224373501526083354) (.w4 90990559465901550 211882550103706122 109004150672530774 231448127669733406)) (.seq (.w4 95774152315967926 63546281032486362 259313411635349258 319267362751713302) (.seq (.w4 288442751842582642 294925085692466010 150524059110675250 318568395477423090) (.w4 309099131678691058 11894231231168514 47641063886099634 4012287716295910))))) (.seq (.seq (.seq (.w4 33711948046729290 145030413691719654 144893498434855734 308009476066058978) (.w4 187642627848216850 118571357686531766 210195384044945806 310679115837935654)) (.seq (.w4 139404852612502718 172759693055692822 181772054850507570 174312182033093662) (.w4 63404177792639798 180497780938050714 318563898499863382 179660404285046898))) (.seq (.seq (.w4 144437378555650322 11892367454050946 203858662052134918 150527954513893206) (.w4 14144192863208450 145074256695197938 12040341962297353 2466889768566830)) (.seq (.w4 297879894215950738 42714353983586351 317715255823901378 211821595922442) (.seq (.w4 145035473033691182 134338010973935606 63827730215408478 150523333136680722) (.w4 288441557667741810 8521853091910490 14153208045314238 70731679439443))))))) (.seq (.seq (.seq (.seq (.seq (.w4 33714954256585478 130534752759913090 14179561810493510 237072731075317757) (.w4 174312181902282934 4016333737501534 297876376904475450 275606422686736946)) (.seq (.w4 263253881009308970 493915062210562 12877482344777106 150527954513895670) (.w4 130680077523551390 297876376904466546 12913122014987266 303363657129989729))) (.seq (.seq (.w4 5419606641803914 13299900977184798 144185558967975954 315886823816496546) (.w4 171914950418958054 62982519341654754 150523333136680698 14989644172693122)) (.seq (.w4 316453944148038386 288442751588173130 174172325012247386 179660404286235506) (.w4 23822250059309618 52989006715093014 144440539409096606 284786707955129658)))) (.seq (.seq (.seq (.w4 170645306293686454 316453944148038374 288442751588173130 174172325012247386) (.w4 179660404286235506 135284305022231090 285806676737466298 144187272785107269)) (.seq (.w4 135459856298874298 186829190005200886 2329467868479614 174448216488740078) (.w4 63546409981124614 63685661348529930 4015612025705482 135363369891340478))) (.seq (.seq (.w4 171072221973385225 310682122565259266 133492868688712894 144048949139146938) (.w4 181766716347187566 174312181902283826 134341000301191358 317296655596850302)) (.seq (.w4 180497763757655962 150528465594553174 314205533338407922 58023280739161118) (.seq (.w4 185984614608078486 270996620280398458 134617003223748518 294919506555900714) (.w4 288446806273627122 23542647433270106 236658799066678838 294916010295231974)))))) (.seq (.seq (.seq (.seq (.w4 140356137412793330 33851667481043814 215827374692309910 174449663929032670) (.w4 134341000301188146 107456506248366022 130682052999186198 180497763757655962)) (.seq (.w4 150528465594553174 237081887926457330 181203766300841150 23263307319812922) (.w4 131243676022277798 149536310877816290 36101899805201182 2609173323383466))) (.seq (.seq (.w4 174312182138212214 67345025221598746 68478471210343050 174168150194325262) (.w4 179655997649785010 129980659288056370 119987763827021674 17667122623089418)) (.seq (.w4 313774928346023642 22306894052524694 52285009883628138 89165232748957662) (.seq (.w4 210902692024618726 172479042698026522 67345025139811186 130682053058301238) (.w4 180497763757655962 314206164551799638 309693446591153154 172900597950775410))))) (.seq (.seq (.seq (.w4 297876376904466506 185990292592992262 308013676438163318 52285010115991403) (.w4 52987670947758702 14707203120365714 319268243058132206 63404177792637362)) (.seq (.w4 318563894227047434 19774349626639362 150520012962603618 179660403991974706) (.w4 186834335377334546 317298197397181606 5528094479032882 44403126404317202))) (.seq (.seq (.w4 140949249697055350 19774349409584066 297876376904466506 312335973678391302) (.w4 312406139462815498 150528276524634021 174312182140965874 212276850738795710)) (.seq (.w4 23859159657809470 44263557325071170 135890804883787494 319267092040587114) (.seq (.w4 107455007301241982 174168150194587414 237073401090347186 4020469512077994) (.w4 6437222417566 0 0 0))))))))
def a5 : List (Nat × Nat) := [(2254,113263187484702),(962,9736710446947366087966390656147602),(1877,35352892237530246076125347977211221031161425010826),(526,68463274161881492955152090932169572490),(643,4728332417275259786678741698682029575572095110),(644,46407605797075099086589503666716516044223953453114),(642,159215372759439454441457256389004616156222762132248330294560448570),(1287,113263187484718),(100,22930744856064052579214956093650354187),(1684,927852031874965533),(1958,106390084248998394494197791),(2023,18777313029810384539162815447068565518),(989,927852031874965548),(1321,38387637879721537338449951),(1498,12806550466931703984050357426319763815174492625365210052476932)]
noncomputable def s6 := ReplayFast.carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s5,ReplayFast.get4 s5 0) p5).1 a5 = true := by
  simp only [s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : ReplayFast.Good4 f s5) : ReplayFast.Good4 f s6 := ReplayFast.splice4 h ok5

def p6 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 294915486466512745 174312182140965874 181203766300841150 309804833611260730) (.w4 179660404028278502 27242476409692434 39617991687872214 70383788950166)) (.seq (.w4 265782882325430426 317161518804308754 23996843427434114 139259824353247794) (.w4 44130293064999102 308005447274405894 265827614331306410 136062118198578973))) (.seq (.seq (.w4 241578160127936709 140395280495086282 231590600457787478 79309206153006826) (.w4 133630324871073410 67352631521903018 150383514662274830 309837731950562938)) (.seq (.w4 4012120099594142 318564620087530686 139260348209238198 297876376904471582) (.w4 174312182059959526 235637946783179314 133915725479485602 150103547393416062)))) (.seq (.seq (.seq (.w4 211623796481498 265782903650193146 172055730604417858 317157477251617566) (.w4 89581372085838706 174168150194325262 309700078294995122 186829095409619126)) (.seq (.w4 284782765142119590 181200617935012522 294916676306927730 210904581948380146) (.w4 308009312851267446 23575236575399707 147141583115191058 132505503000496906))) (.seq (.seq (.w4 134901398907851566 12743887410594871 492987090011238 21463130567147522) (.w4 134900501223244854 130680313647403798 150100098323645442 211744780546249775)) (.seq (.w4 211125580268962 24004991013291114 287990548413089098 147145629064826430) (.seq (.w4 277753364049494870 89723053540213418 22870381013175050 259872968396571286) (.w4 211743594973302850 89159430241850414 181907784412893294 118996469425050678)))))) (.seq (.seq (.seq (.seq (.w4 237074216896105842 122230588254528098 231590600335627454 284782765145394922) (.w4 181200617935012522 309842580756955250 174312181993248618 67345025221598746)) (.seq (.w4 68478471210343050 174168150194325262 179655997649785010 129980659288056370) (.w4 90567332368846618 73115386698205714 89442000392494422 181909893241573478))) (.seq (.seq (.w4 284786458893950490 185990292544493418 139260477037945442 182189955076921938) (.w4 41593483511796574 319272671205203974 70021000218745266 67346695755728982)) (.seq (.w4 81700845847776262 64108397758056190 239051624079230746 63545065789525634) (.w4 150383321497798410 308009475931579230 239083338406633746 52144856766685097)))) (.seq (.seq (.seq (.w4 41597516483858554 44126732665290866 2612854345764982 317161673364672502) (.w4 297880293807300798 146547440029081606 132648117190590966 130397326946671170)) (.seq (.w4 131807888690322290 23293856077513334 351863262347306 42858681930416142) (.w4 147283072241304762 245940356776141530 122235037924790402 19773696865541326))) (.seq (.seq (.w4 148271331332523338 4016548411153986 102107970637865786 231585472031295246) (.w4 319268307524196786 288442751842460510 150382106014323546 179660404129735042)) (.seq (.w4 174348152492073522 134898761865433229 251435548385548394 41595124067801442) (.seq (.w4 206822739367235266 62841210661309274 107455024481635482 137435665733846806) (.w4 308009475931574450 301816098723143954 314622968731636570 254528294050797862))))))) (.seq (.seq (.seq (.seq (.seq (.w4 294919506520508126 127165909378733814 64109389896025870 63685661348529946) (.w4 150523333096576010 142083585079841778 174311696670855282 141343391328444802)) (.seq (.w4 313220881872918822 206822739367235678 63546856788004894 63967144920811274) (.w4 180497772347853806 179655997493153602 174307715374981682 46803007317975426))) (.seq (.seq (.w4 223002826070623190 183881296279968846 134339703001519022 127158878471263990) (.w4 64109389896025870 150382200511334170 131523703453454518 294924995498279474)) (.seq (.w4 174870884381168626 40180555101970438 40462038650914442 272542688420370010) (.w4 223042945505891162 148972218456020105 317154943042263262 127165909378733814)))) (.seq (.seq (.seq (.w4 149256626912954126 40180555101970438 40462038691415690 272542688420370010) (.w4 177123671921594102 63122694210918594 179655997481096202 174312590017765938)) (.seq (.w4 148945127111987378 317153817883905274 31182156345186498 313921111764697090) (.w4 297876213674872966 60593189440037250 72192165486510 149261686512878710))) (.seq (.seq (.w4 314200873298895122 301816863348822150 231728266753254107 177118865723686974) (.w4 222866748616546654 141374855149328226 283522892454105182 70379537236118)) (.seq (.w4 174729128736130174 172901276785514074 101691835444563690 180497763757657562) (.seq (.w4 179655997493153602 134619928197275922 314200873061524186 148839293645686086) (.w4 47543297411718722 132933754182244737 60873510075434310 206817838858438346)))))) (.seq (.seq (.seq (.seq (.w4 150523333096576010 142083585079841778 301816863348822150 132370884603514618) (.w4 99156550819808583 141373789979613402 147428169374699406 31180584369587526)) (.seq (.w4 64249779436847146 132928887860562006 19780813409420446 83818763104751646) (.w4 137435665733584654 308009475931574450 301816863227322642 55943204312419994))) (.seq (.seq (.w4 150528345427739518 41597516458688630 308009476066050122 301816863232303378) (.w4 216531117891951539 77201373785954586 97749798623972098 4156255116267406)) (.seq (.w4 64249779725602846 76352142644546378 137435665733584654 174307715237744818) (.w4 41591984528105858 308009476066050122 96341434924114194 62280885051657610)))) (.seq (.seq (.seq (.w4 262974708106989710 132933754182245354 121107729216114410 64109389895501566) (.w4 63685661348529946 150523333096576010 142083585079841778 174311696670855282)) (.seq (.w4 134906462638514562 175155356093875914 124765709778755282 63404177800236342) (.w4 180497780938050714 150527275873931442 134343023220298738 301816863227318082))) (.seq (.seq (.w4 126321072114275187 314623153402908406 300688669767569330 279576246831088502) (.w4 61157300169283162 206822739367235322 63546856788004894 63122694210914058)) (.seq (.w4 150523333096576010 142083585079841778 313924178496262258 147423470680442571) (.seq (.w4 99152573465956274 279581164848612470 206822739367235266 63546856788004894) (.w4 63122694210914058 150523333096576010 142083585079841778 224867232868537178))))))))
def a6 : List (Nat × Nat) := [(2201,37783175050986714638589997),(1238,13826072691),(1808,6369308036905347305997290187939904),(2230,1135020363513069613),(337,133595712046410936823922842),(593,1272679438741351704137048891437),(1772,7600896291126112526367),(1766,5172640919436435920162414528143405),(1244,633902378470253115428925046899),(2136,10345153024798684462351725809352838),(434,927812449456357421),(1597,9408979001561052618867)]
noncomputable def s7 := ReplayFast.carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s6,ReplayFast.get4 s6 0) p6).1 a6 = true := by
  simp only [s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : ReplayFast.Good4 f s6) : ReplayFast.Good4 f s7 := ReplayFast.splice4 h ok6

def p7 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 96337836816011185 127162632394842466 63264638548379406 150382200511334146) (.w4 297880293807296694 134624618331574214 247528919123824186 121956620928487561)) (.seq (.w4 83527701537954682 145180118983843846 83572094560965466 201326246296227717) (.w4 285347089444177018 294924986830096710 145179809823658994 272542688265970402))) (.seq (.seq (.w4 149085765819765594 219906442338047998 235807008424529798 294919506518672542) (.w4 102255373939840758 113506702120127858 63827730236245790 150382200511334162)) (.seq (.w4 297880293807296694 186838226511400902 148979099091111815 59751772124284602) (.w4 288447626372382722 145174818958806918 113506719300526818 137435665734108958)))) (.seq (.seq (.seq (.w4 308009475931574450 148834414521164050 174312959386656322 116887892787962242) (.w4 61861893719266410 63967144920813290 150523333096576010 148834229992100850)) (.seq (.w4 224832692623318594 174307900052414470 201326203305526134 147389223673078034) (.w4 226525485232366318 206822739367234010 127159952416509982 64109389896025870))) (.seq (.seq (.w4 63685661348529946 150523333096576010 148130542550324210 134761464709582842) (.w4 71320348074070 301820634263782518 84514895554844967 63545576718533550)) (.seq (.w4 150382200511334154 297880293807296694 301816863229022150 140106525517979371) (.seq (.w4 237213970821877370 76355368256082730 272542688187057934 353641374093458) (.w4 99150172636775550 314622969715429490 31182942320398430 294921550836727810)))))) (.seq (.seq (.seq (.seq (.w4 63827730445308774 150382200511334162 297880293807296694 134343143354863558) (.w4 178391695417122902 206112369090565066 127162632348437722 63264638548379406)) (.seq (.w4 149261686459401986 217373571310229750 145175218509778866 40180555101971170) (.w4 288446814860809818 180497772347853806 179655997493153602 174307715374981682))) (.seq (.seq (.w4 177162202027204994 172615957575309909 88601220917334834 77200282881299370) (.w4 217375340874898458 147432120583260930 314200873286700778 63404177752918102)) (.seq (.w4 180497772347853806 179655997493153602 272542688260334130 149257438895083514) (.w4 148135095197440246 40180555101967194 201326211895723658 246820258122375442)))) (.seq (.seq (.seq (.w4 88177781021020121 103764459163553442 254245595103169486 66646289755871850) (.w4 24988663167883723 133915252832015614 104077664083188170 149117113540742110)) (.seq (.w4 134341550039699014 102816266560675846 63546856554170118 179655997521200906) (.w4 150382342205150966 272542688169500758 308013581915325922 55663564493623434))) (.seq (.seq (.w4 297877038092451850 301816064523440122 284650565150282586 217377874901533382) (.w4 290134646675279582 140105598026456182 128568246305757642 246786198983090530)) (.seq (.w4 226521533780133106 50456088239867614 40466582715303562 288447626497693942) (.seq (.w4 4158067486036786 127165321125629982 63264638548379406 63685661348529922) (.w4 150523333096576010 142083585079841778 143912399186104434 291265442871059162))))))) (.seq (.seq (.seq (.seq (.seq (.w4 58335704010627319 149253525935825614 75086050801292074 62983146391799566) (.w4 150382200511334138 297880293807296694 272542688265965510 301816863387357178)) (.seq (.w4 40041126767859958 140110588743188538 55099489174233802 102248076734562422) (.w4 313919359439144702 148831240446742210 147423131134402114 127160867243892142))) (.seq (.seq (.w4 224835334086922354 180497763757657358 206822627713159346 179660404121866050) (.w4 174307809864262194 180742883131859682 228912108396549054 77201454105730026)) (.seq (.w4 210341777876914098 55380203816682358 20055154492375750 128149641575208342) (.w4 148977892358294230 314200873015908086 83812981898807670 63404177800236302)))) (.seq (.seq (.seq (.w4 180497746577263450 148130800101560130 132935446478786554 235814752312296606) (.w4 301816863227320566 268992684270097394 31182954019654358 99151345236901890)) (.seq (.w4 122654140868396666 147428452572795026 294919506555900714 85226137848846070) (.w4 127160072461028826 62983146391799566 63122694210914042 272542688256005130))) (.seq (.seq (.w4 228635246343294970 179655997562490562 297875483408933426 148135095177776718) (.w4 58585723946734426 56507881891890822 138419874652947754 300689679059586442)) (.seq (.w4 98730283902503742 172901276677639582 63404177800235850 148831820287511402) (.seq (.w4 149120948971052610 291264390561733442 121107729257664626 219908637068166910) (.w4 63827730300475746 224835334110250770 180497780938050714 179655997493153602)))))) (.seq (.seq (.seq (.seq (.w4 134338268682068530 84622159292470106 147428452842671798 251713273627482410) (.w4 106473319743951806 133915334494852202 267334954502262174 85226137848840310)) (.seq (.w4 83812805780376394 102247720232094686 143908602354927358 41591984676872922) (.w4 272542688169107646 113511645788446002 137435665734108958 308009475931574450))) (.seq (.seq (.w4 301816863227322642 59885121172901610 133495252427146790 99157053320532110) (.w4 52997231537098298 148977892068500254 267333562895503122 314200873015908086)) (.seq (.w4 63404177800236302 313919359518575986 44130202742104150 102253458503045254) (.w4 235813686944270078 219904277677542554 134340793969219938 180497772347853806)))) (.seq (.seq (.seq (.w4 179655997493153602 174307715374981682 240315194039312770 88737965075930590) (.w4 62278217784168594 267334976085758094 228635723037218922 291263093485410862)) (.seq (.w4 148130748714258426 206823327777758786 63545533761653110 62983721953593098) (.w4 63967144920811258 180497772347853806 179655997493153602 174307715374981682))) (.seq (.seq (.w4 66927926983893378 106051107221478598 124767397751755882 117906372315122998) (.w4 98309634892435341 174307809590708934 41597508014645986 297880293807300798)) (.seq (.w4 259174018498206707 228916776975799174 117870359003863066 83812982096727266) (.seq (.w4 308149289920825102 62562355559338130 245521099011854474 121107729257664250) (.w4 219908637068166910 63827730300475746 62359314 0))))))))
def a7 : List (Nat × Nat) := [(993,1144027562768080973),(1464,114852675792885823092252701),(14,46407717536276988170342746353313515650369631633452),(177,691528879646606586372497415458302784282794),(2230,13825368128),(837,225458330426761652029618303150110598910418043657837323004568010829),(1788,9334980346735731040333),(475,13307871243597008269065913431027602961808697283690097450761671849043042308)]
noncomputable def s8 := ReplayFast.carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s7,ReplayFast.get4 s7 0) p7).1 a7 = true := by
  simp only [s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : ReplayFast.Good4 f s7) : ReplayFast.Good4 f s8 := ReplayFast.splice4 h ok7

def p8 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 113511980821186413 137435665734108958 308009475931574450 313919067455168786) (.w4 111923531107606914 140107543426567202 147430132179734450 112529210589773942)) (.seq (.w4 294916676070475534 61717943743615126 245521099011985542 121107729257664250) (.w4 219908637068166910 63827730300475746 113511980821186322 137435665734108958))) (.seq (.seq (.w4 308009475931574450 313919067455168786 301816863157325818 140104601433578419) (.w4 226948376261102354 66925067549347210 149397394464510098 206817856151296834)) (.seq (.w4 127165909378728054 102812431121975054 41597507792340742 62983146566918334) (.w4 113511980821186298 228634760779204382 63827730301783746 150382200511334162)))) (.seq (.seq (.seq (.w4 297880293807296694 308189125845782470 99716902116986801 121955959574694598) (.w4 314200873015908086 102810670185516574 137435665733322502 174307715237744818)) (.seq (.w4 41591984697975170 297880293807300798 24001708610260722 38492057436198327) (.w4 29211972040232638 307304306596709206 24843763868539827 195559131906117282))) (.seq (.seq (.w4 39195405556187806 292102476000200366 139823800684580998 245521099016049854) (.w4 206819015666373410 294924995498279030 313918663654967054 62841210643749866)) (.seq (.w4 64109390056594738 132933535130781466 63685661348531946 150523333096576010) (.seq (.w4 142083585079841778 66965264197030746 18085486683823025 39195405678088334) (.w4 72204963090006 139831608941154438 172337166956037606 145170846101082926)))))) (.seq (.seq (.seq (.seq (.w4 294924617698579290 313924058361697266 58759195367547446 133917589499741738) (.w4 261424276458507706 46655235500874250 127864550237471974 129131204787375670)) (.seq (.w4 314200873172141934 63404177784245722 228637049975939802 62983146456554474) (.w4 150382200511334138 297880293807296694 140108278080933830 147389378291897178))) (.seq (.seq (.w4 4156031608759174 301821132454826014 179660404028285658 252801757066371634) (.w4 44130722520833718 127864550237606026 137435665793748526 297876376769990834)) (.seq (.w4 66930079667654598 145180299290939386 301816863381856994 135749749278809107) (.w4 148972313194335966 194438244109977974 251710932865452366 775772153253882)))) (.seq (.seq (.seq (.w4 313916048142828198 147431519448797214 102253458477879438 206815656899710322) (.w4 107457129168836714 235813686945056534 180497780938050714 179655997493153602)) (.seq (.w4 174307479006683410 311989226888700290 318284815804073133 44130722519387362) (.w4 63546783641572126 132934230749415178 180497746577263450 142079088102281026))) (.seq (.seq (.w4 137293811729108722 30474861040698550 195414717693625210 20060373045281774) (.w4 314201762205470814 179660404150575490 111931008760750642 148833229080823958)) (.seq (.w4 314622969748464290 211129884018238 294921370432504486 219904260497149054) (.seq (.w4 107457172029380962 137435665733846806 308009475931574450 35397520710639890) (.w4 174307809879199838 111927452531499746 252874160376842390 252839212138700409))))))) (.seq (.seq (.seq (.seq (.seq (.w4 109289400785502274 63404177786601590 219911325697909466 107457172029380962) (.w4 137435665733846806 297876376769990834 127865507938766790 314200873061388426)) (.seq (.w4 220927991943864882 31603320699814281 294925008256303530 145179809823658994) (.w4 174307878598681314 88878972258460034 251712539125943594 118997353972305914))) (.seq (.seq (.w4 102247720232094686 262972053647066878 63967144920816174 150523333096576010) (.w4 142083585079841778 174312590024183530 118432720422738931 293508528158478098)) (.seq (.w4 251713011600269550 127866749260604142 52993164239114378 4157036729798370) (.w4 132936137786986526 113512809779627166 308148830359848734 83816370714382430)))) (.seq (.seq (.seq (.w4 137435665733584654 308009475931574450 301816863227322642 66366944038855394) (.w4 24840920600219410 137295383586737826 313917568514463878 235811595373971310)) (.seq (.w4 180497763757656398 179655997493153602 174307715374981682 124171583965176194) (.w4 109287051432365282 311667710018654346 186833283044017638 134339209139787158))) (.seq (.seq (.w4 63546783773560862 132934231003039498 180497746577263450 179655997493153602) (.w4 174307715374981682 194466066917302658 129306512461995261 262553955766048521)) (.seq (.w4 77339259398724246 184723960102455310 310678763860332466 195559131794182282) (.seq (.w4 60165291326244058 139823800773707422 4157032434701502 75092450434158622) (.w4 73679509043088858 63404177752917914 62983146566918874 132933535130781434)))))) (.seq (.seq (.seq (.seq (.w4 63685661348531946 150523333096576010 142083585079841778 130543424561550170) (.w4 68506014894983882 133912821857329265 78045266059005790 262552160527648910)) (.seq (.w4 63404177798006870 150523333096576010 142083585079841778 145171477425622718) (.w4 313924178626548570 36107855800272734 229057281411351234 99714724814981262))) (.seq (.seq (.w4 262549793941557170 102114636451479670 63545306082117410 294916676303783690) (.w4 127864554512650382 226943106384332006 150382200511335818 142083584960303286)) (.seq (.w4 194431805961604850 301816863158765422 133497836964913714 99712512850986190) (.w4 316317244048605326 206817881636274638 294916676129849462 63546564657224298)))) (.seq (.seq (.seq (.w4 128005287628179210 226943102089495234 150382200511335818 297880293807296694) (.w4 97183292431339462 174307809649169814 316352269656335074 2610796926799289)) (.seq (.w4 316315517474118778 121955959413739658 124773372076689306 41589862750948598) (.w4 132934230930301118 180497746577263450 179655997493153602 174307715374981682))) (.seq (.seq (.w4 97183344132563330 217054482053666198 148975190650981770 97181325260293606) (.w4 145174827437069718 102249842120925922 137435665733060350 308009475931574450)) (.seq (.w4 301816863227322642 39619310226540399 24699878066299758 174307809590710034) (.seq (.w4 179660404270637794 313919020355625522 88881673680953910 194432076530650410) (.w4 141375284721025854 99715545063300130 126601537794805434 253439343838962018))))))))
def a8 : List (Nat × Nat) := [(2189,113258355646541),(1389,747749032103287420051278635019),(82,96718788228421268019740701),(1772,239480017382083543773742693705166771476231750731022342),(1796,1188499818375273308639146008733),(918,1257823553475133583780876755101),(478,2292152469459275469951022160666638),(475,139102046281805),(1381,62264992890402923354718239),(1800,10536850606407721877196729472120229235106234137602216076357847491735269671896297691625121430973373124635556876965496849178628)]
noncomputable def s9 := ReplayFast.carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s8,ReplayFast.get4 s8 0) p8).1 a8 = true := by
  simp only [s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : ReplayFast.Good4 f s8) : ReplayFast.Good4 f s9 := ReplayFast.splice4 h ok8

def p9 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 116745378089212961 121106543671709214 251429449298545514 262969914753485658) (.w4 63967144920816174 134337989444704362 180497772347853806 142079088102281026)) (.seq (.w4 66925230716817502 179660404281909814 149396934984278290 308013581915325926) (.w4 208470801152807770 66363947188031098 50177190238689410 36099623433872218))) (.seq (.seq (.w4 63545267436852002 62841210643744522 150523333096576010 205129388379934662) (.w4 294924995498287670 309837972495733746 308013573252518034 58588202142864218)) (.seq (.w4 196548675005777542 141377299064331299 85222770664867678 102247720232093782) (.w4 137435665733060350 132930893661278386 145180123260457054 297876376904475362)))) (.seq (.seq (.seq (.w4 66925230814334970 301816863381856986 5701090244073123 24699925572294434) (.w4 253402123613572882 314200873015903530 313924058242162878 301813586173960758)) (.seq (.w4 308009488844133210 146164375091454831 62984061188506430 150382200511334138) (.w4 147426575781138614 308146773149947590 294924995498287834 174312469913211890))) (.seq (.seq (.w4 88881673664569730 194432076530650410 141376147878384546 128712866372196342) (.w4 206823478115115626 127160072491699510 63827730235721486 132933535218337554)) (.seq (.w4 64109390056594738 150382200511334170 142083584960303286 134057003943661290) (.seq (.w4 314200873061519510 116786141682541106 92120810182346313 36108582745477194) (.w4 94510766217565294 111258591727652342 309978245975449262 172619788815634134)))))) (.seq (.seq (.seq (.seq (.w4 122940507657933614 92536833535577630 63264638548903710 235809855943018242) (.w4 142079088086030690 313921227828695218 148979721889718462 145172340727811810)) (.seq (.w4 39899952261440226 494155606982678 59180133223827086 274791734867854938) (.w4 66925230634503862 53172990219460994 253402239478075277 116743368079516262))) (.seq (.seq (.w4 205129388423975934 313924371669782674 179660404282167326 301816863372419634) (.w4 146719924869305347 308990665563116814 50737275570294622 141380503065927478)) (.seq (.w4 5700252715122706 318419046528778274 146155905334444102 96485124153085838) (.w4 4156998037473986 180497763757656186 142079088102281026 205129388379934398)))) (.seq (.seq (.seq (.w4 294924995498287670 139824041430684658 148839349440283946 308013573252518034) (.w4 293060353846219610 23011672450998342 308009475951891218 301821132454826014)) (.seq (.w4 253437033210252990 253399031265173721 49474434925927610 50737275459409406) (.w4 12596565723251822 59180137476325562 33988582594388694 172338296629166150))) (.seq (.seq (.w4 294924995498279030 313919020355621874 46523139478463030 301813586173956230) (.w4 279016620110877530 121107729146647458 63264638547855102 63685661348529922)) (.seq (.w4 113511980821188290 137435665734108958 308009475931574450 301816863227322642) (.seq (.w4 66364345542610666 130815991617752850 75086050676376658 62983146391799566) (.w4 150382200511334138 142083584960303286 143913485798018750 313917010172519014))))))) (.seq (.seq (.seq (.seq (.seq (.w4 176845864838177330 135744020050510347 137435665796366798 308009475931574450) (.w4 301816863227322642 77058088279974618 135747529038824778 198089189656429246)) (.seq (.w4 145171279763017786 150382200511341282 142083584960303286 143913485798018750) (.w4 313917010172519014 176845864838177330 146719370654548491 250729975244328922))) (.seq (.seq (.w4 72557298451680918 133916958014378042 313776010808853434 9078420604519842) (.w4 211125560606762 39337341360734210 172619780082435162 4157036729799470)) (.seq (.w4 63404177771006326 150523333096576010 205129388294868934 294924995498287670) (.w4 46518007228863474 66925230814334970 301816863381856986 50423473491742334)))) (.seq (.seq (.seq (.w4 300264941140510306 149115593145779478 278311224430103118 180497746577266174) (.w4 142079088102281026 308150990806126274 44130293064999102 149261561905349930)) (.seq (.w4 35822168576690030 145175261462990726 301816863387362018 38351457612112487) (.w4 6545120026886894 146156906298933270 176840921189917286 148839611301564030))) (.seq (.seq (.w4 297876174927106834 313919020370825246 148972673820074550 318459251643982210) (.w4 135749955555892933 14426075746734002 313916902718508158 134337989444704362)) (.seq (.w4 180497772347853806 179655997493153602 308149066800898610 318423887002013834) (.seq (.w4 38773880304733791 171770910105603678 145179809697960746 27092166348055266) (.w4 57219364646749294 33574276950982662 66925230818136122 129452708908048770)))))) (.seq (.seq (.seq (.seq (.w4 132223778955268237 121107729159622238 63264638547855102 63685661348529922) (.w4 235813687009551066 180497780938050714 179655997493153602 174307715374981682)) (.seq (.w4 285454761177981314 496972835258930 228495947550627970 180783636923620382) (.w4 77337464115370378 102105174628437634 73678366598432546 102247720232093818))) (.seq (.seq (.w4 63827730235197182 228632244036896530 150382342217338562 318422645643219082) (.w4 147426502754896570 308146773149947590 294924995498287834 174312469913211890)) (.seq (.w4 317443061313544578 78610337839387838 112520723780275142 219903594777085710) (.w4 107457172029380962 137435665733846806 148974967333785778 96621682678894294)))) (.seq (.seq (.seq (.w4 205129388377706078 313924371669782674 179660404282167326 301816863372419634) (.w4 132652073048376479 77337464074737882 129411069076508594 75085410785234558)) (.seq (.w4 180497763757656186 142079088102281026 149258366452960962 145180299450058606) (.w4 308009476066058978 318427778123637010 128707806901997151 36248816485371606))) (.seq (.seq (.w4 174307809873695934 36284667829232354 145180119037579025 313774253915841250) (.w4 301816098883175366 282567734789346138 141374880863033173 282533744389327986)) (.seq (.w4 14003382272593482 313782616212571774 129412396409095110 4156302425919190) (.seq (.w4 112528622336675870 313916902718508086 134337989444704362 180497772347853806) (.w4 179655997493153602 308149066800898610 204837010 0))))))))
def a9 : List (Nat × Nat) := [(1256,927844885049483321),(785,1188499515627309570917984895135),(257,2314989860270637171),(1562,76169927595063161251274824)]
noncomputable def s10 := ReplayFast.carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s9,ReplayFast.get4 s9 0) p9).1 a9 = true := by
  simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : ReplayFast.Good4 f s9) : ReplayFast.Good4 f s10 := ReplayFast.splice4 h ok9

def p10 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 174312589947770985 36107616292345963 46515206797463686 310116835979233986) (.w4 36241692359598110 212426979870370 140105859779067906 52997218568838946)) (.seq (.w4 147429230063583938 308146773149947590 171914898842261858 150383282835755802) (.w4 308009476066054326 145174913406411026 313924178626548570 149256223347874351))) (.seq (.seq (.w4 301678913144557238 172901272320411834 63404177786603462 107457172106577546) (.w4 150383514662536982 142083894197948598 109147254583791426 172055563336228870)) (.seq (.w4 201326211895723330 133639456028170798 132649092298869695 280140004355544606) (.w4 147426562897943478 172620789603572182 294915533742740274 117589347707717374)))) (.seq (.seq (.seq (.w4 132787755205201438 134340519022363286 180497772347853806 142079977160642738) (.w4 257347300155920194 133631690610118270 135742675517116126 59751892251249598)) (.seq (.w4 353542417874946 297878090509255806 148972248771658434 301821132454826014) (.w4 97183733874795058 149260724513738558 172479046923263770 117589979201998570))) (.seq (.seq (.w4 107455007301242398 137435665733846806 142079977160642738 353447943020550) (.w4 44826507119494270 289290466520665874 201326203305526946 145180299440495150)) (.seq (.w4 301816090287743714 286616285664482138 149256154668534506 105768339282927382) (.w4 127159909290415862 52988422486558478 148979459868530678 201326203305526946))))) (.seq (.seq (.seq (.seq (.w4 134343521284858586 180497772347853806 308009475931574450 174307573495963922) (.w4 235814464437559682 289716866614332351 62003408596963002 63404177798008570)) (.seq (.w4 149399430270878402 134335755987525662 180497772347853806 137434493288648882) (.w4 249320959868343142 179660404088049550 145175995898208818 40180555101971170))) (.seq (.seq (.w4 174312469845972570 197529378397462914 128009299285053110 117589979201998578) (.w4 132787755205201438 215822173196321890 59747610299142294 63685661348531946)) (.seq (.w4 142079088102282250 147431321750409026 294918634647002030 172905584655930354) (.w4 71320372056094 297878090509255798 280322733902992218 135742675730899129)))) (.seq (.seq (.seq (.w4 227085549005250402 289430714415909650 280283262904113750 249320959832170538) (.w4 149399430320033678 172619075713835038 4158067486036786 112528622336675870)) (.seq (.w4 102810670185516574 63827730235459334 150382200511334162 142083894197948598) (.w4 174735171841364826 72191986835462 5278860606506102 235811805727752202))) (.seq (.seq (.w4 177232511871557906 30862306941668602 95354147357655958 280001281260850702) (.w4 172900117076708938 206822739367236406 63546856788004894 63967144920811274)) (.seq (.w4 180497772347853806 31178690330305242 149258250388963330 235814464544250254) (.seq (.w4 179655997493153602 301815879824908850 60729331306697562 230180717218960574) (.w4 179655997493157918 174307573495964210 40180555341570778 301820634295899738))))))) (.seq (.seq (.seq (.seq (.seq (.w4 186830890810646559 313924556426256946 201326203305526946 289290449519712814) (.w4 4399871079551834 141371561002865382 132649156753821458 126456496734407618)) (.seq (.w4 149257718035979986 62700447305633930 4158067486035706 63270501412311070) (.w4 63546856606205698 63967144920811274 180497772347853806 179655997493153602))) (.seq (.seq (.w4 174735171850019378 70774887224170 40462038644491382 148838984453658202) (.w4 134765355819933726 24705241386157730 105909003822632722 277608597921800546)) (.seq (.w4 145177030818078474 63546856606212834 63967144920811274 180497755167460202) (.w4 179655997493153602 288451062441124402 201326211895723106 289290449519712814)))) (.seq (.seq (.seq (.w4 16397740888101722 38492534162628363 146724374496087714 102812366914526646) (.w4 23296106683238150 183874763339662434 63967144920814442 4152161792760758)) (.seq (.w4 36108226155578698 14994686497980418 205129388515594162 145171219862589586) (.w4 63404177800241890 63685661348534006 288446075991823370 59747257967516206))) (.seq (.seq (.w4 174312207771963334 294920666317136602 296930006642791410 38493431812267405) (.w4 296889646687132146 47640741481349482 205129388515594162 171914937537728658)) (.seq (.w4 172760534894056222 145170846132670186 63546856770052834 63685661348529930) (.seq (.w4 150523333096576010 132790156319593458 6826174328283866 353048496635906) (.w4 40602780476572798 201326207600625078 289290449519712814 16397740888101722)))))) (.seq (.seq (.seq (.seq (.w4 72553218320007363 249602211369781954 170789441365155754 295342011180715670) (.w4 172479047138874498 95780860933639914 137435665733584654 142079977160642738)) (.seq (.w4 71689468321798 59744668031976566 55662177057572382 235811805727752202) (.w4 289290449283784978 145175265484546610 313924178626548570 72558684691464386))) (.seq (.seq (.w4 287463421824667642 353542435310242 52988164916970622 289290449381033202) (.w4 141377440841407082 63685661348529154 249601816224666470 313916288511971422)) (.seq (.w4 235814464399937566 314196651251795618 180497763757657358 179655997493153602) (.w4 174307715374981682 15698978635751810 33288691758080138 19778077672283322)))) (.seq (.seq (.seq (.w4 232713992071354478 249604865749488586 141375306167818274 132646184466973690) (.w4 44545096668873934 6830314431251938 289290449297932754 23293753019139542)) (.seq (.w4 40462030049968634 288447626497688694 107462652407519790 63827373803900446) (.w4 4153690848560910 137436468968625162 294924995525414854 172201716705988790))) (.seq (.seq (.w4 150382106014585634 193980844216492306 38352479851185730 39478272133374406) (.w4 492587696588186 40603995898707978 52149383423788158 172338309434902042)) (.seq (.w4 308008054438306066 62702646438071998 304210079189337627 634789761451426) (.seq (.w4 55522650700709894 301820634127468070 15694143646404294 102107389683925950) (.w4 70867830185332266 138419217592027290 301812452191178894 198546454))))))))
def a10 : List (Nat × Nat) := [(1306,145684970193044024439111842),(2188,1687667),(390,171521422872777055091898233405538004353053),(1514,12806838591815217439587742401924734769157444162439744317726750)]
noncomputable def s11 := ReplayFast.carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s10,ReplayFast.get4 s10 0) p10).1 a10 = true := by
  simp only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : ReplayFast.Good4 f s10) : ReplayFast.Good4 f s11 := ReplayFast.splice4 h ok10

def p11 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 99716498502391721 213191510085143634 113367240393823149 146162596927702806) (.w4 22733581995153322 201051570247373798 23293302047577078 40464091634008074)) (.seq (.w4 201329119751111798 133209405012647942 172338300825044506 181485052403191530) (.w4 134765355826089926 121953073199255230 99716498435277506 54993652750552146))) (.seq (.seq (.w4 179234377866740357 23293302178256466 172479051327013442 131669320016273794) (.w4 169949470069529007 41311939840250854 211121283990174 196541364969604454)) (.seq (.w4 40182084268786942 171912519426179074 297876157746975514 131664032911532418) (.w4 130676671368990386 95175405045615698 62842202854066210 142781014726608638)))) (.seq (.seq (.seq (.w4 146164873254606522 150383261231285266 180922235448664338 22768328439308850) (.w4 11476610035554789 35822168311006274 233844289888125578 201048971914712414)) (.seq (.w4 20478024001197046 48624808669675782 196541412213851486 201329033730786606) (.w4 19071125857961362 4996363383800286 172338305248727826 134760206269223718))) (.seq (.seq (.w4 133634284732747454 130676671368990090 15696213637139218 308009514580118214) (.w4 133780342504923522 213152164044015126 135742477907853638 55803627638162054)) (.seq (.w4 12033572802986538 211121265508526 196541437986145698 171774161176167726) (.seq (.w4 132789932818374930 134196916860423858 110974552674207478 143907043237891710) (.w4 169949728033281046 320390612555957655 172338309429790230 38355060952605058)))))) (.seq (.seq (.seq (.seq (.w4 291793776357871294 30192741889019202 171774565078470262 137434493425880810) (.w4 132232081154053142 217938432630261315 38360743112150802 15694143484006078)) (.seq (.w4 308009514580118214 55663216393789446 40462038650913890 40602780465823922) (.w4 201326207600625078 291790649844375826 45814603096460610 10914274302299766))) (.seq (.seq (.w4 142083584918098706 180922501728767810 91374148529496626 320538694374329174) (.w4 151790034929885435 135743371312435430 54119317569995066 152779608277059146)) (.seq (.w4 153478923446063358 10915210687612894 154886324100337946 156153000151290170) (.w4 157278934419050846 158686352253587842 92821121804603818 204707493751621842)))) (.seq (.seq (.seq (.w4 36666576314501622 159953024064226230 160798041646371274 162204896839799266) (.w4 163330831107559946 164034544320057898 165441953564267074 166849371398804074)) (.seq (.w4 19211197851964030 52565643034297958 211125606875286 163190157892452366) (.w4 40463267037774982 201330309457054954 35822168336703494 164177416527877806))) (.seq (.seq (.w4 200489835900900062 20337814800241654 97039011469656322 172197567760240634) (.w4 173042014165996326 150664087777644754 163470653893710806 165582575095190562)) (.seq (.w4 142083434629633062 132367720357370334 168256784938242702 169242449869476538) (.seq (.w4 62699309285051786 54958468194963074 308009514727182482 301813779586388683) (.w4 260686634131461142 133354390366128170 11472169130724966 56369506800047974))))))) (.seq (.seq (.seq (.seq (.seq (.w4 179793311980393182 39477237003255986 351858761729162 40181787766358018) (.w4 171916174351734362 297874993810838298 132790014431137478 62699309248482994)) (.seq (.w4 15696213637140098 180922501694423998 265184985303032370 95215819493148714) (.w4 63545898795735150 150382106022053642 132367801966076178 180927251977145022))) (.seq (.seq (.w4 305301706226999858 129558202016006786 288441579064465698 133072545973600602) (.w4 121953073199255230 130537063555598070 180927251977143834 169237858514444850)) (.seq (.w4 298857764057809243 133072545840432430 135715489518133810 288449628067661646) (.w4 129551093624807954 308009514570031490 130675516124630706 196511627676156350)))) (.seq (.seq (.seq (.w4 50745148311405822 211125604779130 39196590987345922 308008054438306066) (.w4 29766349411157750 149117367079863362 127159999580018382 63404190625892126)) (.seq (.w4 169237858602783754 134334411575201506 181486525576974514 132789932822433734) (.w4 180927251977145738 99716498435277506 146122375830244434 222719813492867914))) (.seq (.seq (.w4 301814466574359534 110974552675783702 320360505795879474 51730310736450310) (.w4 48204146739709222 4996354782855190 135749178088562026 230884443393692646)) (.seq (.w4 222719014559093770 150382106100174922 137434493272400146 134765355944449046) (.seq (.w4 130676671368990438 171354365819718346 44967141681077822 50737275732170330) (.w4 48203820317869618 70375187087378 39196590987215978 301820634236785354)))))) (.seq (.seq (.seq (.seq (.w4 133634357911424710 63653695002314486 299843553423853334 297875483401722846) (.w4 308009514574090182 299879369080906114 270004877889705561 301820634236388446)) (.seq (.w4 311487618977697478 180501882755550418 288449627952452458 133076385678298858) (.w4 149256145945563078 134202594851234178 280563509702992383 146156897550802678))) (.seq (.seq (.w4 102253462778350070 63544898079493594 134339440989767418 137434493425881266) (.w4 132372818642408470 106193793551141578 95775049938569870 106159762266723350)) (.seq (.w4 205552936514948058 133076385678297982 308009514574090182 106193007515902338) (.seq (.w4 62981973905968030 229194163119000230 107315790350194062 192321869053626126) (.w4 304210439903318790 775527259768382 216665515799674882 306178462747920266))))) (.seq (.seq (.seq (.w4 38352140283744330 181486525423488746 132789932822433734 134196916860423858) (.w4 97182622383935106 16256565043333134 54962265121951506 301820943482425490)) (.seq (.w4 258157082813990646 134053971682991678 51729988703166610 204282021325767974) (.w4 20337277929326058 4996354782855190 150525356144923630 172479051327016546))) (.seq (.seq (.w4 24844262070488774 295479741944104694 180922377327677202 226905530931683890) (.w4 142782732573286150 222721553002201918 49615472999859982 169237643677732922)) (.seq (.w4 16256565043339774 140107135611899666 150382105975653914 134760339268116754) (.seq (.w4 301816098704395954 62699309410882582 127727798551348763 189503919409139854) (.w4 8528844885738 0 0 0))))))))
def a11 : List (Nat × Nat) := [(1643,155351211067044650216185900),(2276,2256102852293253416563921198235382826710452568845801881632),(1308,42373300722650576774813560860037218351),(2180,156548666096656547586146384590123036811274),(1608,347119088189006014213494874160620808544285),(1396,794795590627792094346007003165),(2130,77078355895194458950606963),(86,794796195090701892313604685841),(390,5172477486565245330517237078433839),(1985,394206251150265295968969562561152455929883663899606546845609653650947467016386031395969171484)]
noncomputable def s12 := ReplayFast.carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s11,ReplayFast.get4 s11 0) p11).1 a11 = true := by
  simp only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : ReplayFast.Good4 f s11) : ReplayFast.Good4 f s12 := ReplayFast.splice4 h ok11

def p12 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 149255072197320453 137439247817315338 301820943482425286 174727823213371143) (.w4 99433773823888018 26674214627119178 132367707626999470 36101079194209674)) (.seq (.w4 97180913025745322 95773778587357330 150383514662274830 180922377178259730) (.w4 299955301069693490 40890723807072990 39196603835285522 141374868105007898))) (.seq (.seq (.w4 306218801133327382 266917754206883601 34700950021146454 179379083632247782) (.w4 129553451566436410 303087439235449590 172055563187069438 134197750082899654)) (.seq (.w4 137439183311143618 14989644301279506 308009514497281970 293373240045445506) (.w4 185387091136807586 124910351409423254 89722603476552874 268317943606216470)))) (.seq (.seq (.seq (.w4 88315366034966906 65658395752990930 49473369777578054 132927930172900526) (.w4 201328956389130538 46233508543398258 13863950467793054 82543170428667050)) (.seq (.w4 33429188740190266 303087439174504118 133072558882624274 133634284732747454) (.w4 62699309249006986 36103501660627158 308009514577756586 150524217852502402))) (.seq (.seq (.w4 304773173949604114 13300923442725226 39617605119705102 179371210993108062) (.w4 133072558843039926 297875088415067826 141371264500568006 42054535490376726)) (.seq (.w4 238203385498244697 13306175940272634 39617605119705102 172479051203413086) (.seq (.w4 297875088415067846 301820943482425286 149085486379762690 278312281042125630) (.w4 301816098704398642 62841210835375126 117169968828747438 146157189637413882)))))) (.seq (.seq (.seq (.seq (.w4 213995394787119098 114780722787721646 42015648628672270 141371908972285838) (.w4 172474550099576346 142083584933039850 149256145941237570 55002573279273346)) (.seq (.w4 63546783676045617 24000132555179786 279438326931588182 263677356074140466) (.w4 223146114723942474 120549344879119434 64109733552786586 180497763758049038))) (.seq (.seq (.w4 181349344184176362 134760339268113446 127863579549699774 308009514727182482) (.w4 213572345006430407 118715767505885814 63263423118904158 119982181422272018)) (.seq (.w4 146723188947362450 132223748658106510 24002272298731250 96761414978834490) (.w4 181485090870856394 117026943280287686 149253783724297778 36108565467570562)))) (.seq (.seq (.seq (.w4 103659307544969642 142078594147753382 301820943482425154 209772544419337823) (.w4 62981965409885338 114493449422966238 83395094477604630 134339196282407810)) (.seq (.w4 121953227864478754 308009514727182482 4998008371191191 149120412154798386) (.w4 121953085997516530 14995352320675986 301813221101470722 131809748429902870))) (.seq (.seq (.w4 273949586440130322 262973406613671206 118857144854580970 266492582505418266) (.w4 36099623384979394 148974202828426802 308009514727179802 175573334819643623)) (.seq (.w4 107459401109147070 62981973922876250 113226756198696718 137435691569455334) (.seq (.w4 54962535544720778 308009514727182482 126878291665852354 177543878724622154) (.w4 181485090979782886 148974533515481030 180927251977143834 126878291589177906))))))) (.seq (.seq (.seq (.seq (.seq (.w4 177543878724622154 149256442339331818 296367365808660866 123783979081473001) (.w4 102249064690814406 63544898049740250 134337388041538710 301816098718815266)) (.seq (.w4 27904985850778646 92394313855074306 135748134487135870 273949586440130210) (.w4 262973406613671206 63265128233897406 132513388527820182 134340742445995970))) (.seq (.seq (.w4 134760481038737682 148974533510892938 180927251977143834 223174929607107122) (.w4 14995352464335357 297874882256634882 308009514574090182 199044803774194050)) (.seq (.w4 75790296549629022 73255935174183626 277891679257564766 124484724466845830) (.w4 102108498866801638 127580463840560918 223706114066812450 223143602174889042)))) (.seq (.seq (.seq (.w4 54962535534628402 150382105992957322 142080033023926546 301820943482425154) (.w4 54997251769962230 118577907483352369 50745148299480778 59180116001490266)) (.seq (.w4 288450727344670334 104643830950991878 62981973865467182 127019450977289990) (.w4 134338027995467266 142078555663700146 110973405921742658 308013203991498674))) (.seq (.seq (.w4 140111078246619335 29629701712317110 75789441795428190 76777808261613450) (.w4 127580463876998914 142083584933039642 141374193727508290 214035935233381398)) (.seq (.w4 140108561514176821 51864713043842962 29774781458744574 119984118473102186) (.seq (.w4 126175013168549122 38359033809541058 39905887758123714 132513920916849274) (.w4 142080032978964202 62139709368766198 141374193727505946 264419956064588822)))))) (.seq (.seq (.seq (.seq (.w4 58337383342605953 44967210268301202 117169368729985030 134339209163247330) (.w4 62139709377418278 308009514727182474 251012219067078595 82546602205843450)) (.seq (.w4 67908739606454558 106611840808847394 63827567136017054 127580468135790334) (.w4 63546852318449186 24846697399258626 142083584933040266 134765355826089794))) (.seq (.seq (.w4 134619485806595774 110974552603690726 82548044420063794 72552101629069966) (.w4 127019974975227654 223143138257077190 150386074681543934 134760339268116754)) (.seq (.w4 110974552603692722 308013203991498674 208227636062494043 91696656297035030) (.seq (.w4 237780051901745718 269731829724024594 117029541866966314 230883236352560870) (.w4 64674302804955318 268036468681148690 193023404575493542 297875483515752286))))) (.seq (.seq (.seq (.w4 181346011208419302 137434493273576486 118615729155675158 48204138380727533) (.w4 58478232445452306 148972003714467450 75789441795427626 288443421605300346)) (.seq (.w4 177264757199406986 122378275017530674 172901272468131226 181486525423488746) (.w4 134619520171052998 110974552603690726 308013203991498674 50745148299451739))) (.seq (.seq (.w4 59180116001490266 44967210279306878 133072571768046890 135709742855692850) (.w4 288449627961231182 133071841485983018 67907515374046966 308013203991498674)) (.seq (.w4 57774291608179827 30189589527986382 184158575029457038 75507829442550914) (.seq (.w4 73255935177721962 71289046362558646 102107377939973922 150381461714700046) (.w4 64286183744676114 0 0 0))))))))
def a12 : List (Nat × Nat) := [(2175,794805262034119306355717406734),(147,10790504371171507408696142404337671),(2165,794792265417489173238434226205),(1431,10993699906952659288237418298302579),(1893,42540468468897033102894700638441013363),(2105,77380476912870936898666611),(390,77075920641225759482454063),(1520,9776752850924507971840939171258416),(1878,656106943892033288016563077556447798886430),(842,2596460427940488853148727024812062),(1308,42374010606980658957862450417172217886),(456,198707481945086772768300230429097188130391081338211706783085625374)]
noncomputable def s13 := ReplayFast.carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s12,ReplayFast.get4 s12 0) p12).1 a12 = true := by
  simp only [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : ReplayFast.Good4 f s12) : ReplayFast.Good4 f s13 := ReplayFast.splice4 h ok12

def p13 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 54959885558810401 180922355678776082 98412650745635202 115337122757150774) (.w4 184157896382417002 180501942769878922 65234744374790278 127580463876998914)) (.seq (.w4 178108722617323034 177545751180676502 297875483401723226 134760339268113446) (.w4 54962097462251198 180922355678776082 264412517187002754 94793628422577477))) (.seq (.seq (.w4 95916272777234530 181486525424666750 141374193727508146 95957182503261206) (.w4 143906094321045389 288445624923529662 215405329678012106 141374193760145094)) (.seq (.w4 308007564812030998 194118785561595490 107174524516896150 104360040982578966) (.w4 181344353453545478 132367801966072870 141373042692392474 216428283562628118)))) (.seq (.seq (.seq (.w4 7249743781757161 138416241110622070 301820943482425486 297875487738632610) (.w4 135750406693227059 71004427385243746 181485052250884234 129552897575817158)) (.seq (.w4 141373042860822710 71046458091574294 133076506082873229 143878255418086422) (.w4 133210551853064638 103518687072951390 306600602206540670 74945983264261418))) (.seq (.seq (.w4 298154299728011270 71004375786129534 129551093763082802 133076385678298858) (.w4 137434493317485602 54959885554093814 180922355678776082 117027316878614914)) (.seq (.w4 216427140933952050 179798285484103293 40885470880408090 57632003629187086) (.seq (.w4 45818700429461082 135745531642053466 171917720649926794 62139662277874466) (.w4 149114755587048986 76957432602498070 179798285482926601 70383814640770)))))) (.seq (.seq (.seq (.seq (.w4 140112942182893198 301820634236785430 306641202458595014 180498154656564993) (.w4 297875483478132874 180922355703418822 54967346070102578 264379286863679154)) (.seq (.w4 302383481242688859 5699870426595906 172478978341142670 24703537629433542) (.w4 4433241625502099 294920893671474322 172338300835668370 24701325558358290))) (.seq (.seq (.w4 301820943482425106 261006870005981587 108306725295299510 63404182035957526) (.w4 183171913479164938 134338028132699754 142080028837482674 180922355678777154)) (.seq (.w4 54967346075869570 221986272803753650 288443417499469582 24843785372768194) (.w4 64254731669017714 142083584933039850 133634297620533058 99714187742351090)))) (.seq (.seq (.seq (.w4 301817065090124882 37366607450841650 23855831318992290 131378469025153210) (.w4 255515492438708362 175574477143212986 150520743335106830 107174790858870370)) (.seq (.w4 63263448853186306 67632023299885182 16255671805218654 130536234565045894) (.w4 141373850140615178 134339213458215698 142080028837482674 301820943482425154))) (.seq (.seq (.w4 62139709368372982 50885755975075354 129553451665654350 295763819816489754) (.w4 180922377327677250 91093893323498034 142782406110808018 278312860902561402)) (.seq (.w4 113511315091037162 64109428576684890 62841240672470782 146157434455787274) (.seq (.w4 33848390422302714 306175584921390774 148971389771124622 132790409560920870) (.w4 130676435180523186 142083584920985814 36108376607364118 149082716397437354))))))) (.seq (.seq (.seq (.seq (.seq (.w4 197811017506299922 288445517787635430 146165225627518022 33848390330814458) (.w4 132367660224941750 295763819707041510 134202551747019778 180497746577266626)) (.seq (.w4 142078688807686322 38536098281493526 313783479500997741 54959885556188230) (.w4 304773246960771594 252418825151516730 149116778533423406 105627400053530314))) (.seq (.seq (.w4 135745665032197622 23996495554088954 118997010331405986 63967127694936438) (.w4 150382106022053642 137434493317488914 132367660380918806 14989644220139238)) (.seq (.w4 213994922434568714 195282603461550642 59039378513004010 150527997570778750) (.w4 36105696385893446 172334731733705226 308008054434632486 306000162438319862)))) (.seq (.seq (.seq (.w4 172479051216917934 238876060057931462 9359461780232882 308008054317454102) (.w4 150524213603929698 48209926684909842 9640945301658246 313782616212571774)) (.seq (.w4 201325683795894450 23574768682607114 36100649674801738 301816807420662550) (.w4 129552966454152902 297875487738500074 105489909628311491 265929675564584722))) (.seq (.seq (.w4 775845076992006 294502147535085186 23155373612535446 306043025202417378) (.w4 171911471260697730 110412620631446310 150522697438793862 67908073754796306)) (.seq (.w4 132365285182214066 308013203991498486 264660650116678219 140106181921937670) (.seq (.w4 132505378257833978 180922235485228778 67908073764757890 231168373774590514) (.w4 133351920672906078 172622915612385286 137434493273576242 67909207814378518)))))) (.seq (.seq (.seq (.seq (.w4 189929382187344434 180927251959974054 150524213651907122 4578110009090322) (.w4 205269584702671798 150381581945608178 129552227560918982 297875487738501538)) (.seq (.w4 141372879442873106 215724785093645334 134761717924040193 90145364717571138) (.w4 131382459115178630 215402817125161390 122519248771028038 150382106054825202))) (.seq (.seq (.w4 137434493317485602 179233230959873726 95640213775913966 76211280632941298) (.w4 127440130079919006 67908151042705182 110412874002270242 301817065009647750)) (.seq (.w4 103518179216171570 76211280733080450 201325679534737514 70383814378058) (.seq (.w4 23862526965909134 38501278695489698 141373850105481098 181349344169236418) (.w4 134760339268113446 54962531233500850 134624807428887574 188802766043256771))))) (.seq (.seq (.seq (.w4 242569241171658494 134337095974718334 105346204201849894 308009514727182474) (.w4 175573755609783023 63263457473138214 215406205710568354 134336975682738926)) (.seq (.w4 110412672173937698 301816090109873074 306562610044146710 141371908757325366) (.w4 213995467828167750 132367720506790070 308009514497282182 94649449705480578))) (.seq (.seq (.w4 126177229343100106 242709415978013614 300829952868685118 134898774579155082) (.w4 134761683585667878 114774726835899458 63404177800236342 180497780938050714)) (.seq (.w4 142078688807686322 61757783860122646 103375200715869361 198374899465655830) (.seq (.w4 261847936319167414 172478338300447998 110412672214961898 118997049051122814) (.w4 113506719300521502 150383514662799134 180922377178259730 96313906))))))))
def a13 : List (Nat × Nat) := [(681,751385840375014262630969211713165280043038),(652,614064203795465348730591911968),(2148,23928639510089004708673356543390121998),(361,23097669057389429300673092266800439324),(390,9408681713950618296367),(2178,1302351006734793484213097455623),(345,1307306696306690651969970192415),(1642,673507389389167932935204610096),(1723,5192886186003796091541765441347696),(273,633902377436992227078359113840),(1520,77075920708785252659109935),(438,631417429012601114332469551169),(734,633902377436992215531876384840)]
noncomputable def s14 := ReplayFast.carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s13,ReplayFast.get4 s13 0) p13).1 a13 = true := by
  simp only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : ReplayFast.Good4 f s13) : ReplayFast.Good4 f s14 := ReplayFast.splice4 h ok13

def p14 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 138383291433683833 78887341640852306 180784311216839926 63546281094878118) (.w4 62841210643744522 137439183392805898 308009514578419986 138383025027883394)) (.seq (.w4 176418717480461138 295763931446446110 180922377327677250 39870025997296178) (.w4 140105980240789526 107879354406995578 174875131865273934 241017426400056798))) (.seq (.seq (.w4 126175021834242626 134339209163248410 134618777136336630 63546856592706566) (.w4 297875483444709130 36101049238622018 213994505720893362 308009514497282182)) (.seq (.w4 39871249895989634 140105980240789526 172618599050446458 308009514727183154) (.w4 59890283575742194 140112027491173466 193306919611338374 288443065180818426)))) (.seq (.seq (.seq (.w4 134056033402164074 134339191982856898 63546281072594630 61717977984468746) (.w4 142083584920985814 103372443390379010 180919718604117954 241051872230711858)) (.seq (.w4 273104388314042253 14708650480045070 105485949546864646 171914581019528906) (.w4 108300866815202074 150383514662274830 61717724541296914 103372443390379010))) (.seq (.seq (.w4 180919718604117954 138387491911705138 273107274594453682 105487225152151034) (.w4 126596190690283210 240173856258461318 198376656098889110 133071394946357650)) (.seq (.w4 112522991465598710 180497763757657630 142078688807686322 180922583304963802) (.seq (.w4 27908537782968882 29063487696601090 146723055716996730 112100229242882038) (.w4 176277554721133942 122519338914616402 172758421632785066 132789932819551030)))))) (.seq (.seq (.seq (.seq (.w4 63546856600177730 297875483444709130 213993234519756610 141371908763226246) (.w4 240212919094678550 313779717267202225 774676846810798 171912038211584002)) (.seq (.w4 133076505957962530 238874058441695794 179798259778786014 13299969713046874) (.w4 301816803125695254 238868891757514438 13862932558715570 179375115101208594))) (.seq (.seq (.w4 133072558882624278 142083584920985814 9544175680295958 308571420808912613) (.w4 179793401947292454 146161836762136846 58339732666258170 288443065335619186)) (.seq (.w4 172901272382411542 45951548135116486 72153356240422 137439183286372342) (.w4 308009514578419986 201299210633027970 71595244719810 128427504485992438)))) (.seq (.seq (.seq (.w4 295760933661511242 62984065581256626 297875483444709114 213993234519756610) (.w4 308009514497282182 182753943528776066 77342557946054762 143908151460956174)) (.seq (.w4 58339732666257294 172622915654196850 308009514727183154 72586942436413170) (.w4 67633157286467337 265929675564584722 179797327821217938 211726893389486))) (.seq (.seq (.w4 72551959860674562 134339196278084374 112521913428414150 63404177752918062) (.w4 107454990120848374 150383514662536982 180922377178259730 24847522107302450)) (.seq (.w4 198371734142492851 108301596998441910 150383514662274830 180922377178259730) (.seq (.w4 135713741625958962 38354958013767678 138419780152263498 176984394759735798) (.w4 198375006836426794 95775900366212842 212306771118414 261846643375539842))))))) (.seq (.seq (.seq (.seq (.seq (.w4 61716431860604934 76352005194320886 63404177751739518 137439247817315338) (.w4 110417770340618182 129696550213755442 202736344413048826 199921744929036954)) (.seq (.w4 179093923641496454 212353925583862 58621641403465742 72551268370810510) (.w4 261846643331113138 240171567095160838 112521952060180186 62841227787044950))) (.seq (.seq (.w4 171917372691908362 133076385678299938 110412577684656070 301817065009647750) (.w4 127164392245666354 241859308730517262 297875483401720842 308009514574090182)) (.seq (.w4 304030043762008450 41735724200303334 188800721460729934 117171434572808334) (.w4 264518486843526882 112521952078268522 134339196277820890 134760481038732998)))) (.seq (.seq (.seq (.w4 129552846027426882 61715461242949814 308009514727182482 126878639565414406) (.w4 108447630222625790 177264757294173054 142080033023921898 180927251977146178)) (.seq (.w4 307901895550509618 199644156794180621 63263551978542386 264523589167680438) (.w4 103655705146889234 251436918352579842 24849446030740322 246644683936433222))) (.seq (.seq (.w4 134336975676968546 137434493425881266 128004115184291574 149255828041175174) (.w4 308009514727184322 105486739982027539 245100243828805322 220189317662448394)) (.seq (.w4 137434493313289090 148834448867789890 62983451391369602 63264625838591506) (.seq (.w4 243590807675407898 243551633336374637 127158251376020622 181344353409633818) (.w4 134760339268113446 121953575707020354 308009514727182482 48491402912504587)))))) (.seq (.seq (.seq (.seq (.w4 211116978536834 99440160207209250 24844257659919114 179369944226800122) (.w4 171914795683612006 213995412096488218 40186696999960718 137439183319531522)) (.seq (.w4 99716824828022726 132365285269771286 48669197433638646 256637629688778825) (.w4 146159874083982850 132507298300104222 226944601003460366 180503209813280522))) (.seq (.seq (.w4 40186696999961958 36101354049045594 121952076775891158 110415090251533878) (.w4 134337972103090310 137434493425881266 134765355944449046 493789220015806)) (.seq (.w4 2886005708102782 77620867454406494 24844644319955094 99998029411718642) (.w4 275359821766791306 110412466112765202 131663972781985926 62981703361037294)))) (.seq (.seq (.seq (.w4 63546856589035258 63827730380687114 113510322887788306 150383514662799134) (.w4 149256442298310930 134343332339589506 270999033042542598 133916112058783738)) (.seq (.w4 226945898097871594 301816098868237078 63546783767794710 77371192553703178) (.w4 71320377040769 35399530659251290 265223325255246715 29212780680381326))) (.seq (.seq (.w4 175290901950042254 54962488345826322 219059818386623322 181342197277985774) (.w4 63967144920814630 137439247817315338 24844266380005318 301820943482425230)) (.seq (.w4 149112260415752343 261564395356098230 196969143832611866 130684093179824278) (.seq (.w4 134760206128450338 147423599359102654 63546783574591002 63827730380687114) (.w4 113510322887788306 134338487507552030 62983146566918150 100315234165917434))))))))
def a14 : List (Nat × Nat) := [(1712,794796195459645772741652906031),(515,24106964325295225897659991201225355729866256886862977289527361),(2187,90725003628219793258201945798519783539),(390,1148520717034725423),(1404,42373970084267129874551374120168726575),(712,7040478946277164543109061417107859043274326339181812852902657393655406596)]
noncomputable def s15 := ReplayFast.carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s14,ReplayFast.get4 s14 0) p14).1 a14 = true := by
  simp only [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : ReplayFast.Good4 f s14) : ReplayFast.Good4 f s15 := ReplayFast.splice4 h ok14

def p15 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 142078688807684897 24849377538937878 115621255214892790 181485090943473414) (.w4 180927251977146310 109007886025990706 98307495885476882 304635345319170042)) (.seq (.w4 99998300046557610 173042018358594338 54962488213966534 102247720232095194) (.w4 107459757534414590 181486525358868246 180497780938050714 142078688807686322))) (.seq (.seq (.w4 308009514727182482 53278370394377962 492583393624726 2894114606350478) (.w4 131804723157737678 230605781596438974 109005228611276686 251858220331112542)) (.seq (.w4 100280006795140826 133076098009601522 118997353944125534 62983146391799566) (.w4 63827730380687098 113510322887788306 150383514662799134 149256442298310930)))) (.seq (.seq (.seq (.w4 134343332339589506 130394234324817395 40183845140234242 108722851630615730) (.w4 198374899535645770 197671134759816898 173042018460832538 108299174611452910)) (.seq (.w4 219059835567017150 181342197277985774 63967144920814630 137439247817315338) (.w4 180927251977146310 100246309561508402 196966661314777962 197669378064325338))) (.seq (.seq (.w4 142083584933039850 180927251977146178 295769127345824306 142078555663704566) (.w4 301820943482425154 19641634127578094 98309450044874966 211886991083114166)) (.seq (.w4 24849501936618522 134058043372408970 54962488306508050 63404177782672858) (.seq (.w4 63685661348534354 181485185438650310 149254058523167898 288445582099030402) (.w4 72735496746636138 52149830315352253 132507345455227374 305897206681770082)))))) (.seq (.seq (.seq (.seq (.w4 270149725762945730 148833271995239938 176986194367551890 147426631643501418) (.w4 63546856611579418 63827730380687114 113510322887788306 150383514662799134)) (.seq (.w4 149256442298310930 134343332339589506 270999032926148082 143913408413374458) (.w4 297876140530010858 24849566399144322 32027019516223983 305613816182145582))) (.seq (.seq (.w4 132935893031391118 180927251977143278 204254607629296178 40184042586443414) (.w4 288447626442509170 172479038305149422 149253186709037330 301817065090782126)) (.seq (.w4 103134794297315050 127868252463635445 63404177800236506 63685661348534354) (.w4 64109390005998626 297875483444709146 301816098723139394 251889019617088534)))) (.seq (.seq (.seq (.w4 103094752251025585 177262442378367114 107459757659981842 114775302351948954) (.w4 62981982456057306 62841240672601870 150382106022053642 142080033023926546)) (.seq (.w4 54962488306503490 308009514727182482 175573334777042419 115479251788303342) (.w4 266910568723190630 305614950026518534 181344314762529650 180927251977146178))) (.seq (.seq (.w4 103658561118211814 32027018245284402 251435504354427886 148833800413583026) (.w4 102248957228944242 114773343851710222 258045674753820438 176980554927377622)) (.seq (.w4 181485580531864358 149256218960007110 197670396147208186 180919718602809618) (.seq (.w4 218885126183002674 113229200094596106 142080033023921898 180927251977146178) (.w4 231168687461737010 109285659810007102 230744904052444774 129552923315867410))))))) (.seq (.seq (.seq (.seq (.seq (.w4 297875487738501538 301820943482425338 267897092832397375 188660533794377046) (.w4 231164483733886798 5420659084433386 211121264985210 27374298357498650)) (.seq (.w4 126174209948061770 76353968192163342 75086518896495514 110412466077894414) (.w4 150382106015109934 137434493317485602 180927251977146102 150524222193869362))) (.seq (.seq (.w4 200626805580210450 140107290043029406 268042949961123582 182893659826888710) (.w4 142078594137131902 131663972783558466 305615847706657774 147431609534582966)) (.seq (.w4 301820943482422810 127159389553101174 177545764071967531 209773098411789767) (.w4 140107169807930286 181485090904285686 180927251977146310 205691980746695218)))) (.seq (.seq (.seq (.w4 266914498660076778 134337001482428422 134760339268112070 148833989321101458) (.w4 305612214121336334 35401510880350390 132789838256345182 104084583482987542)) (.seq (.w4 266914923886971691 103236799702830314 142078555511393986 301820943482425154) (.w4 70520333373158 135747541678890146 230463759739981462 179236237438292758))) (.seq (.seq (.w4 180922433162252470 88348716657877554 496723710254241 13021020151810218) (.w4 187396280161209990 88318535839717158 305897206641658602 300408526330339334)) (.seq (.w4 104078441511850126 181485090859845718 230884404585238470 62702942833284074) (.seq (.w4 24843312876163206 197674892833530350 131661597678437358 301820943482425022) (.w4 98308462272875307 174875132101857166 63546431473390510 103094073681972010)))))) (.seq (.seq (.seq (.seq (.w4 142080033023921898 131663972783558466 305615847706657774 147431609534582966) (.w4 301820943482422810 126883024539845314 219623545771985262 207385856875106266)) (.seq (.w4 127721282966196366 305895982639288206 137435695864419674 305615847706660598) (.w4 775772134510310 40327434488316582 134061470669144070 150524213460011890))) (.seq (.seq (.w4 147423599359104498 308009514578413082 230706980715569426 64952354604647686) (.w4 30896154455379606 218925609291678570 244959360346428346 204423141074734206)) (.seq (.w4 132929609464483382 31315321672373850 23433515513348114 183034706500067530) (.seq (.w4 173042018396212962 131664256294915818 179233145076909038 197670396147208186) (.w4 180919718602809618 103126152935186994 73398876100956081 180922102453438490))))) (.seq (.seq (.seq (.w4 297875487738503730 108447570027776039 73401066351038350 103515800839987206) (.w4 134339183482311598 134760339268113446 149253783722853358 197675202099487106)) (.seq (.w4 108019834155633814 108476565329217278 108441810445735693 150381152487016190) (.w4 143908636784136134 297876926525809134 308009514497282142 71220317495682))) (.seq (.seq (.w4 230743589666620170 105486151410326758 179375209732050634 308009514577761262) (.w4 173465075903996290 200594050118785002 260297388636443450 297875487776640430)) (.seq (.w4 180922355638669306 146690368075276674 62417954545278438 493790420212862) (.seq (.w4 135748349382688922 140108222083435446 308007362948568086 146719684187033007) (.w4 4997085178036226 269167501092263842 123254615852259142 0))))))))
def a15 : List (Nat × Nat) := [(549,1257892764699541329054171889779),(2173,2555868370424879530157063694311453),(1789,77077913403037312072253555),(1404,9408461042517887426607),(2171,4243043903367723458567),(1452,1351984065924585312399125348467),(527,702411266084041789618781302029991530594348),(881,153543024963571804525789308),(627,39097722489847307524136482590117496761213159596076),(521,66194407740627371761844283),(732,77078244930979047959699503),(1564,190078476994416636760798160942704548052257794510080121025660698653),(875,166246379950416676101675220687743377362917149186721897400043572857452605672944349261549164690463315217869561198198791)]
noncomputable def s16 := ReplayFast.carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s15,ReplayFast.get4 s15 0) p15).1 a15 = true := by
  simp only [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : ReplayFast.Good4 f s15) : ReplayFast.Good4 f s16 := ReplayFast.splice4 h ok15

def p16 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 228912516369420345 148834208333240434 140105151342649810 134760206152962862) (.w4 179516136205124590 197670396147208186 24841844016750866 112240739244772770)) (.seq (.w4 127158650846121422 102253458428987150 121814028055021310 103093923351826242) (.w4 134339454096707730 220228384608949282 284501290413917565 212302423721362))) (.seq (.seq (.w4 22876076024594434 200623984864858074 133350683666486518 237642234990891910) (.w4 171914825669610218 142080032978964202 179233144970874526 150528070451532782)) (.seq (.w4 308009514583400722 98349122546901378 30758195810863209 211125589049502) (.w4 141379820063621794 183316181484638342 32167851484319458 172899004609665138)))) (.seq (.seq (.seq (.w4 131664032911528758 179230868742538222 24849257177092278 124344163243330978) (.w4 251433413553621114 187822358034058074 121671894580661638 180927251977145202)) (.seq (.w4 308009531794853610 78039167202659051 31881183862135266 30757324008661422) (.w4 55803829331887194 31314277995185594 211121265639426 13440848910287226))) (.seq (.seq (.w4 141374786461958514 65942005331727566 62699923589238670 173042018460701458) (.w4 179234665571353582 297875487856201722 301820943482425438 30725293182747330)) (.seq (.w4 32165703945879842 8096681349290726 41729616672130342 774071453812894) (.seq (.w4 5422707596394502 236087289192186018 133211251932730646 148837236377587334) (.w4 208086138395632118 98310553842159018 288443404451777654 122797176059141570)))))) (.seq (.seq (.seq (.seq (.w4 171911600183774594 173042018460832538 181486525423488746 131664032915591110) (.w4 149253783722853358 129558257735508354 179516136205130146 103134485074743478)) (.seq (.w4 180927252118446445 195282277288485426 172479051188602346 180922377174196498) (.w4 301147058931311154 301815686289102101 207626728415761430 113085842686810194))) (.seq (.seq (.w4 118856431779907326 181349344184176362 180922235448661030 201292794109698610) (.w4 70521252941218 297875036623020398 35404878025793922 110693215215324587)) (.seq (.w4 118715071521033086 123076993101928210 127863549651652742 143907228045610238) (.w4 230884443281367534 134765235537516018 308009514497282142 288586679306527106)))) (.seq (.seq (.seq (.w4 30893062079841098 313774253940081774 134619460074672946 308009514583393174) (.w4 242567633581744514 29627137665469506 104218221163646814 102106969878890446)) (.seq (.w4 119278644307887878 35401820028472626 67487592177669618 65658584623418298) (.w4 297875487856201722 308009514497282142 103658568804835714 85079262894823382))) (.seq (.seq (.w4 181490081672531690 308009514574090182 91802184809783682 69033849136547626) (.w4 130399439855749058 31737246398090902 128291796404076566 65660379962609226)) (.seq (.w4 129973130031335902 134616487957304114 143908628250297238 147431609490678254) (.seq (.w4 301820943482422810 170930900194331103 58482570619458834 301107858488362102) (.w4 179231903818777278 297876170632138934 32303361746734838 180919718602806770))))))) (.seq (.seq (.seq (.seq (.seq (.w4 148797423190352434 201329033971047698 32308343913252478 180919718602806770) (.w4 11161871885345330 283665214741089894 29770203104743482 56789305318376510)) (.seq (.w4 46515528755512922 172760534893535650 180922591921381650 12596205204873778) (.w4 12635298008334358 249043848433962025 12604807927632742 128710444032266374))) (.seq (.seq (.w4 250307526582669050 135745664861410806 143908104103199414 19636859079696586) (.w4 30756628208225942 31174601408316270 109994771728106134 108300999932185910)) (.seq (.w4 63404177761175494 172338300876428298 134339213458477862 142078555663700146) (.w4 35399496388775746 147428551363858162 301816090109871642 150486273056379926)))) (.seq (.seq (.seq (.w4 115198026006339998 142083584918097126 301820943482425154 270958396190688238) (.w4 204289464451793514 143904814153539998 133076506074747670 24032006607803414)) (.seq (.w4 148833263435715901 172616305718923002 112525383764087602 115339781323949838) (.w4 133915265934230186 54962488365089686 301817065090781322 181485090863256502))) (.seq (.seq (.w4 128710271089484338 91835126214858047 130821334572926694 64956400397521998) (.w4 67486849100482478 131382424793321434 30892817167352502 58476428588163438)) (.seq (.w4 65375997278226038 113228779081893830 177264628402819254 23999261569258974) (.seq (.w4 177544428329836550 172900550776392158 181490081657590582 35399590880546758) (.w4 54962488365089686 88920119112700950 172060927792979181 774350414355138)))))) (.seq (.seq (.seq (.seq (.w4 306354435971424982 239753477629090317 134339265000051574 105486117052157894) (.w4 301820943482425478 180497888471063199 297875483441437350 105486117052157894)) (.seq (.w4 301820943482425478 190914206244708775 142083584933042154 301820943482425154) (.w4 122940967350734055 63263440286977562 116181955761476974 181344353515538302))) (.seq (.seq (.w4 180922235448661030 308007212446458242 109143981927336743 134336997376596350) (.w4 137434493425881266 308009514584705974 264624728074822018 269585646159465942)) (.seq (.w4 300410149769383994 66360790338310286 130675206888426422 134339183363169518) (.seq (.w4 9644510252438562 38633628119142238 305615847792119486 131665390272319202) (.w4 23860950780809158 130402373534155458 31737242359763078 173040850361319446))))) (.seq (.seq (.seq (.w4 88877616020525874 147423599420572566 301820943482422810 172616262625959151) (.w4 308009514727183150 177684787989743183 112806858675131314 107600774360408486)) (.seq (.w4 277043397295279682 242285730404175554 40604068956145242 492600536794274) (.w4 59041182453399554 141374949769807486 273106917990793498 30760489340574958))) (.seq (.seq (.w4 23855972920271050 132223104507384806 38915094773432342 62001123827587778) (.w4 134616393389638338 54962488213968370 172056825976917662 173042018460963622)) (.seq (.w4 181485052403191530 301820943482425286 297734633096580798 67768319794286430) (.seq (.w4 37651420839084822 131801446005539898 172761939238916058 308009514727183158) (.w4 105491673741758182 272467846 0 0))))))))
def a16 : List (Nat × Nat) := [(2138,1139543212849635443),(2139,10425470531927608177586877164281870),(872,5517171973684764873916620380160008),(210,39097800539734407189768278788848656423118260404249),(1433,10993501812365348108586365079347315),(1359,145080507278724312990392528),(1703,77380661254168550344384608),(2153,633902377806003670296373911648),(825,39549036084577371258917726943068446730),(403,13873068506513633247320),(390,140195450593327),(1553,83234123248487087931150630470599582833073410350754789628480523911399399915528),(2078,2854801676432688132440398894090978536664596510)]
noncomputable def s17 := ReplayFast.carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s16,ReplayFast.get4 s16 0) p16).1 a16 = true := by
  simp only [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : ReplayFast.Good4 f s16) : ReplayFast.Good4 f s17 := ReplayFast.splice4 h ok16

def p17 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 146722974378823601 28929025176833886 131238285599638354 294640604154107274) (.w4 133353986614172162 147423543532394990 274232461564511866 51870073329098578)) (.seq (.w4 201330464100259394 19071495239303974 5559382084224362 9218823068385674) (.w4 70383831154862 53270777872711698 171779340914591226 172338309543826198))) (.seq (.seq (.w4 133076385699271466 301820943482425374 53446953260486386 180501186883819665) (.w4 63826377361787806 239749741049612038 150382105927423974 137434493317357842)) (.seq (.w4 133633825329714198 27344827626097730 74846273610282 191477044659292734) (.w4 104928600338531778 103517896788350954 180501186927593358 102389793493552510)))) (.seq (.seq (.seq (.w4 63263448843093762 172336484127411334 150382106015109934 137434493317357842) (.w4 110412663505749730 301817065093664006 112699656282907186 58337383342605953)) (.seq (.w4 104928600152677646 172617946218303182 133634353616458546 27482412345657058) (.w4 179515143900693274 132225685888373738 191477044480118966 175995938161236498))) (.seq (.seq (.w4 112662315948774262 172760526247890054 142083584918098742 53411768888397634) (.w4 134759725058297582 145174002941497106 301820943482422810 294774692987833455)) (.seq (.w4 141371844568752854 130817885647867790 137434493425880174 135742095702953714) (.seq (.w4 54962419561732070 112001067202974742 47367019146315385 201326211895723658) (.w4 135744724207339018 172619780165539814 54962419738940210 134624618456093718)))))) (.seq (.seq (.seq (.seq (.w4 111995938782908118 47367019146315385 201326211895723658 297876170632139546) (.w4 239853310985183618 303082456947169998 130815957353431510 29906937473204762)) (.seq (.w4 194012376678338194 8238630076749378 19493716248692002 70383777154186) (.w4 58337473537181330 132927938742783762 133209701373773122 172338309543695122))) (.seq (.seq (.w4 297874993811362602 137434493317484230 133634353380790302 308009514575005410) (.w4 55944853508039042 33856130027947662 239894417052074706 181485090904285606)) (.seq (.w4 54962419589517254 134197273499341846 78611286880618210 109150853817860307) (.w4 134336331381284870 137434493425881266 308009514497282078 193974775271072130)))) (.seq (.seq (.seq (.w4 212276659028818 172193762489337358 301820634237309730 775273823276734) (.w4 134617299576627926 51581992641003951 51870373775867918 134620684139692462)) (.seq (.w4 179757419842309862 634566390781566 261708813564706818 301816803125560770) (.w4 25827221333151430 5283838586166127 40462030049969290 15840507442562166))) (.seq (.seq (.w4 140107500531286750 111960896092963246 133076385698747158 110412663505751766) (.w4 301817065093664006 111995968841130546 103232878393628649 67767130244587890)) (.seq (.w4 180922235448659690 308012795898831234 33988432223700835 193873077958017118) (.seq (.w4 172901272350818754 352004837015658 493987818570878 169945982721655938) (.w4 40180555111011318 172337115660097114 308009514572518166 33995341539025282))))))) (.seq (.seq (.seq (.seq (.seq (.w4 112099799748513678 301816820306087014 111714459740345366 63129956966536201) (.w4 107597218008860422 66502605767901414 52002512818734730 47361366767374046)) (.seq (.w4 150382106122589786 180922235448664338 61998941973062194 58340922517654439) (.w4 40886029226284022 56083891257278482 45255089225401898 172338300920070878))) (.seq (.seq (.w4 133076505958355754 61998972043596822 170925904263349698 172623138784087950) (.w4 51863656517407538 110410189652565262 301817065093664006 134478782605894194)) (.seq (.w4 303085549412979451 142080032980142266 133639455919247170 241407299033828278) (.w4 142080032980148646 7433113354966038 141371028278418033 130817902827999070)))) (.seq (.seq (.seq (.w4 179097853636583810 63546165206221859 234822434383664018 140105305683465226) (.w4 188377903539231394 179798259778782754 48204292759290090 492600548983946)) (.seq (.w4 58478228205535234 261703427721728762 111959874008581570 171916084158858734) (.w4 150382106014454554 137434493272400146 54962419570773750 110412637967291414))) (.seq (.seq (.w4 53446953261015602 270429714767745117 280702855539132174 297875483401720842) (.w4 67768680626327494 301817065009647646 54683971624477234 240731780974707778)) (.seq (.w4 138419634311463770 7392710384224422 169949684929732394 179798259778786274) (.seq (.w4 40885711436580442 211361796129902 58617187522379794 46945528050550418) (.w4 239891324573261650 172479051327148822 133072571768181546 54962419585191670)))))) (.seq (.seq (.seq (.seq (.w4 149113260970020594 132935768477468142 239931632907912642 56515625671138757) (.w4 294356483454730990 171770755509592222 172619793110602518 25407667327144750)) (.seq (.w4 301820943482425338 302661193733546159 179797327826722990 53270842340083290) (.w4 22307718722684042 633325156368978 58617187522379790 313776014902101650))) (.seq (.seq (.w4 143904857116450786 134619468663952150 180922591856365286 287211612337676850) (.w4 225398335474436213 147426833437099922 140113393221829026 189791544834723430)) (.seq (.w4 131523239515852830 301820943482425106 302664070300144350 70392416110142) (.seq (.w4 308008054161866914 225393735581343919 149113260980773210 135750290484953822) (.w4 54967200046978070 302664070364368630 41165726133192178 239891191671755766))))) (.seq (.seq (.seq (.w4 301816803125567458 54962101802438342 53419276469604054 230743069973977763) (.w4 268177017131046162 169941305323097718 57634031021002514 40884354188772638)) (.seq (.w4 70379482058746 40463267124938182 239893192896480374 171916084091356654) (.w4 117308757713163042 301817065009647646 62039447631367894 288450375175708061))) (.seq (.seq (.w4 180922235448659690 291434815025127986 68049756268992489 261849611298473726) (.w4 150380667311296194 117308890712056082 301816090098994242 180751013510714390)) (.seq (.w4 62983150738283250 245097520786114310 180497905658304490 142083584933043474) (.seq (.w4 105345379545059138 308009514727182474 130823636750605587 25268170927181414) (.w4 142079083792371474 352004950658882 229653866431448190 0))))))))
def a17 : List (Nat × Nat) := [(1529,633902377437122840264585650291),(336,4722929496052233666636),(472,4827797861377908756305868588212300),(57,25258252903846760657817214388625866796),(1994,3189353688792185123252092950730105749667815431),(2040,41209556755782893222369820725016535086),(2091,347129224830349867914907403411839548661767),(440,77380661308192502406062145),(2070,77380661308219994089087088),(1860,77380661308235937141907568),(1631,133710102264196149511276585408093624596638827182402578417847427076)]
noncomputable def s18 := ReplayFast.carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s17,ReplayFast.get4 s17 0) p17).1 a17 = true := by
  simp only [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : ReplayFast.Good4 f s17) : ReplayFast.Good4 f s18 := ReplayFast.splice4 h ok17

def p18 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 71616646026229 297874950888162422 301816803252309702 65802916056765206) (.w4 45535584910119946 201326211895723282 291401361487630018 134335824706997170)) (.seq (.w4 142078555663700146 180919718600707906 308007362791940482 230743069973972707) (.w4 268177017131046162 169941305323097718 57634031021002514 40884354188772638))) (.seq (.seq (.w4 70379482058746 40463267124938182 171776248532501622 301820634236785430) (.w4 133639644897808070 53559850893607019 179793397652194862 172338300920078510)) (.seq (.w4 134896996672671430 128427388492254274 301813435830964362 54962067561059350) (.w4 124630292896386806 140111889934649742 274798555413024438 134620684139961914)))) (.seq (.seq (.seq (.w4 287183827994218178 117308066071642218 61998791506857538 54962419587026646) (.w4 272301066439693334 69879120112327261 302236155225641054 67769114413830030)) (.seq (.w4 308009514581297578 234687128856273282 180922377219280618 67768470169395586) (.w4 277013724673936310 56648009450980882 141377994708818618 130817902827999070))) (.seq (.seq (.w4 87047174043802126 179093640238144230 179798259778787118 46232516216948314) (.w4 40885711411676350 633325178913146 59181902707359758 171919150694729358)) (.seq (.w4 172619793110733594 149115421338047278 134896996672671426 128427388492254274) (.seq (.w4 301813435830964362 54962067561059350 142751307526508278 179799479605337898) (.w4 70796131501402 282117871092301846 65656063525323718 3738307596328506)))))) (.seq (.seq (.seq (.seq (.w4 128708352397349006 133633614652968698 172901263792214806 145174299219267270) (.w4 308013203991496218 81704340824362738 146720753695525086 38780898279098762)) (.seq (.w4 64396259475525726 15696454162384254 142782573572201654 25412095466868498) (.w4 169948619840491226 179801377941558618 55803962511656030 40885866015950266))) (.seq (.seq (.w4 492600536793666 59041182453399554 44974765126780542 171916084158596546) (.w4 172901272382542626 132789932818374930 134617084931804422 148831313546249958)) (.seq (.w4 301820943482423010 267473600389611631 85922167287383810 142083584933038478) (.w4 301820943482425154 63405943024164275 82263576815148770 142083584933039850)))) (.seq (.seq (.seq (.w4 301820943482425154 302234724979214631 141380382970675222 147426567152141206) (.w4 134618987692624258 131521074939758310 148973146190580142 180919718600704110)) (.seq (.w4 200030546171077170 130820797632158814 202171405891475046 63122891781248010) (.w4 267473527265756958 242141475167865242 129973138621270310 181490081672531690))) (.seq (.seq (.w4 61998916050161606 148972308744047022 308009514727178350 147431888793934563) (.w4 199504776508669954 177262910457056462 134340484874573414 46517848206675654)) (.seq (.w4 3874827233857178 148837283553411534 114634135350871778 82263138775404130) (.seq (.w4 150524213488062494 137434746610324490 301820943482425286 775865626763538) (.w4 205973589853282282 180927251958925138 297875487586722354 73256072704853655))))))) (.seq (.seq (.seq (.seq (.seq (.w4 177262910426909902 214703781079881254 180497905509009046 85079262775806706) (.w4 181490081672531690 134619460041510854 148972308744047022 242142991253307502)) (.seq (.w4 308009514503835782 304630606845288834 147426567152148878 82266531809659266) (.w4 297874847761631118 148831790273072838 145173380093249250 301811662028342810))) (.seq (.seq (.w4 63264127675077654 190075200617548146 71616599626462 237213060299686050) (.w4 249743172094862038 180497763757657278 63264127498918614 242142991253309810)) (.seq (.w4 172619788815371930 297875483401720626 145174913406406342 46515636254869018) (.w4 3874827210395782 242183432791859586 275532874466270869 265083107349434441)))) (.seq (.seq (.seq (.w4 117309977367349634 308013203991498782 250029006570555763 250165199925481110) (.w4 86204900741684962 134339440989767438 137434493425881266 134624983242179374)) (.seq (.w4 180922471621527430 141343258340041266 173885666079219770 180927251960498486) (.w4 27377918185153074 245378424509894330 88033367154168622 301820943482425374))) (.seq (.seq (.w4 116604632141301995 104219913379318926 142077035238198166 105627065147003926) (.w4 288274420049584690 295059878933891822 147431467738009214 203442595947287298)) (.seq (.w4 141374880843371758 251289948939818986 98590169083874210 62981982501931678) (.seq (.w4 86063596287362822 88038933540964586 275497776014625722 200486021961292518) (.w4 42715376219002450 22307765969028234 9640945317904978 774058333896722)))))) (.seq (.seq (.seq (.seq (.w4 313776014902101650 143905115038352846 46513858151783138 172197567760371394) (.w4 142078555546915618 54962419570773694 61999405606309618 62179996325188630)) (.seq (.w4 110975823876792125 9077974033567442 353641432421954 180919933352477822) (.w4 40889727346217958 62141745097015298 172342454150963474 177223801556902274))) (.seq (.seq (.w4 63267773920775570 210479964121402390 297875483401718702 180922235448661030) (.w4 103233024488186242 25833473542955570 266772455498387218 145174780255209302)) (.seq (.w4 287460595874334234 201326211895723658 61999405825853158 3879491773994006) (.seq (.w4 141371793011283807 107882365215247994 63544923860966650 63686855350750610) (.w4 180501882755548938 287460595609311070 70379510630026 174730928327427198))))) (.seq (.seq (.seq (.w4 148831790432458330 150382106014189282 137434493317357842 62039258836833302) (.w4 147426528433996645 107882047356866170 102952790701704054 196966506557410378)) (.seq (.w4 174872907061335558 172060382237365094 117309977367483174 114774726782291998) (.w4 107459757534938894 181486525358868246 180497780938050714 142078688807686322))) (.seq (.seq (.w4 180927251895881874 227051332030505522 178106330407968070 123642382634520110) (.w4 132505322422606130 95773538145733894 63404177800236506 63827730380688738)) (.seq (.w4 113510322887788306 61999418492913438 180782670588219114 62841210643747750) (.seq (.w4 137439247817315338 308009514727182278 38319100341456578 141374949562850810) (.w4 100501382 0 0 0))))))))
def a18 : List (Nat × Nat) := [(1667,5172571583610528319212846134157427),(585,8892118868582026322035),(1957,100345455150924148907548689),(604,585337183861447156595728029745095880523798),(570,71452292917175396480777486307462266902),(747,631416522982485838594850250867),(440,140196122091585),(1531,1148493778999935041),(772,631420452618422228364466561069),(766,5715320052802273244482474730266566623763534935943521013776263491875176496)]
noncomputable def s19 := ReplayFast.carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s18,ReplayFast.get4 s18 0) p18).1 a18 = true := by
  simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : ReplayFast.Good4 f s18) : ReplayFast.Good4 f s19 := ReplayFast.splice4 h ok18

def p19 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 85498932624952313 263678399820927034 134900647169298574 242002653346208054) (.w4 268600535421880634 134760206151913138 127159243534569150 278031454492495202)) (.seq (.w4 251432924036535174 62983146533490370 143907399821756154 54962419570776130) (.w4 172475726921403582 63685661348534354 64109390005998626 297875483444709146))) (.seq (.seq (.w4 61999418565660482 301820943482425066 302655992380692635 35545478178866286) (.w4 132795219923108266 91979685222253266 263674298000934822 181486525424671030)) (.seq (.w4 145175033596677382 100144122781832214 145175033727880138 68935395766244374) (.w4 87470786466744585 146723188983664402 29203945837370874 14997461292093102)))) (.seq (.seq (.seq (.w4 149117027573761958 134900788980289670 145174831793640214 76353276526265882) (.w4 63404177800235998 62841210654624018 63827730380688738 113510322887788306)) (.seq (.w4 150383514662799134 149256442298310930 52147296157370082 301816090024548334) (.w4 219311929973871638 53270713499984282 39196599540318222 62699923318317490))) (.seq (.seq (.w4 25404708057453346 308009514727182474 146156760216798719 140104184781538406) (.w4 135741400146453018 148837219241102982 146726878356899326 132648138737127346)) (.seq (.w4 133075311913930178 145174299217432310 120545539376612890 25408655177357394) (.seq (.w4 180782670612992138 251429466478939118 62983146533490370 63967144920811258) (.w4 180497763757657562 61999418710757554 301815879675481834 39168224051926038)))))) (.seq (.seq (.seq (.seq (.w4 30901140820002470 173042018333295018 301820943482425438 40889426707646119) (.w4 39201388428860558 172901263792214806 308008054438302518 256250451480451751)) (.seq (.w4 186267322169755181 142787349591823350 209072430325767282 44967455169775506) (.w4 253543127338913430 262690638860586542 25406434716749918 171917510096782794))) (.seq (.seq (.w4 117308757596377890 114774052472426526 120545539378842522 148976169953335378) (.w4 176982908656099038 251429466478939118 62983146533490370 63967144920811258)) (.seq (.w4 180497763757657562 61999418710757554 301815879675481834 140072304508474390) (.w4 130817748172346834 142780486256886614 85502046487382582 100142421904005902)))) (.seq (.seq (.seq (.w4 117308748971314818 104500215822487582 63404177800235130 63827730380688738) (.w4 137435691576657682 63967144920814630 180927251895881874 132509746333033010)) (.seq (.w4 41167469874813955 300405086037410882 85502046487384026 172338300886654318) (.w4 145174299217432262 308009514584966682 201044345249833346 39195392680461450))) (.seq (.seq (.w4 146719929001778302 252276262185540974 148834010780864654 178531901455931486) (.w4 182331006269461442 175859976546618386 172760513423545362 86205764043215670)) (.seq (.w4 63404177786605018 63685661348534354 64109390005998626 134335824707258138) (.seq (.w4 102252363156364266 150383514661750526 180922377178259730 27623167270920754) (.w4 71221333268050 172760513294828634 146722884036006710 27699311678133270))))))) (.seq (.seq (.seq (.seq (.seq (.w4 185848245027541085 149115829354962746 54962101661139762 219059835567017434) (.w4 181342197277985774 63967144920814630 241861915867288586 61999418710757554)) (.seq (.w4 134338126854165430 301820943482425286 32161554915820339 109009231482916346) (.w4 132511271036456494 54962419570773750 63404177800236506 63827730380688738))) (.seq (.seq (.w4 113510322887788306 61999418492913438 102252363156364266 150383514661750526) (.w4 196967533269033234 142078594168982654 226983595189277718 134340201385498933)) (.seq (.w4 134765544805176354 28781273808408059 125893731433779122 145174299230411058) (.w4 63404177800234522 63827730380688738 113510322887788306 62704059417429790)))) (.seq (.seq (.seq (.w4 112527002979995786 149256206224527538 180922235448657634 122765201207534130) (.w4 208223603015224994 142782406111201894 179093923852780822 5420160848168518)) (.seq (.w4 70383777285258 38774374227182702 172760534894056214 149113282444070598) (.w4 38817573258204182 131804800592189225 79874879121721126 30048375167323998))) (.seq (.seq (.w4 133072541578628782 180922591840503542 141336807299162674 145174711424588570) (.w4 112527002979993114 149256206224527538 180922235448657634 318947255610581554)) (.seq (.w4 147426910792386846 140105151089148854 145174763065379866 63546783570134554) (.seq (.w4 63827730380687114 113510322887788306 61999418492913438 102252363156364266) (.w4 150383514661750526 196967533269033234 180922377175371586 21850477822026290)))))) (.seq (.seq (.seq (.seq (.w4 38360283545011846 143904990252564570 89724158254977082 176418717382019726) (.w4 149256158817618970 301820943482425438 255368191959665295 38360287840376274)) (.seq (.w4 29766754031699246 97183696166915982 147425420392729286 149256536783262502) (.w4 62707950766727554 312512985288575631 99860178043344590 145175033596677382))) (.seq (.seq (.w4 227124521650426902 29770336055395393 98026222723603470 54962419570773694) (.w4 180927251895881874 68756642253087282 187254554873109702 240030777912659386)) (.seq (.w4 244116103604410542 132364692409091986 30189172688358030 226942247443566734) (.w4 134760691381503230 85218226519084294 104501392681535890 127159582834755706)))) (.seq (.seq (.seq (.w4 120544152063903502 63685661348534354 132934230879704098 62841210643748846) (.w4 64109390081890706 241861915834648346 61999418710757554 112525632912430006)) (.seq (.w4 180922377175371586 140074413331653170 135745806628626966 278175031023832090) (.w4 177825718749306590 133071394891045266 149253783720758534 127159952240084706))) (.seq (.seq (.w4 64109389896025870 63685661348529946 102252363156364266 150383514661750526) (.w4 180922377178259730 146687082419528242 292245403949014382 32019425776570094)) (.seq (.w4 183453946864144050 62701937775673770 52146608976102654 175859976546616018) (.seq (.w4 215543520246961670 124765701188553562 117310278057660410 63546478589448222) (.w4 112523000112678666 63827730380690214 55805714 0))))))))
def a19 : List (Nat × Nat) := [(383,326692010019208445316366163441117068369951),(1820,1064705511587901903059299737742),(1883,39280700185879986351223613345966226378156952485920),(196,450648864169149993214735220768),(894,10345271866740039882457331396952179),(799,1148539960032124993),(425,24206876785585067884569787000974482676608470174758171778228283)]
noncomputable def s20 := ReplayFast.carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s19,ReplayFast.get4 s19 0) p19).1 a19 = true := by
  simp only [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : ReplayFast.Good4 f s19) : ReplayFast.Good4 f s20 := ReplayFast.splice4 h ok19

def p20 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 113510322887788197 150383514662799134 149256442298310930 308009514571204322) (.w4 33288875301642626 245244576279240046 83108100441049318 62700378708183822)) (.seq (.w4 143904539516276874 218499492731229062 110411946381219214 112523000102720590) (.w4 219064478491286506 102249249256705006 95775668421201438 62981982456056210))) (.seq (.seq (.w4 62841240672601870 134339196285683466 181486525576974514 145174299221757894) (.w4 301813435850098202 135709627053052950 44968296887426554 257058038268494546)) (.seq (.w4 146163829628018694 220049731087832214 95634621780004006 85922167287384282) (.w4 79871383022012814 149114171658407898 142078555546915606 150522323774934850)))) (.seq (.seq (.seq (.w4 121672959667937554 103655700704596114 145175218309500094 301816090059277850) (.w4 245483798523352086 180779749939942662 115477722762779626 205832053608483222)) (.seq (.w4 63263423073028958 311385569312181794 137435695858257234 121672959667932422) (.w4 145173259769417874 103662370899559962 79702106756943038 127305255301087658))) (.seq (.seq (.w4 79871133914695446 311386243783790554 150520635868122374 114773962290307346) (.w4 145175218309501066 301820943482422810 65656686412859611 190070335402217234)) (.seq (.w4 299987739724292398 13160868611031410 48490208911628978 40321455782691938) (.seq (.w4 492591947251974 28359465071083526 146719929000067870 172056825938643162) (.w4 133071884573676334 117308809103347654 179234665419705954 83255314800645102)))))) (.seq (.seq (.seq (.seq (.w4 99576319341169538 180919718600708190 225780550147842610 134337400933649962) (.w4 180922377219281954 113690105858302338 285629341884422969 113648637926377730)) (.seq (.w4 142080033132449970 176979468332764994 83248116434275714 308009514497282078) (.w4 85466309170504066 63828808293877982 311386243593347418 79732101516168350))) (.seq (.seq (.w4 150522323788565262 149255819463434514 54962419539052258 180927251976883390) (.w4 16117243883397682 106189104478621534 264522489676369610 62422477132468166)) (.seq (.w4 86344396992220118 218497589988756386 205832100900965562 137433870458357510) (.w4 185423532980243330 85500646312053926 149120536653138142 117309243044466870)))) (.seq (.seq (.seq (.w4 311385195595368766 180919718600706838 135714196892492338 91832390312730106) (.w4 133072541556475134 142780086878146502 297875487710454106 308009514580116178)) (.seq (.w4 110415346929213826 142080033023921898 145174299219267394 301813435850098202) (.w4 135712912703034390 206533443211435514 222440142287471870 32025851123532786))) (.seq (.seq (.w4 185426032780837586 113930881825049810 113085842617865946 86344379752449814) (.w4 79871133914433930 149113274010243034 172479038375010962 117308748973805254)) (.seq (.w4 176979468500930742 83248116434275714 114774585048371230 308009514727182474) (.seq (.w4 77342342206032090 131804108966924282 288865625695784630 149115034694260370) (.w4 132789932885741050 61996540940455174 132927418892878946 28077135406896730))))))) (.seq (.seq (.seq (.seq (.seq (.w4 172760740924818186 179520066101645386 297876174873235638 205973455819612546) (.w4 63267327259641670 133493487181565466 14989914763755890 137434493288515318)) (.seq (.w4 149255819463429730 54962419539052258 492746704227202 28217877165310758) (.w4 28077135406896730 179515938636628746 141380103640126262 114776015388216478))) (.seq (.seq (.w4 311386170522411282 308009514570025178 303082322702213506 128009333568111010) (.w4 304629791934585522 172056825922785202 61999418558844614 13581449113570914)) (.seq (.w4 132927418892879202 28077135406896730 179372362040673034 180927544032564014) (.w4 114776015388484146 113689917053801270 130815944532627217 148837232006602558)))) (.seq (.seq (.seq (.w4 149256218992251670 13581449067300578 132927418892879202 28077135406896730) (.w4 179515938636628746 100139037543174966 179230868740443294 35263831238185142)) (.seq (.w4 301817065248460874 281449191998425306 301815686298013089 303474459838845974) (.w4 84943842532197074 65515283017434878 14988939915764134 304630569447130870))) (.seq (.seq (.w4 201328445371649970 40321455782691938 28217872858152970 35255576230298406) (.w4 148973064813088842 149256167453561646 68053621634303714 150524222193734634)) (.seq (.w4 54962419539058962 114774585278272534 110696688643842610 102252483455161362) (.seq (.w4 62983210857336286 258045678914307862 127863519494739674 121670099252873434) (.w4 181486525424669606 149255686384062406 145174221847725794 308013203991496218)))))) (.seq (.seq (.seq (.seq (.w4 198796987507575103 187819587969813894 134339269255826654 142080033023921862) (.w4 61999418542591810 54962419568412558 83255624179192854 307161275611385055)) (.seq (.w4 16255272270365450 132648130180616266 127162894428081082 116039998460726170) (.w4 188804750344391826 133071394947404590 179372005657875494 297874396790068206))) (.seq (.seq (.w4 300971660894865726 145174299151503506 301820943482422810 304630607014371334) (.w4 242002159326924894 190912333660102142 143904178644390926 74663898435226670)) (.seq (.w4 218920949343260366 150386143286203878 129553052198964934 114776015388215182) (.w4 300971020950642962 145174299151503506 308013203991496218 109847656321196038)))) (.seq (.seq (.seq (.w4 140072338697162030 35537639728684342 25262471781489202 172479042703394050) (.w4 179234665571356358 127869098575990966 61999418713641094 288443159704177926)) (.seq (.w4 141373927580831182 67105808417625110 28499730087084425 67070482099539642) (.w4 219484199859589114 188799798122976134 193028872082097934 133492885866744914))) (.seq (.seq (.w4 181486525424667698 179234665484324806 297874396790068206 148833796038527294) (.w4 117306588616270186 308009514497282078 124345193874792834 35540238326467635)) (.seq (.w4 125753260416895362 230883429626481746 179371606228797326 297874396790068198) (.seq (.w4 63545606773477470 61999418546787694 134339471073021894 308009514574091298) (.w4 65944731485184386 281382906 0 0))))))))
def a20 : List (Nat × Nat) := [(815,140196994506817),(1444,5687037155182446292007198276824419757732618272),(2153,5517171973685355259805569843838984),(591,140203504066625),(823,77077913254425123586203713),(780,1337052320673668644927997632577),(893,77078282351447729234665537),(2146,582605453892569291108553298273025961558060)]
noncomputable def s21 := ReplayFast.carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s20,ReplayFast.get4 s20 0) p20).1 a20 = true := by
  simp only [s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : ReplayFast.Good4 f s20) : ReplayFast.Good4 f s21 := ReplayFast.splice4 h ok20

def p21 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 301815566038409609 142752218072290326 133912362474216786 49193995054031306) (.w4 303508242727372530 64954742600827790 19351802054776058 352249643467878)) (.seq (.w4 5277657961529358 300545058859450522 307023106768440738 172901263792213634) (.w4 132790156156670774 179372005740580450 134202285585273830 148834036446863366))) (.seq (.seq (.w4 301820943482429802 31177332986519947 91972925745334370 122800942704558222) (.w4 85502046494329262 141373863116999042 150383287130988938 297875487738501538)) (.seq (.w4 115906124476387462 121953532748695918 127158650809682322 133213790190897394) (.w4 117308534298053562 121814186778364826 142076386566802482 181344353461143870)))) (.seq (.seq (.seq (.w4 145174221847727938 308013203991496218 493790278223683 149111534296696562) (.w4 87617305035476954 85643239299288738 132646029848019954 105627627521771330)) (.seq (.w4 104501465723901930 147428409659034002 134337284970712454 137434493317485602) (.w4 179231268252225214 83255314767351990 61999418713641094 180919718600707334))) (.seq (.seq (.w4 115906124477178418 211889658320555231 147426661616521138 242001334723480350) (.w4 219061278817459710 108019469142007234 133071394883308514 137434493317485602)) (.seq (.w4 145174221847727366 149256008456144410 308009514727180002 40606512936946579) (.seq (.w4 307063226054017178 107175486679490045 76633493056982158 141374193820043382) (.w4 256920333032427134 492866853864302 135741803610972694 134339213458477850)))))) (.seq (.seq (.seq (.seq (.w4 137434493317485602 68053621634305726 148838984374227942 117306588616270186) (.w4 32023076565354698 82969248440324090 145173899720461534 308009514552985114)) (.seq (.w4 62560615040131458 200763992208248974 88039233982760874 173320632949738426) (.w4 64671004166130910 114773498467518206 149261291327000294 54962419570771682))) (.seq (.seq (.w4 104260505343431702 245377921999637785 180922007765064926 32018621570191078) (.w4 132646992021881662 85643312290140234 87615213470949482 242002610405445350)) (.seq (.w4 135741803757768222 193023404537350598 69739048453870630 103520602509215534) (.w4 142078688655378750 104221674418803534 148833396544966194 117306588616270186)))) (.seq (.seq (.seq (.w4 308009514497282078 99860731095130498 297875483356367238 54962419524898054) (.w4 193023404537353038 103518180147923186 137435691551230866 180922377175372838)) (.seq (.w4 214979054217011762 99861891746400647 493446812208826 214980870730883606) (.w4 63545606741888786 118717605662102894 268036468630816702 137434257002793854))) (.seq (.seq (.w4 182330709873463238 148831970671528850 117306588616270186 308009514497282078) (.w4 297875487738503554 38324426007058850 119983259368752882 283236804702575418)) (.seq (.w4 85782160018834318 25553223608108134 135741803787653082 80579597416991174) (.seq (.w4 69739048365264414 62981965275662126 103520602630329586 182330997635879758) (.w4 127869193096989586 181486525439610602 117308748973805510 68053621571391634))))))) (.seq (.seq (.seq (.seq (.seq (.w4 301817065009647646 114776015388222002 149080087669448978 308009514727186778) (.w4 103515800877703515 63263448959093662 181344353410420258 117308890712052774)) (.seq (.w4 54962419568412558 83255624179192854 175712946984881043 279301039513999990) (.w4 107738024224824298 191763007708007258 142078594144078914 127723172737781570))) (.seq (.seq (.w4 180927251895881874 242850027759968818 121110018485982138 62983477220936694) (.w4 218780301974374150 300407830473018534 181486525424668306 145174299221757894)) (.seq (.w4 150520635868120602 148973172174687422 308009514727181874 174873740346429075) (.w4 106611282556689522 63828516261008626 127300238699595518 181344353410420242)))) (.seq (.seq (.seq (.w4 117308890712052774 114773498428199058 127862548695158814 308009514568323034) (.w4 211773252411778 3032047224824294 131380955914506234 63545606739532914)) (.seq (.w4 191760718489919494 119983207914606734 242849212909161986 181344314762531606) (.w4 134760339268113446 68048467691900166 127864554471230654 145174724428499166))) (.seq (.seq (.w4 301820943482422810 256215838328265463 106611278193953150 288443404441289982) (.w4 134339784777733486 137434493317485602 83249726971383046 142780619449503882)) (.seq (.w4 148831571255692946 61999418659507766 113971392039949334 32027096532583021) (.seq (.w4 147426910659090054 131380977339535122 133072541622148210 148974134033321222) (.w4 131242065210052146 308009514497282078 16117243883528578 308009514727182174)))))) (.seq (.seq (.seq (.seq (.w4 113085065382494667 86063596265735934 134336602195953446 114773498479710150) (.w4 301817065009647646 93698841250832946 106611845131212777 85922875956987678)) (.seq (.w4 45395985523869918 16117300843840222 127723812716481406 133074706331668022) (.w4 68048467691900166 148972308744047806 180922046470753842 79837346681397810))) (.seq (.seq (.w4 288443421620373906 110414411687465094 181344353414351946 83250418530063398) (.w4 180927251957223562 110693875488236082 188662273308432466 63544923865418726)) (.seq (.w4 86063604877166342 142080033023921898 54962419570773826 180927251895881874) (.w4 79907714148278834 35255718222827405 173604190998566790 106192518862539042)))) (.seq (.seq (.seq (.w4 62984091326286806 126737288955889414 177262708594642458 134336395904355674) (.w4 181485052403191986 68050529246449606 148973171948458014 79872529835298354)) (.seq (.w4 121811798813773526 180927251895881874 130821698508005938 82970038702248030) (.w4 129977154377288118 80859096734305226 63263448916364430 120123120935567818))) (.seq (.seq (.w4 215402567967379146 70020089569545758 103516140054710030 142080032995086058) (.w4 61999418542591734 114773498647875766 148973171948458014 308009514727181874)) (.seq (.w4 80752212089704082 199356243617320953 55811663626836058 492746613523958) (.seq (.w4 147423594967008038 125897730068647662 127158779709691978 288443421620897022) (.w4 80718801644492018 134339213458346786 2464361418930 0))))))))
def a21 : List (Nat × Nat) := [(2181,1302356446900914197698569158664),(625,371190546120643370897230069639817447123180652455903372),(908,140203906719809),(2134,9150103036643854589959),(740,2301479611278450753),(1744,10223503133017967334553558282141896),(114,74959009252376141202464833),(932,1148522370865979457),(567,1941191639880851521),(573,8883582699249638074232302684648725692171477767519704495485535411286432333407871933380498938550113415668863436853467905327108)]
noncomputable def s22 := ReplayFast.carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s21,ReplayFast.get4 s21 0) p21).1 a21 = true := by
  simp only [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : ReplayFast.Good4 f s21) : ReplayFast.Good4 f s22 := ReplayFast.splice4 h ok21

def p22 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 142080033023920373 149255686381571906 145172796070233826 179516136205125146) (.w4 83255314767351990 131242185513832586 79877735485871126 13582922146679031)) (.seq (.w4 35958885700666122 80717023451615154 179234665517486894 297874396790068206) (.w4 308009514568323146 12741055992275330 179379328613294466 241159769097868262))) (.seq (.seq (.w4 181490081672530870 180922471602917318 216636264132714882 180922183800784134) (.w4 28358618941039154 28077135406896730 241122169034187026 77900813515560322)) (.seq (.w4 57494929845979574 181344353468616666 145172795964460866 79872426758178330) (.w4 149256648447953986 240451203606054626 27374302626383202 131242185555645418)))) (.seq (.seq (.seq (.w4 150524222307898390 171916122965740734 134765544760084726 28930518590919450) (.w4 171214114615001694 52147738465207182 104220501981332178 132791075253983758)) (.seq (.w4 61999418484527134 301815445894532286 234719003088065558 45252894429480477) (.w4 130822657410663134 39483009716258702 40321455820047922 492591962456686))) (.seq (.seq (.w4 28077994389078022 133072576063144714 179516140384227062 148979721829290166) (.w4 148833899129409074 301820943482423542 127160025425020815 141374528867469346)) (.seq (.w4 68047651542601822 80717491602525750 149253783720758534 146721372190476002) (.seq (.w4 301820943482424978 105485928170948855 35264131890876510 54962419570770986) (.w4 179516140390781074 146727922015604918 148833263463239314 127864554468869878)))))) (.seq (.seq (.seq (.seq (.w4 37551124835800086 107175396485174961 127158251376020622 181486525424668186) (.w4 61999418561335238 62703093115849022 308009514565177482 74247130974888322)) (.seq (.w4 300552218829721222 80578296031022422 63263783895370650 193027222741649166) (.w4 204425052387745218 5419873105418930 492591946728570 28359465070559238))) (.seq (.seq (.w4 110409704249033502 134898796020699270 131242185469135094 173042014165472022) (.w4 181486525423488746 117308809103347654 61999418484527134 179516136205130146)) (.seq (.w4 83255314767351990 180927251957223562 62421625607266866 135747876889758706) (.w4 130815935674126174 133634151690076522 61999418593579798 141374709169460198)))) (.seq (.seq (.seq (.w4 55803082016099102 353323373887874 212336928162594 494220021138206) (.w4 179374406437765926 301817065093663510 179513206993916718 173045832338051254)) (.seq (.w4 308008054208401142 203578441245033071 288865191904085578 172619080272905022) (.w4 180927252115559214 62702607782584882 257766496441173246 171348834864006190))) (.seq (.seq (.w4 53979520762454186 57495230519119598 14997791763797258 302656636714157814) (.w4 8234910673475162 13582707408831778 5419967457199666 42432539589280890)) (.seq (.w4 71646500291450 492591947251734 28500215443816454 27374298357498658) (.seq (.w4 147426833483506130 132648121557519126 179514568513751358 230884443281495014) (.w4 54962419568414306 172479051327148818 297876174927369006 308009514570031490))))))) (.seq (.seq (.seq (.seq (.seq (.w4 63264598812102390 97463577797924034 24277966347112410 180919718603460258) (.w4 213818933084496434 69316286151592562 63263478913239878 143906785616008806)) (.seq (.w4 114772119931653782 140104889137825606 28362583198859278 179375407418114418) (.w4 297875483416790910 128568010028289706 98731847151718430 308009514497282162))) (.seq (.seq (.w4 179378928046023042 297880010184262202 180922540390682310 263786354972893746) (.w4 28362995508118174 140109648166986442 298715591772676286 147426833469874450)) (.seq (.w4 8981225726874646 301534623705013333 143913644718490926 75086570339631794) (.w4 62841227787045238 147426021766137610 150381027909111838 142080033023926546)))) (.seq (.seq (.seq (.w4 272542688265965378 308009514577757722 180460918371590530 179372907608874070) (.w4 8664557513412754 181486525576974514 54962509783830470 301820943482425266)) (.seq (.w4 306035375704548043 63126271963111730 96197163614406406 142781049118986334) (.w4 24277923286290426 142083584933040934 148130130078273346 301820943482422810))) (.seq (.seq (.w4 122379150230392482 120264068765650426 63263440252897026 96196699743652246) (.w4 297875483401722626 148130400661869606 117313907270026778 126877939429122610)) (.seq (.w4 96342196069797394 3170951011175022 243269140246364874 132934875094388422) (.seq (.w4 180919718603460166 308007573243634050 50178702113147503 6691513950078234) (.w4 147422783204824042 313356448145017454 133072554587391278 44969684257803946)))))) (.seq (.seq (.seq (.seq (.w4 180919718719328390 8940934632907314 201049620321968843 633333768586022) (.w4 172338300843787766 133076505958486830 27339901134774834 27937639313774146)) (.seq (.w4 173042014165734166 132091532481339778 21612441017156379 308008054317712050) (.w4 100981078577283687 143906107011177054 313356293536154214 72011694673570))) (.seq (.seq (.w4 148831266301608730 148130130071854658 301820943482422810 63264599052747006) (.w4 66360700245576502 243231590483429558 293373240994105222 211121283990174)) (.seq (.w4 179511501794509606 8514882460651614 49475014631555442 88596274127242542) (.seq (.w4 172760530598563834 148834414666257206 45954820826013250 141371659604002194) (.w4 132935768595829782 204703181689618623 179375394282084558 2605153490244878))))) (.seq (.seq (.seq (.w4 131669066648977498 55100399862748554 8946393261475274 172197559135571526) (.w4 134760206269223714 7811113189970034 51300345704153630 134194047697880614)) (.seq (.w4 54966306545534206 51343209721828374 80856189056518409 64393175600924438) (.w4 131664277683636842 54826488166155694 134760480993646014 308009514497282162))) (.seq (.seq (.w4 284045109961630082 101825572191799242 93810076707525642 25126072063166342) (.w4 150379679320179378 129975264664035602 54962509784746174 54861646930711574)) (.seq (.w4 172619084323948153 308009514727183154 107175465207498363 101403291006471310) (.seq (.w4 142781044626099014 117307374738151250 140104266573614750 181344314762528278) (.w4 134760339268113446 54856978056285926 0 0))))))))
def a22 : List (Nat × Nat) := [(408,86444025791538916564926471),(853,93999295763394224391200800),(390,17113702465),(815,214033903216704216750654294685584447276611725018005518),(2122,47523673768720832986116507813426708494),(382,201768101724215),(198,282582206365751),(471,5192801998524268343405613287612480),(364,214033903216728711597743406220113398234908371364085774),(414,114857250598926902681673805),(389,3070854173552535214083749271903358092926095555518302430110103460690138587261170125791251868786712)]
noncomputable def s23 := ReplayFast.carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s22,ReplayFast.get4 s22 0) p22).1 a22 = true := by
  simp only [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : ReplayFast.Good4 f s22) : ReplayFast.Good4 f s23 := ReplayFast.splice4 h ok22

def p23 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 138417723085489685 54962509775177162 54861646930711574 298997513470018341) (.w4 2604242957178274 145179865508676274 58337361905257206 132086653551969738)) (.seq (.w4 297591203737830906 57070728966639750 180922591824642050 101508587720876594) (.w4 140112392593804758 147428474032426970 132929579353051166 78750942077584638))) (.seq (.seq (.w4 180919718603459030 201712747421966898 8657286258952490 66360807529057094) (.w4 179370326314779314 180500422346082122 134619318270499926 181349344184174202)) (.seq (.w4 148834088103646246 141372591663423042 148128910249234114 301820943482422810) (.w4 147425038238384819 140107268484695814 148128910237698870 308006052983542806)))) (.seq (.seq (.seq (.w4 101506994128357194 140112392593804758 147428401017982938 2606665136017438) (.w4 150520747565318514 128144461945050122 88594989849841810 138417722882723834)) (.seq (.w4 150379571962126602 142080033023926546 272542688265965378 72110371178010) (.w4 308009514577756954 27339999919808898 41307314160473666 13722319579447306))) (.seq (.seq (.w4 173042014165734166 132091532481339778 149259010691203463 46515163851200914) (.w4 110691789131944118 297875483401719506 148834414516834246 308009514497285698)) (.seq (.w4 27936393632752002 51870900940800390 113508063773003922 63544932409478686) (.seq (.w4 99010758000314130 145176227692481798 179238217434472638 132927930006308438) (.w4 133076385678298858 137434493317485602 272542688265965302 180922355588204058)))))) (.seq (.seq (.seq (.seq (.w4 147387750499295794 132507285220819822 170504719363145734 150527744067441674) (.w4 172901263792083942 133076385678299958 137434493317485602 301816098642006130)) (.seq (.w4 124174650566054934 219064010380352634 107460745388956742 73678405292199066) (.w4 96337931181428174 64107873804421850 63691502462633742 180502999322658586))) (.seq (.seq (.w4 181349344184176362 134760339268113446 128144869821582978 180919718603460754) (.w4 76181938670477874 97751319112124166 49752126045751306 28217877197824454)) (.seq (.w4 150524217899025162 67627981803691078 44966042115573922 134339213458345702) (.w4 134760339304681158 54966306545537138 50176945712337942 71595144842946)))) (.seq (.seq (.seq (.w4 13625562833158938 173742377239779305 99156499304352590 103661287487409234) (.w4 30755150679054026 132507285328954222 99151933619114826 134339213458476978)) (.seq (.w4 148128931759722062 105632695736534554 147392638177838974 97745125698371830) (.w4 96379394855739778 65515231482288405 181344353365205306 67492836392243010))) (.seq (.seq (.w4 102107978116342322 121953464037482498 147431875730413782 96337205353971958) (.w4 13019972288450258 493537001279106 27374298357497862 172759860590744558)) (.seq (.w4 54962509781340982 180922587516440234 132930666162496050 27936393623443034) (.seq (.w4 277857814590857490 63970829956746394 150382106062296074 142080033023926546) (.w4 89301507746762562 180919718603460746 286442801380532786 65655969146800434))))))) (.seq (.seq (.seq (.seq (.seq (.w4 184863082669478922 133913315873855546 223706792607948418 128848741937777594) (.w4 150382105866604682 137434493317485602 54966306545537138 201326761938064406)) (.seq (.w4 297871746655126646 70305549115302274 119280529771792254 89301159943672966) (.w4 148975023148174590 58339775632967118 142080028700119186 272542688265965378))) (.seq (.seq (.w4 58485826116060698 301820634113709658 96337204270829166 14290741451230842) (.w4 148834414550647158 308009514497285698 297875487738634626 94085714821550923)) (.seq (.w4 192748041357692922 253683680140001978 63263633561558922 140108149005951290) (.w4 14290741543243614 134339183244935582 148834414516835362 130816077445537346)))) (.seq (.seq (.seq (.w4 23573810682728034 173744975623946254 27374298331284346 132086726456054766) (.w4 134624407876997934 71595144842946 301811962814726938 145136255634052118)) (.seq (.w4 173608589044028774 291123305224018846 143906785737115466 11760172488662190) (.w4 150382106013925810 130819689594167570 148831266240663098 54962509748182594))) (.seq (.seq (.w4 301817065090124882 124625370600677938 140106379619803450 23577843877478734) (.w4 134760339304681194 42292197270032498 353323383850266 172475069957866274)) (.seq (.w4 148974585101749958 28077135398507338 150524217899025162 294920687671774890) (.seq (.w4 40186696999964402 74361037332754 301811962549961498 140070264399008790) (.w4 97604431163236654 31319393434928294 28077994362994702 150524217899025162)))))) (.seq (.seq (.seq (.seq (.w4 133072576063147618 54966306545537138 13725936228307990 130819461953953982) (.w4 40186696999960962 301820634102300674 67632165199971103 97746461316026290)) (.seq (.w4 62847077532502742 129975178658518026 181344842931048070 148130400661869606) (.w4 180919718719328390 40186696999969330 301820634102300674 46663056827646339))) (.seq (.seq (.w4 140112856365203542 97604431119847418 45106728080576182 297872120504717074) (.w4 308009514699919494 77340765674119554 125048524940974162 62982631042255718)) (.seq (.w4 75367207848838942 255232943553054810 134617084934558758 137439247817315362) (.w4 301820943482425286 107316039359563867 134339995145018090 308009514574091298)))) (.seq (.seq (.seq (.w4 230464037982675330 211883585165003118 208509987175992710 130675155343837274) (.w4 49755093861991762 131804615816839254 172056826018726022 13723436395990726)) (.seq (.w4 140111215670920450 272542688132666718 28217877197819666 150524217899025162) (.w4 294915770011030538 54962509824852354 40186696999964402 150383540399046658))) (.seq (.seq (.w4 308009514578415426 172759298060394882 129698169373430582 63261640671960438) (.w4 216250961326968482 99152947191285770 27377433671045042 230884443293683598)) (.seq (.w4 294915770011030538 150382105979326010 137434493317485602 45110421619150962) (.seq (.w4 40186696888815378 148838984260059138 308009514497285698 243834060521447810) (.w4 180786149349462902 73679195622152214 63544898069661782 73716767880709882))))))))
def a23 : List (Nat × Nat) := [(97,157787636613175),(2095,9408758280093293854735),(1809,5172608721811153415238590963613811),(684,9334921799936682221595),(557,5132046375160415649878542048649331),(923,155960839704759832167841907),(167,42374274280783200782402922907619827743),(96,9408492569914302251063),(84,155960765634047962698481678),(534,1022615550805695878663486414963),(194,9408978958674058264631),(523,12153915790413617264960011578783414425015309460992050527780892)]
noncomputable def s24 := ReplayFast.carry4 6 s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s23,ReplayFast.get4 s23 0) p23).1 a23 = true := by
  simp only [s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : ReplayFast.Good4 f s23) : ReplayFast.Good4 f s24 := ReplayFast.splice4 h ok23

def p24 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 297875483401717805 180922317048713158 227750690301223474 237498825953184582) (.w4 150525029602492838 272542688405424174 140105846980413914 206013709424333846)) (.seq (.w4 149083137090591049 211318736910358446 141371260218055858 248335728736934218) (.w4 118155132449395786 118996666810964378 63544898084997522 65941021649078010))) (.seq (.seq (.w4 150382105984440030 50173067198009286 201329119630266050 272542688405423222) (.w4 148973339509984846 308009514497282162 175013119565341058 259171097963470894)) (.seq (.w4 150523242898592778 15557366022997382 117025929657126526 52288020774457338) (.w4 274794032723464974 27377996352259370 201325391683060994 4997407096505982)))) (.seq (.seq (.seq (.w4 134337963487985666 137434493425881266 272542688265965302 301820943482422810) (.w4 146158710152138411 33144728685842526 150383514837780218 98872279737508114)) (.seq (.w4 301817065009647730 84479209901722878 147427073941900514 92680096435864530) (.w4 148128807191382846 131528393712276502 93522906658671843 101545725042560294))) (.seq (.seq (.w4 82827531889608454 142080032980145070 301820943482425458 124626672072232678) (.w4 134339333805382850 54962509788156966 267234516858901526 63546431399988429)) (.seq (.w4 126877466864225506 145173547700788966 34414815154606138 42160161630657114) (.seq (.w4 51024733496870278 48204215446341074 41729285941822326 5699870426071062) (.w4 15557365835694226 129691599248098562 179234669900139746 46656008666288310)))))) (.seq (.seq (.seq (.seq (.w4 172338309543825090 134760206269223718 146721849078780038 128849265963110058) (.w4 301817065009647730 115300719851539710 63124249061427034 118995477051411598)) (.seq (.w4 288446819117632818 134197127298352530 137434493425881266 148130237457435386) (.w4 301820943482422810 207661894410864019 84515453828795362 150382105931091162))) (.seq (.seq (.w4 137434493317357842 131528393712276502 149219450752406374 238624128937957090) (.w4 63264879125794306 134336460464657626 137434493317485602 272542688265965302)) (.seq (.w4 58908038581126682 132932701740007434 146123226228007186 101543092227607114) (.w4 259031777635672218 82828102962580742 142080032980144934 148130237457435386)))) (.seq (.seq (.seq (.w4 129558257735501338 20341160702055398 201326203305525910 82868407103983298) (.w4 268316457610051953 82551373899173810 290134831358873310 128146037991211986)) (.seq (.w4 352249650153778 201326203343142914 134337989327914842 148834414516834246) (.w4 132086610376072770 179379139753088022 103275222519190502 118571739935474033))) (.seq (.seq (.w4 58476742101630978 149253689150611774 272542688253513414 301820943482422810) (.w4 126877436701024262 82549814973500058 13022196968132702 133068813794217602)) (.seq (.w4 272542688265965302 301820943482422810 297875487738500074 192601209243205935) (.seq (.w4 138418431564123218 15273099252010930 148833886372954518 54962509747920450) (.w4 130543231293789206 228911455513644671 224974241861536582 137434493273579602))))))) (.seq (.seq (.seq (.seq (.seq (.w4 141372484375612986 291159889879307286 48204146970658181 4996354782855190) (.w4 133076179506238814 272542688171462390 301820943482422810 84942107426725971)) (.seq (.w4 121956311570908926 130393547263119454 48204146699469102 5699870426595706) (.w4 46659947197694094 130678866327965830 288445393073545298 146721849102373046))) (.seq (.seq (.w4 180919718603460266 84900215475216946 238487243986898454 130393547239000362) (.w4 308009514497282162 63827557312340354 248052651541728062 30470660636217402)) (.seq (.w4 148131487317298866 30514061445239830 102531072284498605 85219154155996950) (.w4 30474165284051850 13018627842442106 192462657883013366 288442854718374190)))) (.seq (.seq (.seq (.w4 128145466983518342 179375398645858598 50177461098975414 132086610376069234) (.w4 130683968782144534 146156876079202607 101267024606727562 63264947821545214)) (.seq (.w4 177543870117122990 98872421508124394 54962509775179506 32625123770569750) (.w4 130535014744399953 288442854635933242 150524217898765174 98876402912403730))) (.seq (.seq (.w4 54962509778849866 180927251884871818 116325926157525554 134619318417298914) (.w4 148131745023201002 63404177798006298 137439247817315338 301820943482425286)) (.seq (.w4 174868852758189539 92678374382837774 33144728764485690 62982948947824786) (.seq (.w4 180497763757000462 297875483401717138 54962509783830470 308009514569109578) (.w4 23157549952508290 252980065862492682 180923304900501650 179797327669432054)))))) (.seq (.seq (.seq (.seq (.w4 172342454150956170 211571350807716226 141374786412545922 252979674956497770) (.w4 173042018380482682 308009514497282162 124625370786800002 110973882608195174)) (.seq (.w4 30896193110085270 172900044082316138 180919718603461430 65663437916545410) (.w4 141371243004205659 201750352987360890 86062904777841858 237358273325107498))) (.seq (.seq (.w4 63407746862483274 192462658018936590 179798259742348262 70383814640770) (.w4 20900485590353550 781295358640526 171915397131076914 134339209163248418)) (.seq (.w4 181485052403191986 272542688256004038 148130237457435386 301820943482422810) (.seq (.w4 115623978150233490 148130117187079426 301820943482422810 7953461265866135) (.w4 146156060106228462 132225054387015518 173042009804311358 301820943482425458))))) (.seq (.seq (.seq (.w4 117167487564814543 113085842752346194 101545192431224574 230884443281496270) (.w4 20903427772059262 297875483401717138 137434493317485602 148130237457435386)) (.seq (.w4 301820943482422810 243410852840506771 214562450902163366 113085696582028754) (.w4 142080033023921898 54962509775179586 102430917994812438 56506928393160301))) (.seq (.seq (.w4 5841647338980078 93524285248573582 101264658060085834 102388453460871990) (.w4 173042014165995066 148129223962333318 301820943482422810 100983140275098415)) (.seq (.w4 301820943482425458 306042870527727823 103658595534052446 180503497589852030) (.seq (.w4 116603644162280762 63263448888706818 117030039922608974 148976590815301198) (.w4 298863450347998994 132926654437070174 200486696279675614 298892544584652370))))))))
def a24 : List (Nat × Nat) := [(523,39216363965115844363140580856178827292),(1463,24848371507709580339650598648119731972636997197836),(1618,9087150924700885815635924432953408),(938,1148488281441681463),(1898,631422266265631280863883911283),(2068,190836766396309559168907706213666536565607976835194887),(1400,77078355899707405500498035),(1503,50062296874243363135435931842773214652869722472477),(1686,28684813236275627809234267085421581527742159478813),(1893,631425893264451059683236601971),(356,631406246043098934827524014109),(727,2441091202747433075),(1227,5172640903417320183448107821146141),(1587,4995715405187565070727077241727987486298390536),(2123,400922662468606865732808840344142657901165940865977436156049204452115523521062997773360777902985229109563051002465205142303843155504336067600388)]
noncomputable def s25 := ReplayFast.carry4 6 s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s24,ReplayFast.get4 s24 0) p24).1 a24 = true := by
  simp only [s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : ReplayFast.Good4 f s24) : ReplayFast.Good4 f s25 := ReplayFast.splice4 h ok24

def p25 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 40885866050167085 492755182093474 58478228151140354 46796269513548502) (.w4 50177306363629714 172479051327148822 297875483437634346 134760339268112070)) (.seq (.w4 146721849078780038 180919718603460266 148936979562701362 88596974210457410) (.w4 242285730333658898 493854704862398 58478228155727874 172061155364896790))) (.seq (.seq (.w4 297876170632139558 149253534615408326 308009514699919494 122377170002223490) (.w4 146158400925409102 33144728761208926 129553451542184918 107174722139394194)) (.seq (.w4 134337383700171422 181486525576974514 148129223836504006 301820943482422810) (.w4 304211290201951375 51022826525102814 46654565474698586 202310141658988562)))) (.seq (.seq (.seq (.w4 294774821836882078 145171193874686158 88596901200727826 172338300927674842) (.w4 142078555663700774 148834414514343746 308009514497285698 213402213724266882)) (.seq (.w4 148976384641797842 201333569217824002 41729960267553510 4996337602985990) (.w4 172479042735248774 272542688253518098 307159583415010842 133076505965825810))) (.seq (.seq (.w4 40327433576882738 41032766778969794 307164161970476042 92678722137819062) (.w4 32866758479908958 171911896472289378 133076385678299938 137434493317485602)) (.seq (.w4 180919718603459322 101546120366334514 34167476363398682 132934943912956049) (.seq (.w4 212895123969626 150524230784844942 297875483437110038 142080033023921862) (.w4 180919718603460418 147391929502474802 15557310282531374 89300618694955038)))))) (.seq (.seq (.seq (.seq (.w4 146721849078780038 180919718603460266 294778691878199858 135748753123611947) (.w4 55108014680248034 299138904024875618 180501646487651786 132927981536222294)) (.seq (.w4 181344314914836658 148834088103646246 131805178389929538 113084502599600526) (.w4 308009514569109578 134624403543368066 50177508224468274 298579126800320026))) (.seq (.seq (.w4 180927251919866346 2744528403669554 5286767712862650 288447626372644874) (.w4 150524209308830862 272542688265969938 301820943482422810 113119287695969954)) (.seq (.w4 34552095040147601 148127737924357262 180922072244225562 194817400766538290) (.w4 179801377877852762 53270838006977982 353228869534858 40181787854962690)))) (.seq (.seq (.seq (.w4 171919644749013270 134760206269223714 128568246384267398 148974542130841030) (.w4 301813221100686926 145144630820279318 74511430388158 299420791037690458)) (.seq (.w4 52011596664342138 128849081295769746 148834414512771862 308009514497285698) (.w4 268000950387548546 72838833645358490 134335850426995722 137434493425881266))) (.seq (.seq (.w4 180922540310204530 12985940200989234 212449357011556846 70774627042442) (.w4 135745621850792326 298578573789828698 101409853752020674 92678374212306686)) (.seq (.w4 33003986981163066 133076385698747162 54962509747916742 301820943482425230) (.seq (.w4 40606822174589867 34975187854630630 92678374156077714 148129223985925798) (.w4 180922540389500442 191864408887075378 124066497796708234 149256206058720718))))))) (.seq (.seq (.seq (.seq (.seq (.w4 119882555411079554 268039853107910533 180498051680508538 62981943830842366) (.w4 300689305453661518 150382105991253386 98872279737508114 102813010934698098)) (.seq (.w4 149255231048453658 121993617736409474 103515800745088901 45110438968986495) (.w4 117172761798180950 103517780837864294 300689305469650198 112947342904727970))) (.seq (.seq (.w4 134335850437741566 181486525576974514 148834006494941126 54962509747920450) (.w4 112986229621462038 66079774973430661 209773076955597862 176980967263636866)) (.seq (.w4 103972991481353238 148979867799848477 776738442643006 4996354917990402) (.w4 133073091340345786 272542688265965302 135750522493797914 301820943482425286)))) (.seq (.seq (.seq (.w4 121389387891319058 191760237491850386 103943850271380330 142080032980146594) (.w4 77198826676358978 78183898986907390 101123877620092690 121950023785974346)) (.seq (.w4 54962509747915590 102388453462052378 131802244865921170 132086610371612558) (.w4 121993428876203030 180503617949604813 52003509256129930 181486525576974514))) (.seq (.seq (.w4 98872198128799686 54962509778849866 308009514492825486 313215825532395906) (.w4 128849669706548874 231872972994183178 110693176469161086 132931915888399962)) (.seq (.w4 181344353454855018 54962509781341222 63404177800236038 107455024481635482) (.seq (.w4 150383514662536982 180922377178259730 175538138683351602 19638598511828046) (.w4 299565978230132374 89300056063021194 76714684778942 274789969690558626)))))) (.seq (.seq (.seq (.seq (.w4 134339179063091926 272542688296898246 75085037168168610 107455007301241506) (.w4 150383514662536982 288445818281730322 98869616855944198 54962509778849866)) (.seq (.w4 63728108697097238 108299440999829649 181349344184177674 98872279737504806) (.w4 54962509778849866 308009514492825486 124348272244007298 108019597931648246))) (.seq (.seq (.w4 121811455221501442 181485090943732810 148130117187211206 102388453484594714) (.w4 308009514727182482 145173397277019211 211258979194646 30899727775891458)) (.seq (.w4 173042018460701466 142078555663700146 272542688265965378 147427705392139938) (.seq (.w4 173081137149187094 3027232585226801 87752506323046538 133354050897252382) (.w4 124771117296848990 107317753137661710 172479042740491790 137435691568271082))))) (.seq (.seq (.seq (.w4 288445504874942598 76215949293325882 54962509751191302 301820943482425230) (.w4 116462954059961215 268035145779318814 263112447616815926 142078594156403050)) (.seq (.w4 288445496161668930 54962509794840122 131563578084365334 14851251799265117) (.w4 135747365655743018 145173397231967082 147427799836852782 117171142668655718))) (.seq (.seq (.w4 96056602374772818 63827567026572438 131522994768121294 176138329107141514) (.w4 216247465255703422 76211976412663322 102388453426661378 150382105992957498)) (.seq (.w4 142080033023926546 98876402912399170 54962509778849866 308009514492825486) (.seq (.w4 52007095537574274 12985012475594514 258332943569715574 44966226859203054) (.w4 194890783355901346 0 0 0))))))))
def a25 : List (Nat × Nat) := [(332,5111605489583997238520471848304647),(2094,77075551724358681451921437),(2182,381650603043493244553214180785140579173768801061797895),(242,42540468345087008767154211196359778333),(1069,9408686224698279165958),(2121,7564034362265509453869),(356,9408686224698279182365),(676,1332100558302679131007992356922),(735,143267118603342265214804107),(738,6021895422172255468715040234806763264370892924),(369,631406246079789753841329086509),(769,631411384494269078969777020973),(452,631406246079834796987985149997),(786,5172556728330610364524103371554931),(460,5172519585293248639077302055452717),(1384,113293996412101979849484363540599595060045184200051823849044499309603374139678379999275317618379116624459095261396999)]
noncomputable def s26 := ReplayFast.carry4 6 s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s25,ReplayFast.get4 s25 0) p25).1 a25 = true := by
  simp only [s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : ReplayFast.Good4 f s25) : ReplayFast.Good4 f s26 := ReplayFast.splice4 h ok25

def p26 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.w4 89300653109743645 50737275575273918 639664556672562 14004108088377358) (.w4 59041182404116754 46522125825803902 64813721816073678 133072545997463558)) (.seq (.w4 272542688265965302 301820943482422810 179234665479079314 172088351017079518) (.seq (.w4 195275947586293789 133072558882885770 180919718603460342 195312471983071794) (.w4 72416037253746781 14852119580444554 53275098734599530 135742533731943062)))) (.seq (.seq (.w4 132935669586269786 169945995479159578 134335519765763046 142080032978968850) (.seq (.w4 272542688265965378 180919572567098906 52041708837347890 263531520339026101) (.w4 126034082420688302 255229365888290330 274794500945939294 132928346621280806))) (.seq (.w4 202314213287460874 4292882094162070 134061118581703078 23298288754040978) (.seq (.w4 172197563317682754 181344314777473830 98872198128800806 131802189123620938) (.w4 148972016633188314 295486674144791002 88598391496577054 54962509704269818))))) (.seq (.seq (.seq (.w4 308009514578419986 169945982702002562 269271479040545774 134057008235220506) (.w4 210056896956009554 14853042873110450 202591754261438082 4997407101355646)) (.seq (.w4 150524209309089794 142782204296368202 88739532673190346 145179736776183942) (.seq (.w4 143906785651657126 297872571426735558 301820943482425286 101121816065640907) (.w4 54962509775178590 101164280599614486 180922596141893241 40186696930632242)))) (.seq (.seq (.w4 141337408594583826 76215962247954854 102394311760614410 201329033743372018) (.seq (.w4 297875483281261686 137434493317485602 148834036473991282 308009514497285698) (.w4 14856920184889730 142083585068175282 141415202269238294 253823910800464273))) (.seq (.w4 63263826858809346 142078594160331614 54962509781339970 308007380128437270) (.seq (.w4 129691178493710071 175296266439827462 272542688265965254 308009514727182482) (.w4 175325661060597846 175998721109854749 91273610764948366 62841227787044950)))))) (.seq (.seq (.seq (.seq (.w4 150382106022053642 148974825592004882 180922501742266842 209313748614193714) (.w4 72411763748308742 62841300944226186 149253105116842570 132364533495303926)) (.seq (.w4 169949895523372770 204285951355719318 13300313294046346 295481047768039426) (.seq (.w4 86909945408720926 52006893633997270 172479051327016610 142078555663699690) (.w4 98876402912399170 54962509778849866 308009514492825486 3034992629490050)))) (.seq (.seq (.w4 232436764688319946 108161306232430446 128849081226824678 76498635378067222) (.seq (.w4 216245223247120502 142078555511393890 110979826910957378 180919718603458706) (.w4 179760911874073138 916041561347710 142778184098841878 58477811677466462))) (.seq (.w4 128567730821335642 100984853970751626 63404177776515402 172338300914308106) (.seq (.w4 142078555663700146 98876402912399170 180919718603458706 204250540517958194) (.w4 147426949311037998 252557969130983418 227367341884382174 127159784732432714))))) (.seq (.seq (.seq (.w4 74805095434881146 64108518053054398 63404190625367822 134339179105819158) (.w4 142078555663700146 98876402912399170 148128562386898562 172337197050037786)) (.seq (.w4 146720362896757542 308013203991498410 186975463503596627 101403333962434630) (.seq (.w4 63263423079450706 72411437137070194 135743371353856002 137439247817315106) (.w4 77199775968333898 54962509702565774 172377449707410454 74526206122461105)))) (.seq (.seq (.w4 74945807133378494 63263423074600922 129551183826718482 150384605588162570) (.seq (.w4 140106525575291154 308009514497282162 68195019554660738 93242943302602782) (.w4 120548610355040394 86204041755823258 63967127694936906 172339653876451082))) (.seq (.w4 150382105975654546 98872279737508114 54962509778849866 308009514492825486) (.seq (.w4 8207170488443266 57778204322496530 40890539104212546 138415321958515990) (.w4 149253891098611770 132225698632765578 3911760809542 0)))))))
def a26 : List (Nat × Nat) := [(1387,7424109707795791410660970070327310),(718,77078355908721202563383411),(415,19038174861550817255521),(1225,9408686251637186912318),(1536,631406850948744127754063994908),(2144,9408686241741582262334),(910,12907284493014290975043646461842465590446914146060467956154399)]
noncomputable def s27 := ReplayFast.carry4 6 s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s26,ReplayFast.get4 s26 0) p26).1 a26 = true := by
  simp only [s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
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

def outDec (w : Nat) : Nat := (List.range 33).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
def outRef (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 40 then (if page < 20 then (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x27e84fcc9f913f127e04fbc9f713ed27d84fac9f513e927d04f9c82910502096411880a8fa01ed83cc477a8cf2163c29e05380a64147a28ec51c093d104e20843f8078a0f101ac435386890cf81990331054d0a7814e829c04b7096412b81fd8394064809c413681910258049c07300d2018a009000d0014 else 0x286850cca191431286050bca17142d285850aca1514292850509ca1314252848508ca1114212840507ca0f141d2838506ca0d14192830505ca0b14152828504ca0914112820503ca07140d2818502ca0514092810501ca0314052808500ca01140128004ffc9ff13fd27f84fec9fd13f927f04fdc9fb13f5) else (if page < 3 then 0x28e851cca39147128e051bca37146d28d851aca35146928d0519ca33146528c8518ca31146128c0517ca2f145d28b8516ca2d145928b0515ca2b145528a8514ca29145128a0513ca27144d2898512ca2514492890511ca2314452888510ca211441288050fca1f143d287850eca1d1439287050dca1b1435 else (if page < 4 then 0x296852cca5914b1296052bca5714ad295852aca5514a92950529ca5314a52948528ca5114a12940527ca4f149d2938526ca4d14992930525ca4b14952928524ca4914912920523ca47148d2918522ca4514892910521ca4314852908520ca411481290051fca3f147d28f851eca3d147928f051dca3b1475 else 0x29e853cca7914f129e053bca7714ed29d853aca7514e929d0539ca7314e529c8538ca7114e129c0537ca6f14dd29b8536ca6d14d929b0535ca6b14d529a8534ca6914d129a0533ca6714cd2998532ca6514c92990531ca6314c52988530ca6114c1298052fca5f14bd297852eca5d14b9297052dca5b14b5))) else (if page < 7 then (if page < 6 then 0x2a6a54d0a9995322a6254c0a97152d2a5854aca9515292a50549ca9315252a48548ca9115212a40547ca8f151d2a38546ca8d15192a30545ca8b15152a28544ca8915112a20543ca87150d2a18542ca8515092a10541ca8315052a08540ca8115012a0053fca7f14fd29f853eca7d14f929f053dca7b14f5 else 0x2aea55d0ab995722ae255c0ab7956e2ada55b0ab5956a2ad255a0ab395662aca5590ab195622ac25580aaf955e2aba5570aad955a2ab25560aab95562aaa5550aa995522aa25540aa7954e2a9a5530aa5954a2a925520aa395462a8a5510aa195422a825500a9f953e2a7a54f0a9d953a2a7254e0a9b9536) else (if page < 8 then 0x2b6c56d4ada15b32b6456c4ad815af2b5c56b4ad615ab2b5456a4ad415a72b4c5694ad215a32b445684ad0159f2b3c5670acd959a2b325660acb95962b2a5650ac995922b225640ac7958e2b1a5630ac5958a2b125620ac395862b0a5610ac195822b025600abf957e2afa55f0abd957a2af255e0abb9576 else (if page < 9 then 0x2bec57d4afa15f32be457c4af815ef2bdc57b4af615eb2bd457a4af415e72bcc5794af215e32bc45784af015df2bbc5774aee15db2bb45764aec15d72bac5754aea15d32ba45744ae815cf2b9c5734ae615cb2b945724ae415c72b8c5714ae215c32b845704ae015bf2b7c56f4ade15bb2b7456e4adc15b7 else 0x2c6c58d4b1a16332c6458c4b18162f2c5c58b4b16162b2c5458a4b1416272c4c5894b1216232c445884b10161f2c3c5874b0e161b2c345864b0c16172c2c5854b0a16132c245844b08160f2c1c5834b06160b2c145824b0416072c0c5814b0216032c045804b0015ff2bfc57f4afe15fb2bf457e4afc15f7)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x2cec59d4b3a16732ce459c4b38166f2cdc59b4b36166b2cd459a4b3416672ccc5994b3216632cc45984b30165f2cbc5974b2e165b2cb45964b2c16572cac5954b2a16532ca45944b28164f2c9c5934b26164b2c945924b2416472c8c5914b2216432c845904b20163f2c7c58f4b1e163b2c7458e4b1c1637 else 0x2d6c5ad4b5a16b32d645ac4b5816af2d5c5ab4b5616ab2d545aa4b5416a72d4c5a94b5216a32d445a84b50169f2d3c5a74b4e169b2d345a64b4c16972d2c5a54b4a16932d245a44b48168f2d1c5a34b46168b2d145a24b4416872d0c5a14b4216832d045a04b40167f2cfc59f4b3e167b2cf459e4b3c1677) else (if page < 13 then 0x2dec5bd4b7a16f32de45bc4b7816ef2ddc5bb4b7616eb2dd45ba4b7416e72dcc5b94b7216e32dc45b84b7016df2dbc5b74b6e16db2db45b64b6c16d72dac5b54b6a16d32da45b44b6816cf2d9c5b34b6616cb2d945b24b6416c72d8c5b14b6216c32d845b04b6016bf2d7c5af4b5e16bb2d745ae4b5c16b7 else (if page < 14 then 0x2e6c5cd4b9a17332e645cc4b98172f2e5c5cb4b96172b2e545ca4b9417272e4c5c94b9217232e445c84b90171f2e3c5c74b8e171b2e345c64b8c17172e2c5c54b8a17132e245c44b88170f2e1c5c34b86170b2e145c24b8417072e0c5c14b8217032e045c04b8016ff2dfc5bf4b7e16fb2df45be4b7c16f7 else 0x2eec5dd4bba17732ee45dc4bb8176f2edc5db4bb6176b2ed45da4bb417672ecc5d94bb217632ec45d84bb0175f2ebc5d74bae175b2eb45d64bac17572eac5d54baa17532ea45d44ba8174f2e9c5d34ba6174b2e945d24ba417472e8c5d14ba217432e845d04ba0173f2e7c5cf4b9e173b2e745ce4b9c1737))) else (if page < 17 then (if page < 16 then 0x2f6c5ed4bda17b32f645ec4bd817af2f5c5eb4bd617ab2f545ea4bd417a72f4c5e94bd217a32f445e84bd0179f2f3c5e74bce179b2f345e64bcc17972f2c5e54bca17932f245e44bc8178f2f1c5e34bc6178b2f145e24bc417872f0c5e14bc217832f045e04bc0177f2efc5df4bbe177b2ef45de4bbc1777 else 0x2fec5fd4bfa17f32fe45fc4bf817ef2fdc5fb4bf617eb2fd45fa4bf417e72fcc5f94bf217e32fc45f84bf017df2fbc5f74bee17db2fb45f64bec17d72fac5f54bea17d32fa45f44be817cf2f9c5f34be617cb2f945f24be417c72f8c5f14be217c32f845f04be017bf2f7c5ef4bde17bb2f745ee4bdc17b7) else (if page < 18 then 0x306c60d4c1a1833306460c4c18182f305c60b4c16182b305460a4c141827304c6094c12182330446084c10181f303c6074c0e181b30346064c0c1817302c6054c0a181330246044c08180f301c6034c06180b30146024c041807300c6014c02180330046004c0017ff2ffc5ff4bfe17fb2ff45fe4bfc17f7 else (if page < 19 then 0x30ec61d4c3a187330e461c4c38186f30dc61b4c36186b30d461a4c34186730cc6194c32186330c46184c30185f30bc6174c2e185b30b46164c2c185730ac6154c2a185330a46144c28184f309c6134c26184b30946124c241847308c6114c22184330846104c20183f307c60f4c1e183b307460e4c1c1837 else 0x316c62d4c5a18b3316462c4c5818af315c62b4c5618ab315462a4c5418a7314c6294c5218a331446284c50189f313c6274c4e189b31346264c4c1897312c6254c4a189331246244c48188f311c6234c46188b31146224c441887310c6214c42188331046204c40187f30fc61f4c3e187b30f461e4c3c1877))))) else (if page < 30 then (if page < 25 then (if page < 22 then (if page < 21 then 0x31ec63d4c7a18f331e463c4c7818ef31dc63b4c7618eb31d463a4c7418e731cc6394c7218e331c46384c7018df31bc6374c6e18db31b46364c6c18d731ac6354c6a18d331a46344c6818cf319c6334c6618cb31946324c6418c7318c6314c6218c331846304c6018bf317c62f4c5e18bb317462e4c5c18b7 else 0x326c64d4c9a1933326464c4c98192f325c64b4c96192b325464a4c941927324c6494c92192332446484c90191f323c6474c8e191b32346464c8c1917322c6454c8a191332246444c88190f321c6434c86190b32146424c841907320c6414c82190332046404c8018ff31fc63f4c7e18fb31f463e4c7c18f7) else (if page < 23 then 0x32ec65d4cba197332e465c4cb8196f32dc65b4cb6196b32d465a4cb4196732cc6594cb2196332c46584cb0195f32bc6574cae195b32b46564cac195732ac6554caa195332a46544ca8194f329c6534ca6194b32946524ca41947328c6514ca2194332846504ca0193f327c64f4c9e193b327464e4c9c1937 else (if page < 24 then 0x336c66d4cda19b3336466c4cd819af335c66b4cd619ab335466a4cd419a7334c6694cd219a333446684cd0199f333c6674cce199b33346664ccc1997332c6654cca199333246644cc8198f331c6634cc6198b33146624cc41987330c6614cc2198333046604cc0197f32fc65f4cbe197b32f465e4cbc1977 else 0x33ec67d4cfa19f333e467c4cf819ef33dc67b4cf619eb33d467a4cf419e733cc6794cf219e333c46784cf019df33bc6774cee19db33b46764cec19d733ac6754cea19d333a46744ce819cf339c6734ce619cb33946724ce419c7338c6714ce219c333846704ce019bf337c66f4cde19bb337466e4cdc19b7))) else (if page < 27 then (if page < 26 then 0x347068dcd1b1a35346868ccd191a31346068bcd171a2d345868acd151a293450689cd131a253448688cd111a213440687cd0f1a1d3438686cd0d1a193430685cd0b1a153428684cd091a1134206838d069a0b34146824d041a07340c6814d021a0334046804d0019ff33fc67f4cfe19fb33f467e4cfc19f7 else 0x34f269e0d3b9a7634ea69d0d399a7234e269c0d379a6e34da69b0d359a6a34d269a0d339a6634ca6990d319a6234c26980d2f9a5e34ba6970d2d9a5a34b26960d2b9a5634aa6950d299a5234a26940d279a4e349a6930d259a4a34926920d239a46348a6910d219a4234826900d1f9a3d347868ecd1d1a39) else (if page < 28 then 0x35726ae0d5b9ab6356a6ad0d599ab235626ac0d579aae355a6ab0d559aaa35526aa0d539aa6354a6a90d519aa235426a80d4f9a9e353a6a70d4d9a9a35326a60d4b9a96352a6a50d499a9235226a40d479a8e351a6a30d459a8a35126a20d439a86350a6a10d419a8235026a00d3f9a7e34fa69f0d3d9a7a else (if page < 29 then 0x35f26be0d7b9af635ea6bd0d799af235e26bc0d779aee35da6bb0d759aea35d26ba0d739ae635ca6b90d719ae235c26b80d6f9ade35ba6b70d6d9ada35b26b60d6b9ad635aa6b50d699ad235a26b40d679ace359a6b30d659aca35926b20d639ac6358a6b10d619ac235826b00d5f9abe357a6af0d5d9aba else 0x36746ce4d9c1b37366c6cd4d9a1b3336646cc4d979b2e365a6cb0d959b2a36526ca0d939b26364a6c90d919b2236426c80d8f9b1e363a6c70d8d9b1a36326c60d8b9b16362a6c50d899b1236226c40d879b0e361a6c30d859b0a36126c20d839b06360a6c10d819b0236026c00d7f9afe35fa6bf0d7d9afa)))) else (if page < 35 then (if page < 32 then (if page < 31 then 0x36f46de4dbc1b7736ec6dd4dba1b7336e46dc4db81b6f36dc6db4db61b6b36d46da4db41b6736cc6d94db21b6336c46d84db01b5f36bc6d74dae1b5b36b46d64dac1b5736ac6d54daa1b5336a46d44da81b4f369c6d34da61b4b36946d24da41b47368c6d14da21b4336846d04da01b3f367c6cf4d9e1b3b else 0x37746ee4ddc1bb7376c6ed4dda1bb337646ec4dd81baf375c6eb4dd61bab37546ea4dd41ba7374c6e94dd21ba337446e84dd01b9f373c6e74dce1b9b37346e64dcc1b97372c6e54dca1b9337246e44dc81b8f371c6e34dc61b8b37146e24dc41b87370c6e14dc21b8337046e04dc01b7f36fc6df4dbe1b7b) else (if page < 33 then 0x37f46fe4dfc1bf737ec6fd4dfa1bf337e46fc4df81bef37dc6fb4df61beb37d46fa4df41be737cc6f94df21be337c46f84df01bdf37bc6f74dee1bdb37b46f64dec1bd737ac6f54dea1bd337a46f44de81bcf379c6f34de61bcb37946f24de41bc7378c6f14de21bc337846f04de01bbf377c6ef4dde1bbb else (if page < 34 then 0x387670e8e1c9c38386e70d8e1a9c34386670c8e189c30385e70b8e169c2c385670a8e149c28384e7098e129c2438467088e109c20383e7078e0e9c1c38367068e0c9c18382e7058e0a9c1438267048e089c10381e7038e069c0c38167028e049c08380e7014e021c0338047004e001bff37fc6ff4dfe1bfb else 0x38f671e8e3c9c7838ee71d8e3a9c7438e671c8e389c7038de71b8e369c6c38d671a8e349c6838ce7198e329c6438c67188e309c6038be7178e2e9c5c38b67168e2c9c5838ae7158e2a9c5438a67148e289c50389e7138e269c4c38967128e249c48388e7118e229c4438867108e209c40387e70f8e1e9c3c))) else (if page < 37 then (if page < 36 then 0x397a72f0e5d9cba397272e0e5b1cb5396872cce589cb0395e72b8e569cac395672a8e549ca8394e7298e529ca439467288e509ca0393e7278e4e9c9c39367268e4c9c98392e7258e4a9c9439267248e489c90391e7238e469c8c39167228e449c88390e7218e429c8439067208e409c8038fe71f8e3e9c7c else 0x39fc73f4e7e1cfb39f473e4e7c1cf739ec73d4e7a1cf339e473c4e781cef39dc73b4e761ceb39d473a4e741ce739cc7394e721ce339c47384e701cdf39bc7374e6e1cdb39b47364e6c1cd739ac7354e6a1cd339a47344e681ccf399c7334e661ccb39947324e641cc7398c7314e621cc339847304e5f9cbe) else (if page < 38 then 0x3a7e74f8e9e9d3c3a7674e8e9c9d383a6e74d8e9a9d343a6674c8e989d303a5e74b8e969d2c3a5674a8e949d283a4e7498e929d243a467488e909d203a3e7474e8e1d1b3a347464e8c1d173a2c7454e8a1d133a247444e881d0f3a1c7434e861d0b3a147424e841d073a0c7414e821d033a047404e801cff else (if page < 39 then 0x3afe75f8ebe9d7c3af675e8ebc9d783aee75d8eba9d743ae675c8eb89d703ade75b8eb69d6c3ad675a8eb49d683ace7598eb29d643ac67588eb09d603abe7578eae9d5c3ab67568eac9d583aae7558eaa9d543aa67548ea89d503a9e7538ea69d4c3a967528ea49d483a8e7518ea29d443a867508ea09d40 else 0x3b7e76f8ede9dbc3b7676e8edc9db83b6e76d8eda9db43b6676c8ed89db03b5e76b8ed69dac3b5676a8ed49da83b4e7698ed29da43b467688ed09da03b3e7678ece9d9c3b367668ecc9d983b2e7658eca9d943b267648ec89d903b1e7638ec69d8c3b167628ec49d883b0e7618ec29d843b067608ec09d80)))))) else (if page < 60 then (if page < 50 then (if page < 45 then (if page < 42 then (if page < 41 then 0x3bfe77f8efe9dfc3bf677e8efc9df83bee77d8efa9df43be677c8ef89df03bde77b8ef69dec3bd677a8ef49de83bce7798ef29de43bc67788ef09de03bbe7778eee9ddc3bb67768eec9dd83bae7758eea9dd43ba67748ee89dd03b9e7738ee69dcc3b967728ee49dc83b8e7718ee29dc43b867708ee09dc0 else 0x3c827900f1f9e3e3c7a78f0f1d9e3a3c7278e0f1b9e363c6a78d0f199e323c6278c0f179e2e3c5a78b0f159e2a3c5278a0f139e263c4a7890f111e203c3e7878f0e9e1c3c367868f0c9e183c2e7858f0a9e143c267848f089e103c1e7838f069e0c3c167828f049e083c0e7818f029e043c067808f009e00) else (if page < 43 then 0x3d047a04f401e7f3cfc79f4f3e1e7b3cf479e4f3c1e773cec79d4f3a1e733ce479c4f381e6f3cdc79b4f361e6b3cd479a4f341e673ccc7994f321e633cc47984f301e5f3cbc7974f2e1e5b3cb47964f2c1e573cac7954f2a1e533ca47944f281e4f3c9c7934f261e4b3c947924f241e473c8c7914f221e42 else (if page < 44 then 0x3d847b04f601ebf3d7c7af4f5e1ebb3d747ae4f5c1eb73d6c7ad4f5a1eb33d647ac4f581eaf3d5c7ab4f561eab3d547aa4f541ea73d4c7a94f521ea33d447a84f501e9f3d3c7a74f4e1e9b3d347a64f4c1e973d2c7a54f4a1e933d247a44f481e8f3d1c7a34f461e8b3d147a24f441e873d0c7a14f421e83 else 0x3e067c08f809f003dfe7bf8f7e9efc3df67be8f7c9ef83dee7bd8f7a9ef43de67bc8f789ef03dde7bb8f769eec3dd67ba8f749ee83dce7b98f729ee43dc67b88f709ee03dbe7b74f6e1edb3db47b64f6c1ed73dac7b54f6a1ed33da47b44f681ecf3d9c7b34f661ecb3d947b24f641ec73d8c7b14f621ec3))) else (if page < 47 then (if page < 46 then 0x3e8c7d14fa21f433e847d04fa01f3f3e7c7cf4f9e1f3b3e747ce4f9c1f373e6c7cd4f9a1f333e647cc4f981f2f3e5c7cb4f961f2b3e547ca4f941f273e4c7c94f921f233e447c84f901f1f3e3c7c74f8e1f1b3e347c64f8c1f173e2c7c54f8a1f133e247c44f881f0f3e1c7c34f861f0b3e107c1cf829f04 else 0x3f0e7e18fc29f833f047e04fc01f7f3efc7df4fbe1f7b3ef47de4fbc1f773eec7dd4fba1f733ee47dc4fb81f6f3edc7db4fb61f6b3ed47da4fb41f673ecc7d94fb21f633ec47d84fb01f5f3ebc7d74fae1f5b3eb47d64fac1f573eac7d54faa1f533ea47d44fa81f4f3e9c7d34fa61f4b3e947d24fa41f47) else (if page < 48 then 0x3f8e7f18fe29fc43f867f08fe09fc03f7e7ef8fde9fbc3f767ee8fdc9fb83f6e7ed8fda9fb43f667ec8fd89fb03f5e7eb8fd69fac3f567ea8fd49fa83f4e7e98fd29fa43f467e88fd09fa03f3e7e78fce9f9c3f367e68fcc9f983f2e7e58fca9f943f267e48fc89f903f1e7e38fc69f8c3f167e28fc49f88 else (if page < 49 then 0x40128021003a006400a8011001a00240028000fff9ffe3ffa7ff0ffd9ffa3ff27fe0ffb9ff63fe87fccff91ff13fe07fbcff71fed3fd87facff51fe93fd07f9cff29fe43fc67f88ff09fe03fbe7f78fee9fdc3fb67f68fec9fd83fae7f58fea9fd43fa67f48fe89fd03f9e7f38fe69fcc3f967f28fe49fc8 else 0x40928121023a046408a8111021a0424082810101fa03e407a80f101da03a407280e101ba036406a80d1019a032406280c1017a02e405a80b1015a02a405280a1013a026404a8091011a0224042808100fa01e403a807100da01a4032806100ba016402a8051009a01240228041007a00e401a8031005a00a)))) else (if page < 55 then (if page < 52 then (if page < 51 then 0x411482250442087410c8215042208341048205040207f40fc81f503e207b40f481e503c207640ea81d1039a07240e281c1037a06e40da81b1035a06a40d281a1033a06640ca8191031a06240c2818102fa05e40ba817102da05a40b2816102ba05640aa8151029a05240a28141027a04e409a8131025a04a else 0x4196832506420c7418c831506220c34184830506020bf417c82f505e20bb417482e505c20b7416c82d505a20b3416482c505820af415c82b505620ab415482a505420a7414c829505220a341448285050209f413c827504e209b4134826504c2097412c825504a209341248245048208f411c8235046208b) else (if page < 53 then 0x42168429084a108420e8419082a10442068409080a10041fe83f907ea0fc41f683e907ca0f841ee83d907aa0f441e683c9078a0f041de83b9076a0ec41d683a9074a0e841ce8399072a0e441c68389070a0e041be837906ea0dc41b6836906ca0d841ae835906aa0d441a68349068a0d0419e8339066a0cc else (if page < 54 then 0x4298852d0a521494290851d0a321454288850d0a12141428084fd09f213d427884ed09d2139427084dd09b2135426884cd0992131426084bd097212d425884ad09521294250849d092a12442468489090a120423e847908ea11c4236846908ca118422e845908aa11442268449088a110421e8439086a10c else 0x431a86310c5a18a431286210c3a186430a86110c1a182430286010bfa17e42fa85f10bda17a42f285e10bba17642ea85d10b9a17242e285c10b7a16e42da85b10b5a16a42d285a10b3a16642ca85910b1a16242c285810afa15e42ba85710ada15a42b285610aba15642aa85510a9a15242a285410a7a14e))) else (if page < 57 then (if page < 56 then 0x439a87310e5a1ca439287210e3a1c6438a87110e1a1c2438287010dfa1be437a86f10dda1ba437286e10dba1b6436a86d10d9a1b2436286c10d7a1ae435a86b10d5a1aa435286a10d3a1a6434a86910d1a1a2434286810cfa19e433a86710cda19a433286610cba196432a86510c9a192432286410c7a18e else 0x441a8831105a20a44128821103a206440a8811101a202440288010ffa1fe43fa87f10fda1fa43f287e10fba1f643ea87d10f9a1f243e287c10f7a1ee43da87b10f5a1ea43d287a10f3a1e643ca87910f1a1e243c287810efa1de43ba87710eda1da43b287610eba1d643aa87510e9a1d243a287410e7a1ce) else (if page < 58 then 0x449a8931125a24a44928921123a246448a8911121a2424482890111fa23e447a88f111da23a447288e111ba236446a88d1119a232446288c1117a22e445a88b1115a22a445288a1113a226444a8891111a2224442888110fa21e443a887110da21a4432886110ba216442a8851109a21244228841107a20e else (if page < 59 then 0x451e8a39146a28c45168a29144a288450e8a19142a28445068a09140a28044fe89f913ea27c44f689e913ca27844ee89d913aa27444e689c9138a27044de89b9136a26c44d689a9134a26844ce8999132a26444c68985130225e44ba897112da25a44b2896112ba25644aa8951129a25244a28941127a24e else 0x45a08b3d16722cd45988b2d16522c945908b1d16322c545888b0d16122c145808afd15f22bd45788aed15d22b945708add15b22b545688acd15922b145608abd15722ad45588aad15522a945508a9d15322a545488a8d15122a145408a7914ea29c45368a6914ca298452e8a5914aa29445268a49148a290))))) else (if page < 70 then (if page < 65 then (if page < 62 then (if page < 61 then 0x46248c45188230f461c8c35186230b46148c251842307460c8c15182230346048c0518022ff45fc8bf517e22fb45f48be517c22f745ec8bd517a22f345e48bc517822ef45dc8bb517622eb45d48ba517422e745cc8b9517222e345c48b8116fa2de45ba8b7116da2d945b08b5d16b22d545a88b4d16922d1 else 0x46a48d451a8234f469c8d351a6234b46948d251a42347468c8d151a2234346848d051a0233f467c8cf519e233b46748ce519c2337466c8cd519a233346648cc5198232f465c8cb5196232b46548ca51942327464c8c95192232346448c85190231f463c8c7518e231b46348c6518c2317462c8c5518a2313) else (if page < 63 then 0x472e8e591caa39447268e491c8a390471e8e391c6a38c47168e291c4a388470e8e191c2a38447068dfd1bf237d46f88ded1bd237946ee8dd91baa37446e68dc91b8a37046de8db91b6a36c46d68da91b4a36846ce8d991b2a36346c48d851b0235f46bc8d751ae235b46b48d651ac235746ac8d551aa2353 else (if page < 64 then 0x47b88f6d1ed23d947b08f5d1eb23d547a88f4d1e923d147a08f3d1e723cd47988f2d1e523c9478e8f191e2a3c347848f051e023bf477c8ef51de23bb47728ee11dba3b6476a8ed11d9a3b247628ec11d7a3ae475a8eb11d5a3aa47528ea11d3a3a6474a8e911d1a3a247408e7d1cf239d47388e6d1cd2399 else 0x483e907920ea41c4836906920ca418482e905920aa41448269049208a410481e9035206240b48149021203a406480a9011201a402480290011ff23fd47f88fed1fd23f947f08fdd1fb23f547e88fcd1f923f147e08fbd1f723ed47d88fad1f523e947d08f9d1f323e547c88f8d1f123e147c08f7d1ef23dd))) else (if page < 67 then (if page < 66 then 0x48ca9191231a46248c2918122fa45e48ba917122da45a48ac915522a245348a49145228244f489c9135226244b489491252242447488c9115222244348849105220243f487c90f521e243b487490e121ba436486a90c9218a430485e90b9216a42c485690a9214a428484e9099212a42448469089210a420 else 0x495292a1253a4a6494a9291251a4a24942928124fa49e493a927124da49a4932926124ba496492a925124924914920923d247248d4918922d244a488490c9215242248349049205240247f48fc91f523e247b48f491e523c247748ec91d523a247348e491c5238246f48dc91b5236246b48d491a1233a466) else (if page < 68 then 0x49e093bd27724ed49d893ad27524e949d0939d27324e549c8938d27124e149c0937d26f24dd49b8936d26d24d849ae935926aa4d349a29341267a4ce499a9331265a4ca4992931d26324c54988930d26124c0497e92f925ea4bc497692e925ca4b8496e92d925aa4b2496292c1257a4ae495a92b1255a4aa else (if page < 69 then 0x4a6094bd297252d4a5894ad29525294a50949d29325254a48948d29125214a40947d28f251d4a38946d28d25194a30945d28b25154a28944d28925114a20943d287250d4a18942d28525094a10941d28325054a08940d28125014a0093fd27f24fd49f893ed27d24f949f093dd27b24f549e893cd27924f1 else 0x4ae095bd2b7256d4ad895ad2b525694ad0959d2b325654ac8958d2b125614ac0957d2af255d4ab8956d2ad25594ab0955d2ab25554aa8954d2a925514aa0953d2a7254d4a98952d2a525494a90951d2a325454a88950d2a125414a8094fd29f253d4a7894ed29d25394a7094dd29b25354a6894cd2992531)))) else (if page < 75 then (if page < 72 then (if page < 71 then 0x4b6096bd2d725ad4b5896ad2d525a94b50969d2d325a54b48968d2d125a14b40967d2cf259d4b38966d2cd25994b30965d2cb25954b28964d2c925914b20963d2c7258d4b18962d2c525894b10961d2c325854b08960d2c125814b0095fd2bf257d4af895ed2bd25794af095dd2bb25754ae895cd2b92571 else 0x4be097bd2f725ed4bd897ad2f525e94bd0979d2f325e54bc8978d2f125e14bc0977d2ef25dd4bb8976d2ed25d94bb0975d2eb25d54ba8974d2e925d14ba0973d2e725cd4b98972d2e525c94b90971d2e325c54b88970d2e125c14b8096fd2df25bd4b7896ed2dd25b94b7096dd2db25b54b6896cd2d925b1) else (if page < 73 then 0x4c6098bd317262d4c5898ad31526294c50989d31326254c48988d31126214c40987d30f261d4c38986d30d26194c30985d30b26154c28984d30926114c20983d307260d4c18982d30526094c10981d30326054c08980d30126014c0097fd2ff25fd4bf897ed2fd25f94bf097dd2fb25f54be897cd2f925f1 else (if page < 74 then 0x4ce299bd337266d4cd899ad33526694cd0999d33326654cc8998d33126614cc0997d32f265d4cb8996d32d26594cb0995d32b26554ca8994d32926514ca0993d327264d4c98992d32526494c90991d32326454c88990d32126414c8098fd31f263d4c7898ed31d26394c7098dd31b26354c6898cd3192631 else 0x4d629ac1357a6ae4d5a9ab1355a6aa4d529aa1353a6a64d4a9a91351a6a24d429a8134fa69e4d3a9a7134da69a4d329a6134ba6964d2a9a51349a6924d229a41347a68e4d1a9a31345a68a4d129a21343a6864d0a9a11341a6824d029a0133fa67e4cfa99f133da67a4cf299e133ba6764cea99d1339a672))) else (if page < 78 then (if page < 76 then 0x4df69be537c26f74dec9bd537926f14de09bbd37726ed4dd89bad37526e94dce9b9537226e34dc49b8537026de4dba9b7136da6d94db09b5936aa6d44da69b49368a6d04d9e9b39366a6cc4d969b29364a6c84d8e9b19362a6c44d869b0536026bf4d7c9af535e26bb4d749ae535c26b74d6c9ad535a26b3 else (if page < 77 then 0x4e889d0d3a127414e809cfd39f273d4e789ced39d27394e709cd939aa7344e669cc9398a72f4e5c9cb539527294e509c9d39327254e469c85390271f4e3c9c7538e271b4e349c6538c27174e2c9c51389a7124e229c41387a70e4e1a9c31385a70a4e129c21383a7064e0a9c11381a7014e009bfd37f26fd else 0x4f429e793cda79a4f329e613cba7944f249e353c527884f0e9e153c127804efc9df53be277b4ef49de53bc27774eec9dd53ba27704edc9db53b6276b4ed49da53b3a7654ec69d893b0a7604ebe9d793aea75c4eb69d693aca7564eaa9d513a9a7524ea09d3d3a7274d4e989d2d3a527494e909d1d3a32745)) else (if page < 79 then 0x501aa03140328055008a00540027fe4ffa9ff13fd27f94ff09fd93faa7f44fe69fc93f8a7f04fde9fa93f427e34fc29f753ec27d74fac9f493e827ce4f9a9f313e5a7ca4f929f213e3a7c64f8a9f113e127c04f7e9ef93dea7bc4f769ee93dca7b84f6c9ed13d9a7b14f609ebd3d627ab4f4e9e993d2a7a3 else (if page < 80 then 0x539ca8455dbadcd5c2ea5415f330d961b0aa1d5f7b0f95ef6aa8d540af2e5e72c4014f3b0e25614af2185bae155222c3f546a30d06204c589774b10a5b30ae3d52e2c145f04bda94682deb5786a4bd4462e3661aca73d832b02451c4ac09580aa8c5fa6b101891a97b5c5eba218a1ac516010a0614092811 else 0x5818c37973f2d47543aad316f4ab9056fead815aeab2253c4c31d655a9706208c2b14e52eb15a92ad557f1af145cbab7d98492fe85850bb4171aaa895528a349492ac195556aca97c7b0ad51bea87152aa94453f8c3215d6aa0457a6a8594782f4e61a8abbd881b0e757f8a5097cd2b695570ab69811aac7)))))))
  (v >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := outDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet) i)
noncomputable def outRhs (i : Nat) : Nat :=
  let r := outRef i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r)
  else if r<10366 then prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet) (r-5054)) else get4 s27 (r-10366)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg1 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg2 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg3 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg4 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg5 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg6 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg7 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg8 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg9 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg10 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg11 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg12 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg13 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg14 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg15 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg16 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg17 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg18 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg19 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg20 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg21 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg22 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg23 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg24 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg25 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg26 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg27 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg28 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg29 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg30 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg31 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg32 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg33 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg34 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg35 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg36 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg37 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg38 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg39 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg40 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg41 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg42 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg43 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg44 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg45 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg46 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg47 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg48 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg49 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg50 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg51 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg52 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg53 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg54 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg55 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg56 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg57 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg58 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg59 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg60 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg61 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg62 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg63 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg65 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg66 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg67 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg68 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg69 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg70 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg71 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg72 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg73 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg74 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg75 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg76 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg77 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg78 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg79 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg80 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outEq (i : Nat) (hi : i<5184) : wantedMask i=outRhs i := by
  by_cases he0_40 : i<2560
  · by_cases he0_20 : i<1280
    · by_cases he0_10 : i<640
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
        · by_cases he5_7 : i<448
          · by_cases he5_6 : i<384
            · have h := outPg5 ⟨i-320,by omega⟩
              rw [show 320+(i-320)=i by omega] at h
              exact h
            · have h := outPg6 ⟨i-384,by omega⟩
              rw [show 384+(i-384)=i by omega] at h
              exact h
          · by_cases he7_8 : i<512
            · have h := outPg7 ⟨i-448,by omega⟩
              rw [show 448+(i-448)=i by omega] at h
              exact h
            · by_cases he8_9 : i<576
              · have h := outPg8 ⟨i-512,by omega⟩
                rw [show 512+(i-512)=i by omega] at h
                exact h
              · have h := outPg9 ⟨i-576,by omega⟩
                rw [show 576+(i-576)=i by omega] at h
                exact h
      · by_cases he10_15 : i<960
        · by_cases he10_12 : i<768
          · by_cases he10_11 : i<704
            · have h := outPg10 ⟨i-640,by omega⟩
              rw [show 640+(i-640)=i by omega] at h
              exact h
            · have h := outPg11 ⟨i-704,by omega⟩
              rw [show 704+(i-704)=i by omega] at h
              exact h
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
        · by_cases he15_17 : i<1088
          · by_cases he15_16 : i<1024
            · have h := outPg15 ⟨i-960,by omega⟩
              rw [show 960+(i-960)=i by omega] at h
              exact h
            · have h := outPg16 ⟨i-1024,by omega⟩
              rw [show 1024+(i-1024)=i by omega] at h
              exact h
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
    · by_cases he20_30 : i<1920
      · by_cases he20_25 : i<1600
        · by_cases he20_22 : i<1408
          · by_cases he20_21 : i<1344
            · have h := outPg20 ⟨i-1280,by omega⟩
              rw [show 1280+(i-1280)=i by omega] at h
              exact h
            · have h := outPg21 ⟨i-1344,by omega⟩
              rw [show 1344+(i-1344)=i by omega] at h
              exact h
          · by_cases he22_23 : i<1472
            · have h := outPg22 ⟨i-1408,by omega⟩
              rw [show 1408+(i-1408)=i by omega] at h
              exact h
            · by_cases he23_24 : i<1536
              · have h := outPg23 ⟨i-1472,by omega⟩
                rw [show 1472+(i-1472)=i by omega] at h
                exact h
              · have h := outPg24 ⟨i-1536,by omega⟩
                rw [show 1536+(i-1536)=i by omega] at h
                exact h
        · by_cases he25_27 : i<1728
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
      · by_cases he30_35 : i<2240
        · by_cases he30_32 : i<2048
          · by_cases he30_31 : i<1984
            · have h := outPg30 ⟨i-1920,by omega⟩
              rw [show 1920+(i-1920)=i by omega] at h
              exact h
            · have h := outPg31 ⟨i-1984,by omega⟩
              rw [show 1984+(i-1984)=i by omega] at h
              exact h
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
            · by_cases he38_39 : i<2496
              · have h := outPg38 ⟨i-2432,by omega⟩
                rw [show 2432+(i-2432)=i by omega] at h
                exact h
              · have h := outPg39 ⟨i-2496,by omega⟩
                rw [show 2496+(i-2496)=i by omega] at h
                exact h
  · by_cases he40_60 : i<3840
    · by_cases he40_50 : i<3200
      · by_cases he40_45 : i<2880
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
            · by_cases he48_49 : i<3136
              · have h := outPg48 ⟨i-3072,by omega⟩
                rw [show 3072+(i-3072)=i by omega] at h
                exact h
              · have h := outPg49 ⟨i-3136,by omega⟩
                rw [show 3136+(i-3136)=i by omega] at h
                exact h
      · by_cases he50_55 : i<3520
        · by_cases he50_52 : i<3328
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
        · by_cases he55_57 : i<3648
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
    · by_cases he60_70 : i<4480
      · by_cases he60_65 : i<4160
        · by_cases he60_62 : i<3968
          · by_cases he60_61 : i<3904
            · have h := outPg60 ⟨i-3840,by omega⟩
              rw [show 3840+(i-3840)=i by omega] at h
              exact h
            · have h := outPg61 ⟨i-3904,by omega⟩
              rw [show 3904+(i-3904)=i by omega] at h
              exact h
          · by_cases he62_63 : i<4032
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
        · by_cases he65_67 : i<4288
          · by_cases he65_66 : i<4224
            · have h := outPg65 ⟨i-4160,by omega⟩
              rw [show 4160+(i-4160)=i by omega] at h
              exact h
            · have h := outPg66 ⟨i-4224,by omega⟩
              rw [show 4224+(i-4224)=i by omega] at h
              exact h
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
      · by_cases he70_75 : i<4800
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
            · by_cases he73_74 : i<4736
              · have h := outPg73 ⟨i-4672,by omega⟩
                rw [show 4672+(i-4672)=i by omega] at h
                exact h
              · have h := outPg74 ⟨i-4736,by omega⟩
                rw [show 4736+(i-4736)=i by omega] at h
                exact h
        · by_cases he75_78 : i<4992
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

end CollectiveLeaf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  unfold OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2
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
