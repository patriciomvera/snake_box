import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
def prevDec (w : Nat) : Nat := (List.range 38).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
def refAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x3740dc036c0da03640d8035c0d603540d403480d0033c0ce03300cb03180c5030c0c002fc0ba02bc0ae029c0a402880a1026809502500930248091024008b02280890220087021806c019c05a012c04a01240470118044010403f00f803d00f003b00b0024006c01a00640180058014 else (if page < 2 then 0x654194064c192064418e062c18805fc17b05d017305c81640584160057815d053c14e053414c052c14505101430508141050013f04f813d04ec13a04e413804dc13504d013104c012e04b412c04a812704981250490123043410c042c10a04241080414104040c10204040ff03a00e6 else 0x954253094823f08f023b08e823808dc23208bc226087021b0864218084420e083420b0828208080c202080420007fc1fe07f41fa07e41f807dc1f607d41f307c81f107c01ef07b41ec07ac1ea07a41e5078c1e1072c1c9071c1c6070c1c006fc1be06c41ac06941a3068819a065c196)) else (if page < 4 then 0xb4c2d20b442d00b3c2ce0b342cc0b2c2ca0b242c80b1c2c60b142c40afc2b60ad42b30ac82b10ac02af0ab82ad0ab02ab0aa82a80a982a50a902a30a882a10a8029f0a7829d0a682980a5c2960a5428d0a2027009bc26e09b426909a02670994263098025e097425c096c25a0964258 else (if page < 5 then 0xecc3b00eb83ac0eac3aa0ea439e0e703990e603940e2c38a0e243880e1c3860de03750dc036d0db036b0d4c3510d4034f0d3834d0ccc3320cc43280c9c3250c903060c143040c0c3020c043000bf82fd0bf02fb0be82f90be02f40bb42ea0b9c2e30b882df0b782db0b5c2d60b542d4 else 0x11ec47a11e447811d047211684591150452113c44c1128448111444310fc43b10e843810dc43510cc42c10ac41b105840c102c40a10244080ff03fb0fe83f90fe03f70fd83f50fd03f30fc83f00f8c3e10f703d90f603d70f583d40f4c3d00f383cb0f203c70f003bc0ee43b70ed83b4))) else (if page < 9 then (if page < 7 then 0x147c51e147451c146c51914605171458515144c512143c50d143050b14285091420507141850514104f213c44ee13b44ec13ac4ea13a44e8139c4e413884ca13244c613144c213044c012f84bd12ec4ba12e44b712d84b512d04b312c84af12b04a0125848e1224488120c47e11f447c else (if page < 8 then 0x192c648191c63318c863118c062f18b862d18b062b18a862918a062618905f717d85f517d05f317c85ef16d85b516d05b316c85b116b85ac16ac5a916a059616545931644590163c58d163058b15fc57b15e457815dc57615d457315a854014f853c14e853814bc52b14a4528148c522 else 0x1b646d71b446cc1b2c6c81b146be1aec6b91adc6b61ad06b31ac86b11aa86a81a9c6961a506931a4068f1a246881a146841a0c68119f067719d467419c867019bc66e19b066b19a06651990663198465f197865d197065b19686591960657195865519506531948651194064f193464c)) else (if page < 11 then (if page < 10 then 0x1dfc77e1de47771dd87691d887611d8075f1d7875d1d587551d3c7341cbc72a1ca47281c9c7261c947241c8c7201c7c71e1c7471c1c687191c607171c587151c507131c4470b1c287091c1c7061c147021c006fe1bd86f21bc46f01bbc6ee1bb46ec1ba06e71b986e31b886e11b806de else 0x1fe47f81fdc7f51fd07f31fc87f11fc07ef1fb87ec1fac7ea1fa47e61f947e21f747dc1f6c7da1f647d81f5c7d61f547d41f4c7d21f447d01f387cd1f307cb1f287c91f207c71f187c51f107c31ef87ba1ee479f1e7879b1e5c7961e547941e4078e1e2c78a1e247881e147841e0c782) else (if page < 12 then 0x2544950253c94e253492f24b492c24ac92a247891d247091b24689192460917244c912240490023ec8fa23e48f823d88f523b48e623948e4238c8e223848e023688622184860217c82b20a882920a0827209882520908232084820207c81d20688172058814203880720087fd1fec7fa else 0x2828a092820a072818a042808a0127f89fa27e09f627d49ee27b49ec27889df27749db27649d8275c9d627549d427489ce26f89b926e09b726d89b526c09ad26b09ab26a89a5268099f267899d267099b26689982658994264c97c25c496e25b096a2598964258c95e256c9582558954)))) else (if page < 20 then (if page < 16 then (if page < 14 then 0x29d0a7329c8a7129c0a6f29b8a6c29aca6a29a4a682998a64298ca622980a5c296ca5a2944a4f2934a4c2918a45290ca422904a4028fca3d28f0a3b28e8a3928e0a3728d8a3528cca3228c4a3028bca2e28b0a2b28a4a28289ca232880a1e2874a1b2860a162850a10283ca0e2834a0c else (if page < 15 then 0x510143f50f143350b5428509d4265095424508d41850514135049411504140f503940d503140b50054004ffd3f64fd13f34fc93f14fb53e64288c8131fcc7d31ecc7931dcc69316cc4b30e4c263044bfb2e5cb752d4caab2a3ca8e2a34a8c2a2ca8a2a24a872a18a852a10a8029fca7e else 0x57555d457395cd57295c457055b956cd5b156c15aa55f557555bd55c555554e551553a54e553754d5531542d50a542550853fd4e953a14e753994e5538d4e2534d4d253454d053214c753194c552f94a9528d4a1527d49c526d47c51ed47951d946051794595161457515944b5125447)) else (if page < 18 then (if page < 17 then 0x5bfd6f35bc96ef5bb16e55b896dd5b696d75b516d15b416cd5b296c95b216c55b116c35af96ba5ae56b85ad56b45ac169a5a3d6895a1968359f967c59e967959dd67159b965e595d64c5929648591d646591563258c562e58b162a58a16275875604580960157f15ec57995df57695d9 else 0x611184360fd83e60f583c60ed8276095820607181660457fb5fd97f15fb97e65f957e35f757db5f697c45f057be5e9d7a15e7d79b5e457905e357895dd976c5dad7665d897545d1d7425cdd7335cc172f5c957245c7571a5c657145c4d70e5c3570b5c297095c217045c0d7025c05700) else (if page < 19 then 0x67999e167759dc67659cc66d19b366b59aa668199d660197b65c996265359486515943650193c64e192964a19216469919646190663f18f963d58f463c18ef63b98e463858dd63718da63358bc62ed8aa629189c6251893620d88161d586a617985961618536149851612d84a611d846 else 0x6cadb296c95b206c75b1c6c6db1a6c4db0d6c2db0a6c25b086bf5af86bb9aed6ba9ac46ad9aae6a59a956a4da926a2da7b69c5a6b69a5a666995a636989a616981a5d6971a5b6951a50693da4e6915a4268e9a3568bda286891a236889a20686da166839a0d6819a0067e59f167b19eb))) else (if page < 23 then (if page < 21 then 0x7449d117435d0873b1cc97249c917239c8c7215c5e7145c4f7131c4370f9c2f70b1c267095c13703dc0b7029c09701dc027001bfb6fe5bf86fb5be86f81bdb6f45bce6ee1bb66ec1baf6ea5ba76e99ba56e85ba06e6db966dc1b6f6da9b676d99b606d49b4d6d19b456d09b3c6cddb32 else (if page < 22 then 0x7781ddd774ddcb7721dbe76f5dbc76e5db676d5db376c1dac76addaa769dda5767dd9e7665d98764dd8f75fdd7e75f5d7c75edd7475cdd7175bdd6e75b5d6c75add667585d60757dd5d7565d58755dd567551d50753dd4474c5d3074b5d2a74a1d257481d1f7479d1d746dd187455d13 else 0x7e6df997e3df8d7e25f837e09f807dfdf7e7df5f7c7dedf767db5f6a7d9df5a7d61f507d3df4c7cedf357cc9f307cbdf2d7c9df237c4df057c11ef97b81edf7b79edb7b65ec87af1ead7a1de7e79f5e7379c9e7079bde6e7989e577919e447905e3978ade257891e227815e0377fddf3)) else (if page < 25 then (if page < 24 then 0x869a194864e191861a17f85d61708562147850213e84ee13884a610383020bd82ee0b382a209f826e097825a092824208f823608c821a069819e03880c202d80a601d805600d803200a7fcdfec7f85fd17f09fc17ef9fbd7ee1fb77ed5fae7eb5fac7ea9fa97e9dfa47e89fa17e79f9c else 0x8f563d48f123bb8eb23a98e9639c8dda3758dae3638d663588d5a3538d3e34d8d3234a8d1e3468d163428cfa3358cb232a8c863208c5a30e8bd62ee8b9e2dc8b362be8ae22b58ad22978a562928a0627289c224e890e24188de229889a21a8866209881620188021f2874e1cd87261b8) else (if page < 26 then 0x93ea4f193624d593524ce931e4c5930e4bc92ea4b892de4b692d64b392be4a9929a4a3928a49e9266497925a492921e48691fa47c91ee47991da47591ce46b919a45a91664519132443910643e90f642f90b242b908e416904640c902a4078ff63fb8fea3f08fbe3ed8f763db8f623d6 else 0x269b99d663698d663398c261f97ea5f497ce5f297b65df975e5d297365c396f659f967a598964658b962657f95ee57695d657395ca56b95aa560957e55d957255a9566553954254e953654c951e543950a53f94f653c94ee53694a651f943e508940a4ff)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def rhs (i : Nat) : Nat :=
  let r := refAt i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r) else prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet) (r-5054))

noncomputable def seedValue (i : Nat) : Nat := rhs (if i<1721 then i else 0)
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
theorem inPg0 : ∀ i : Fin 64, refAt (0+i.val)<9884 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg1 : ∀ i : Fin 64, refAt (64+i.val)<9884 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg2 : ∀ i : Fin 64, refAt (128+i.val)<9884 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg3 : ∀ i : Fin 64, refAt (192+i.val)<9884 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg4 : ∀ i : Fin 64, refAt (256+i.val)<9884 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg5 : ∀ i : Fin 64, refAt (320+i.val)<9884 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg6 : ∀ i : Fin 64, refAt (384+i.val)<9884 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg7 : ∀ i : Fin 64, refAt (448+i.val)<9884 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg8 : ∀ i : Fin 64, refAt (512+i.val)<9884 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg9 : ∀ i : Fin 64, refAt (576+i.val)<9884 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg10 : ∀ i : Fin 64, refAt (640+i.val)<9884 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg11 : ∀ i : Fin 64, refAt (704+i.val)<9884 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg12 : ∀ i : Fin 64, refAt (768+i.val)<9884 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg13 : ∀ i : Fin 64, refAt (832+i.val)<9884 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg14 : ∀ i : Fin 64, refAt (896+i.val)<9884 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg15 : ∀ i : Fin 64, refAt (960+i.val)<9884 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg16 : ∀ i : Fin 64, refAt (1024+i.val)<9884 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg17 : ∀ i : Fin 64, refAt (1088+i.val)<9884 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg18 : ∀ i : Fin 64, refAt (1152+i.val)<9884 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg19 : ∀ i : Fin 64, refAt (1216+i.val)<9884 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg20 : ∀ i : Fin 64, refAt (1280+i.val)<9884 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg21 : ∀ i : Fin 64, refAt (1344+i.val)<9884 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg22 : ∀ i : Fin 64, refAt (1408+i.val)<9884 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg23 : ∀ i : Fin 64, refAt (1472+i.val)<9884 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg24 : ∀ i : Fin 64, refAt (1536+i.val)<9884 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg25 : ∀ i : Fin 64, refAt (1600+i.val)<9884 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg26 : ∀ i : Fin 57, refAt (1664+i.val)<9884 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inEq (i : Nat) (hi : i<1721) : refAt i<9884 := by
  by_cases he0_13 : i<832
  · by_cases he0_6 : i<384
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
      · by_cases he3_4 : i<256
        · have h := inPg3 ⟨i-192,by omega⟩
          rw [show 192+(i-192)=i by omega] at h
          exact h
        · by_cases he4_5 : i<320
          · have h := inPg4 ⟨i-256,by omega⟩
            rw [show 256+(i-256)=i by omega] at h
            exact h
          · have h := inPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
    · by_cases he6_9 : i<576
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
  · by_cases he13_20 : i<1280
    · by_cases he13_16 : i<1024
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
      · by_cases he16_18 : i<1152
        · by_cases he16_17 : i<1088
          · have h := inPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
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
    · by_cases he20_23 : i<1472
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
      · by_cases he23_25 : i<1600
        · by_cases he23_24 : i<1536
          · have h := inPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedOk (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 4830, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet) j))) (i : Nat) (iok : i<1721) : Sat f (rhs i) := by
  have e := inEq i iok
  unfold rhs
  split
  · exact hr _ (by assumption)
  · exact hi _ (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem seedInit (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 4830, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet) j))) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  split
  · exact seedOk f hr hi _ (by assumption)
  · exact seedOk f hr hi 0 (by decide)

def p0 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 129412276049746657 213541344889477842 100981190376097842 242318578181671190) (.w4 59184221990094221 45248668076153170 95634037594066498 131804624467987958)) (.seq (.w4 129412276044235938 40609960760285906 227080197340338670 140808275978557110) (.w4 240736243435247150 237217209309662786 140389924700360302 129412276044238498))) (.seq (.seq (.w4 242598137604676306 213572924661630973 69179852358881398 63967149177768858) (.w4 81846243359263562 137152872221317866 135745454435667498 82826621205941726)) (.seq (.w4 66641200122627990 129130504668384782 129832225059969762 180499215567755230) (.w4 136167654017272806 242600091920698974 72694101973862397 101405146442434330)))) (.seq (.seq (.seq (.w4 135886174843770806 57356300213522194 197954404877927422 220184240948186694) (.w4 70024277249166850 64248830342530990 101404463533590298 135886183302105926)) (.seq (.w4 140671086234373934 136167473624059798 126456479655464542 128145264923971122) (.w4 44826640416545523 203723555483353342 124203086303659006 136730994884156146))) (.seq (.seq (.w4 129552884683971158 126460005719150366 81842614075199026 57356300240653786) (.w4 223139526191553006 45392137229107562 81846256269332826 129978309790863110)) (.seq (.w4 124767737075011486 65515386113165694 242142789465737062 214980475627834930) (.seq (.w4 126878691998897230 107177105752397982 102813225857781538 241579848114835230) (.w4 130224768973082378 61997782276572750 48484277525320963 353804419008430)))))) (.seq (.seq (.seq (.seq (.w4 134618489297374026 189791884122328522 108442416049751302 242566835989974546) (.w4 129978309782603490 131804675917418398 102813225732475262 129552820177276430)) (.seq (.w4 110977091078393354 135464009497515018 126037793254084382 101936529616735830) (.w4 184297860661577514 124201046193935918 494078137927010 130253926363240934))) (.seq (.seq (.w4 237217162057026570 140389920405393006 129831606583494830 182894926798065250) (.w4 136870478211255378 241579848111165194 69178571330653694 48486025506652358)) (.seq (.w4 242281083094503374 62705670196363278 114353184323077554 84518486223556138) (.w4 242565040634271690 140671086234373894 124908805275717410 65515892919306622)))) (.seq (.seq (.seq (.w4 126596508386264934 129552820177275098 110977091078393354 135464009497515018) (.w4 126037793254084382 128565948389956335 63966595178891282 59183208555813346)) (.seq (.w4 242420338950079686 130254111046834662 214279592860781746 135886174739567582) (.w4 136308224095358738 82826621212364686 147143077803526510 41731098514230122))) (.seq (.seq (.w4 110977091078393450 135464009497515018 129412276044238334 139267134339095250) (.w4 156260336833859078 128570415220070326 189222964066720478 135886174817685042)) (.seq (.w4 85501831794986910 66641200107161906 126456595468848654 180499215567755230) (.seq (.w4 136167654017272806 129130491934215774 65555887695272674 166144902310596153) (.w4 135461243481558598 140249200086948438 241579848111165026 128390302472540022))))))) (.seq (.seq (.seq (.seq (.seq (.w4 233135573007271986 101403102012185322 42997108785878342 233276026934201674) (.w4 130254458957926010 126737417664007990 242565311168186182 214977787146079830)) (.seq (.w4 180501410243612266 135461917848439890 131663886979632946 241579848111165026) (.w4 56336741430136318 31878731397531002 91272232015693010 212870787751152174))) (.seq (.seq (.w4 206538335219024546 129129753092230922 214978478497273754 139541294992789274) (.w4 128147176271187846 129552880389003862 56407920890285854 174867302092443757)) (.seq (.w4 212872471346875982 62705399508962930 186553581694027330 74242944384566538) (.w4 128145252097001522 124065501404661758 131945361956343570 114070841788927486)))) (.seq (.seq (.seq (.w4 64390250831351382 41732812214966238 241579848111165026 26639976078970742) (.w4 128849106949833710 212872471477947886 62705399508962930 101827419193282142)) (.seq (.w4 93385811192122538 135886196293175078 24700509415441987 230042517975273042) (.w4 68754177964707442 212866913667845614 233276362065119902 48767178297644026))) (.seq (.seq (.w4 139545491049743110 195837527159148418 191620105652213394 177122052590731598) (.w4 131663886979633014 101826182135090850 93385811192122538 135886196293175078)) (.seq (.w4 129550131610324490 177160685899157278 127159771786972785 126738001850469626) (.seq (.w4 44269059048146150 48906279351418890 139827039085725042 8938198495465342) (.w4 136732511026221554 126456659940153942 136167473540042362 125471446085996126)))))) (.seq (.seq (.seq (.seq (.w4 166140873627834287 212868532892145582 129978309784832670 129412276044238498) (.w4 101826182135093970 212587916905221394 128567842530200158 136731875280751506)) (.seq (.w4 214978478508019210 221594965910129555 43841224626474958 45248668239069198) (.w4 140671086234373010 64389516316577686 129550131606656990 177125501527068446))) (.seq (.seq (.w4 171353154578386502 27550203062981570 352103577752265 26814728542426618) (.w4 40182079934369522 241583137954922510 58905769647506414 138560131246659042)) (.seq (.w4 35395648023891814 128989823056020158 91834292907740750 95637619689724366) (.seq (.w4 62705399508962930 129978309783260050 129552880390573734 126037793254084382) (.w4 129130126731839870 214978478497273754 177122108508933914 186552838660197267))))) (.seq (.seq (.seq (.w4 128423681827078214 73820727667920442 91696076565188042 95637619648432690) (.w4 62705399508962930 85501870440127062 41735225919867726 241579848111165026)) (.seq (.w4 31883829525779271 128426868694258870 237216827000293446 136167473540042350) (.w4 198897357648629342 123497564964848290 214697244071366202 128850507089253406))) (.seq (.seq (.w4 135745441509870126 136167473622227542 101825804285578846 64390250831351382) (.w4 124064242902833118 212871813109093190 208540880858975742 208505391515897405)) (.seq (.w4 64394773354450738 74245120791123934 129412404903611966 139688280624044754) (.seq (.w4 497514142041598 49052707759527818 162626087071583822 124203086253326430) (.w4 3346374497606230 0 0 0))))))))
def a0 : List (Nat × Nat) := [(1721,22499756549846958928395637888038488384932323737384340901978250),(1722,280424741802055391765759719392027735760974),(1344,280424741802055391765722785367634775490619),(1527,11155959169575333857017739022065742),(1258,23386323436779455323156973373457298525856323067982),(195,718706601429806891797853675441421728235542),(740,23386323436779455323156976698778124267826405187662),(1233,23386869822732001168052264116270460544108391571534),(1481,751386006629928260853232679620612369801389),(391,1569466270247356584091133325336540928632781939408997433422),(1264,123318034528532693277851672),(23,98609888717699872385673424010672249895377937306937889467687334621666733416473)]
noncomputable def s1 := ReplayFast.carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s0,ReplayFast.get4 s0 0) p0).1 a0 = true := by
  simp only [s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : ReplayFast.Good4 f s0) : ReplayFast.Good4 f s1 := ReplayFast.splice4 h ok0

def p1 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 136167473540038749 161601923234467422 128148443154814134 181206068351405634) (.w4 130117238973731998 104219896302470686 126034387445420970 101826293751417214)) (.seq (.w4 64390250831351382 126456780204873694 136167473540042362 195947174677778014) (.w4 56928389418784946 130256383145741830 185706197692647422 85501870440124178))) (.seq (.seq (.w4 212587916888049694 41732812214962782 124064251486733734 140811767680668486) (.w4 180499095198173074 140249041179577870 177969926457200542 185744860879456178)) (.seq (.w4 40041303794978669 186553581865598982 73820731842297926 140811767680668830) (.w4 129978309825205186 131663947018866590 41735225919866802 136167473548562158)))) (.seq (.seq (.seq (.w4 180499095198173074 136874579857444366 68757312338366218 138948753788309262) (.w4 212328196149782 241583138113656154 128956705643892390 43418595463076302)) (.seq (.w4 7248347876098378 138138077693935622 237219017493647186 129550243277508206) (.w4 7818303035608862 43421484787928646 7111179505568282 196969001933407214))) (.seq (.seq (.w4 225535594051997522 2185474844069502 136730298907299250 131945675399040622) (.w4 64248744471105182 136871070916742114 129550243277508362 7818303035608862)) (.seq (.w4 221840647632260678 28928445290190178 163329787397080274 95072148566380146) (.seq (.w4 101126381715525110 7813247853726610 237217213598205194 126034443181690478) (.w4 114070841792072062 136025632404213334 126594644351717142 136167473548562158)))))) (.seq (.seq (.seq (.seq (.w4 104925095614287430 124205001857109806 64389516366908990 76533381725099998) (.w4 35396232113488633 42717759878529030 174872177073916434 161500311621540106)) (.seq (.w4 138703544498984374 237217209312415582 129550131611504238 106751337053622046) (.w4 241579848102253578 128145406726311730 48770931154980334 194570945598526910))) (.seq (.seq (.w4 2885180805420482 128147451188936946 135321429506461658 131663947009301078) (.w4 129129753054481918 214978478497273754 134475943707873050 68191468609668518)) (.seq (.w4 126598879170856738 135464009622687326 76529799763529286 207521345875676729) (.w4 129550131612943626 207559983383908126 2185341707161153 129550101462192114)))) (.seq (.seq (.seq (.w4 195597296873705246 27659969491435869 138415519538414922 207523394558562130) (.w4 70495452333198 35395647995582914 125471403031466858 212872471477946926)) (.seq (.w4 62705399508962930 124206500802398334 101825688213851814 93385811192122538) (.w4 135886196293175078 136167473548559522 180499095198173074 136874579857444366))) (.seq (.seq (.w4 76531307255107338 104216331320233529 125467868274558710 199784086796963394) (.w4 76493906728913714 134476222915874374 140389937493119914 241579848111165026)) (.seq (.w4 101825688176102910 93385811192122538 135886196293175078 10766711155691130) (.seq (.w4 59326840674255086 91696882990160354 135463957979273678 76533381725097870) (.w4 49611667787943665 212166322803508874 127439700564182542 125467889632741502))))))) (.seq (.seq (.seq (.seq (.seq (.w4 237216114153036358 131945679694007918 128426890284175010 136167473622484230) (.w4 26078095679753822 28922333448570426 124343475830723774 208505090821525106)) (.seq (.w4 185706171978288702 128849089789106062 95071087638154870 107455651604269726) (.w4 108299930544970470 107740055768600078 66782328473455458 64108462203406154))) (.seq (.seq (.w4 109569875011504986 130398688298471886 129553035012935430 124911893347241758) (.w4 101825688176102874 93385811192122538 135886196293175078 132926886325293995)) (.seq (.w4 188378938673659922 166562970131435122 125751847215500878 136449163320430554) (.w4 140108329454604082 126456479561355158 129550238982016562 168153486644416286)))) (.seq (.seq (.seq (.w4 637375304237321 188377280690197918 32300634528484874 223565552771176335) (.w4 164733232312682114 212165695822433874 136167473622224450 56791474459184734)) (.seq (.w4 48596093632056814 196119152612804286 128567460190422014 218637941027180090) (.w4 131663886799148942 129550238982147594 56794948983263006 166532661522664906))) (.seq (.seq (.w4 164737201008740902 124206500802400938 136308434454908714 129412409198317454) (.w4 168150012014435026 166569292323294833 199779766090400134 168114011648232242)) (.seq (.w4 136589630173809522 140671296594186022 140530666483158818 241579848111165026) (.seq (.w4 71285653202996734 112804517954915150 93385811192122538 135886196293175078) (.w4 168151519547952650 7536493110694901 634536360478394 25685384070889474)))))) (.seq (.seq (.seq (.seq (.w4 3836070471205006 221173028321296466 60728352972148686 916204576250306) (.w4 73820723329828006 24700402136062022 127161657345901554 205690637487640146)) (.seq (.w4 237217213605808666 140530666483158638 136167473623797414 125471373071552094) (.w4 35573498392808906 235951452382237253 48624804385330578 41870813715962010))) (.seq (.seq (.w4 218637940989693510 131804675907721814 241579848111165026 218674662959812106) (.w4 35965401207478833 228526398919744086 197948009859973213 2467302081630978)) (.seq (.w4 74527155255315894 24564582478450246 492622051082370 47922598741868546) (.seq (.w4 237217179245416198 131804675909553774 124204692617891326 136167473543447762) (.w4 176239253383614046 187397577280129478 41732627505810674 218639607532028586))))) (.seq (.seq (.seq (.w4 68754177957367410 130255464101382966 136871380113363626 129412276044238626) (.w4 124767629686545106 89159430175000958 112804517954915150 129130238413442218)) (.seq (.w4 135886196179933082 104925202904324822 104958841169315622 64111305491944457) (.w4 91692838146086026 95637619570708946 130258285797775754 61715263517953650))) (.seq (.seq (.w4 135465237856061154 241579848111296306 101826182133911038 215018258457365674) (.w4 136167486582754917 113194570906930782 180500358022893502 64390663054888106)) (.seq (.w4 110552683744528154 102250683772505162 130258285797771934 61715263517953650) (.seq (.w4 136871341458786018 140530666483158818 85501831889358430 214979509323893462) (.w4 166533039503906674 97750030 0 0))))))))
def a1 : List (Nat × Nat) := [(1319,15053448493785773449363),(1392,152664351989634005083022287823688799587672586488741894),(1389,3702204127697317525033122901750279952382148619),(1233,1544872249944999924401966824756625607730397347272108253204),(543,83749923542714127834389314340792500302),(1553,308313820370968034362642505841905412574218142620278809),(1623,699644973550334929205330732402443911684125),(1527,5192806948168694552582674489024590),(1500,927822343786053696),(1258,633887566915056291655147593806),(745,10141811465593989533115389528408237)]
noncomputable def s2 := ReplayFast.carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s1,ReplayFast.get4 s1 0) p1).1 a1 = true := by
  simp only [s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : ReplayFast.Good4 f s1) : ReplayFast.Good4 f s2 := ReplayFast.splice4 h ok1

def p2 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 112522978554746581 64109308336606362 106752647005013786 141798399132634082) (.w4 136871371523557926 140389920401330066 102248149785841562 141832337875735778)) (.seq (.w4 106893504862950409 112523060121110306 180463847542951690 64249925565092942) (.w4 113226777673926430 129834660285059194 140108346639585066 241579848115228566))) (.seq (.seq (.w4 211183161930615526 128110627147419134 128426748445267198 222999918288378006) (.w4 236368613880956262 131804675907721814 241579848111165026 211180524772855306)) (.seq (.w4 60734532509339134 134476222802759986 129978309702391714 129412276044238498) (.w4 130397206456900306 236199187161487218 204568912388227074 130256464683401578)))) (.seq (.seq (.seq (.w4 237217209272699546 129552880390835822 46239637356613406 230991646689269618) (.w4 135604485079107490 129412404903612178 132646552791522002 43417912559868058)) (.seq (.w4 171353890209175707 228494392603377874 211116995183726 48626290478481410) (.w4 13018387350624410 130114928343058338 135463794781394146 131804675909553774))) (.seq (.seq (.w4 241579848111165026 97605384629193086 130398688368067874 128566665702738662) (.w4 126036865620839138 142357337624712887 46236124177832534 128428728532113559)) (.seq (.w4 221454228247609722 64109188141616654 48631564716804010 212867128483315714) (.seq (.w4 46237670331581602 128567636366528082 98026630700796630 136871341531794938) (.w4 129552880389003862 211183973709057822 189084725299613182 124201222180507202)))))) (.seq (.seq (.seq (.seq (.w4 126036865645612638 186692012898292651 133074044963458678 142361361844602118) (.w4 136167473622221990 126036865645612638 204598757976903222 180466415875855613)) (.seq (.w4 64249925565092818 68752369807460126 129834076192970906 128424343383770274) (.w4 177124371949491454 136167473628647178 126036865645612638 212902119620939318))) (.seq (.seq (.w4 68330256122185757 135884319323391822 98027940705406738 72979764385583011) (.w4 177964665061575586 128147725998162330 212869374681354146 241579848110771990)) (.seq (.w4 214980359802654218 47922439903549347 186691368656243262 14429700813559042) (.w4 68754126550928982 68894374414849946 63968450571864898 71989448007026462)))) (.seq (.seq (.seq (.w4 136026925117542166 126456655745060658 48631362908522878 50035168672679410) (.w4 129976961083834382 140811767706226334 127866504351911494 136167473618556786)) (.seq (.w4 130223136983027294 122656447106717422 195837540169092722 128424343385343314) (.w4 124203099137576510 140811767706227970 139261155667152454 135459959288829858))) (.seq (.seq (.w4 136167473622227542 211180460530273886 127866568852573694 8237552076363683) (.w4 136728022615659910 134587553716443734 130258431773053534 192325107320163734)) (.seq (.w4 217009674716094 142361954553763322 128286139835809862 124203898001885234) (.seq (.w4 128004768018930262 193023314308959794 41873420848661690 136167473618556786) (.w4 128388803695545950 125750897938208870 239888829265022550 134619270982472714))))))) (.seq (.seq (.seq (.seq (.seq (.w4 48765546337210974 130113188967945630 135463567130300022 131804817741516594) (.w4 49613866742255114 129972369903519418 126036865459621534 128142511919009378)) (.seq (.w4 128571068044480418 124770344187789314 72979764385583631 240207850872966050) (.w4 1198225123644273 206536333764270758 129975204528198842 41872394360917794))) (.seq (.seq (.w4 138843573251413874 136167473624062550 129800924517961310 1342978467631630) (.w4 134338023715832998 165438667985456726 128004767942250226 131661219763783354)) (.seq (.w4 129975225997661574 107036368307690070 18651529116716850 240170484595361698) (.w4 129412417776845758 214983009600871122 127863931714735578 14429438896311818)))) (.seq (.seq (.seq (.w4 240170484595361698 98027957873607614 126460005719150150 214980321068652402) (.w4 33748308971294258 134334020683890721 165444277172506338 193869998379175786)) (.seq (.w4 131948634626529854 18647758128352930 164563083973166466 129127743136007770) (.w4 136310032173570722 214980419851718110 71668151553586 129974916836038562))) (.seq (.seq (.w4 129412276044238494 33712033792989906 159388274453943555 123500872111952550) (.w4 128993052946402934 8237405954048062 78182421517763594 241155758679198062)) (.seq (.w4 236374528135600438 126595322898220830 239889885814524502 129133133204752598) (.seq (.w4 128147253555698014 193022494088959234 18649016480892602 135322997229682690) (.w4 135463957985300246 237217213605285650 131664196123299438 129412276044238498)))))) (.seq (.seq (.seq (.seq (.w4 126036865536957138 212907196191280602 58337177184306821 43418500905633106) (.w4 68897488162066006 106751345629661786 135885908498254818 126456810269642506)) (.seq (.w4 45250807036710454 41732356943054258 212869430537948778 129552704370972638) (.w4 212626532964699934 228071587635728881 128004604808338006 129831606578253430))) (.seq (.seq (.w4 214983009722240386 136167473618556786 33747218274520670 142361361845785925) (.w4 205095480603116914 195559879119670706 71145963811703666 107034117686757146)) (.seq (.w4 41454309346841610 189084726349332494 177119157859453594 136871380113362698) (.seq (.w4 131663947009301078 51300195456716298 129831606578253430 214983009722240386) (.w4 136167473618556786 219727433638153822 106752299121575706 126599858491821634))))) (.seq (.seq (.seq (.w4 129412276051054346 126036865538398930 214983009722240366 128816474870451782) (.w4 128426722687128182 128289618771379838 43421597697775302 47924969561462510)) (.seq (.w4 49048820858164126 212591095069476162 129978309789683478 98168304480226826) (.w4 51300195450556018 129831606578253430 214983009722240386 136167473618556786))) (.seq (.seq (.w4 33710552044867130 211426597589814878 64107886694828914 177966473247262638) (.w4 121389874028544398 33710552044867130 130396974606910726 135323233454856098)) (.seq (.w4 129553030718885654 126460005719150366 237043676516128626 64107886694828914) (.seq (.w4 14431023606859694 136448918613069370 124207394153893678 136167473622484230) (.w4 126036865645612638 494387297163171 31426062 0))))))))
def a2 : List (Nat × Nat) := [(745,152031867634983382078038163),(488,15053471011782970163224),(1574,871548477747684348346354622489),(1258,62266800932569409258790943),(1453,10466359718931255439664761702449169),(1343,7416460407477615354001),(1000,60755643667064923746344990),(1706,11115389404048519178252245380784158),(1344,10709429217836103982939104562380831),(1527,7600927849315296239694),(1512,42374254042953946983196335629058449438),(239,10689453821594468603760246279077941)]
noncomputable def s3 := ReplayFast.carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s2,ReplayFast.get4 s2 0) p2).1 a2 = true := by
  simp only [s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : ReplayFast.Good4 f s2) : ReplayFast.Good4 f s3 := ReplayFast.splice4 h ok2

def p3 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 62702521790962149 166566779747894434 143767207708003918 114213980216171034) (.w4 111822314766928974 64107886658522078 86203818363520950 13022128360064930)) (.seq (.w4 130396278899147130 136449146172542742 136308224095358770 129552833071351046) (.w4 236938934078082846 212904481849415646 35960217185229361 180499769566105886))) (.seq (.seq (.w4 69033694495446838 135883455915952034 237217213605285642 51581670436965998) (.w4 241579848111165026 212867326090877518 235141005009555062 64247103732782017)) (.seq (.w4 98027957977943610 212869353334181446 211180460530273886 177933866980675070) (.w4 128143443813533614 128566687188458154 211180460530273886 166112596563660286)))) (.seq (.seq (.seq (.w4 186692524023027226 71852705252706 51440825509419570 126175021667126890) (.w4 70022408872597930 71005325126470734 69033849074419490 13022128304621970)) (.seq (.w4 127867182956740986 136871341458132750 140108329454606934 129412276044238498) (.w4 214983744157981394 95775651251820402 101654826900854690 68756931062729894))) (.seq (.seq (.w4 211177007163706938 212868373978353150 33748987697499714 71004053763985337) (.w4 14431023606859550 33710552113679930 212868374081638010 129412276049612354)) (.seq (.w4 214980359802657490 140811766791769546 212865839845019206 126036865645612638) (.seq (.w4 192319575285340067 51440263003570278 143769943693135286 104782442435254954) (.w4 177964819684984610 135745441551289918 131663886979632942 2606635177545226)))))) (.seq (.seq (.seq (.seq (.w4 128142761100515918 129550243277770658 211183973709057822 53697864120897022) (.w4 207382558289756166 129831902840035062 131663886979632906 129552768601231010)) (.seq (.w4 235144531101552414 192319240274117993 130115675786904786 128004488882099654) (.w4 129978309833985062 212869310288170662 41875963568914506 136167473618556786))) (.seq (.seq (.w4 33744448020614750 206961638656380493 100560000010358386 136026920810384798) (.w4 129412276044238642 42578979795081938 239746558373990326 126739475001967502)) (.seq (.w4 194713384037193550 131804675907721814 2606635177545226 123920636449856078) (.w4 107032820633636378 106751337084160474 45390105621238794 126036865547439714)))) (.seq (.seq (.seq (.w4 129412044126490170 100596253835467474 101125131771253609 189365836107416058) (.w4 126739475017176458 61718089681014386 237217204982320694 140530666483158638)) (.seq (.w4 41875963568914506 93241689229692442 98026927021955754 106751337085865482) (.w4 180499090903075966 45390105711281086 126036865547439714 129412044126490170))) (.seq (.seq (.w4 100596253835467474 4294054615651789 138701031914016586 135460861280325246) (.w4 136308224095358770 212869473497190286 41875963568914506 45391763578359354)) (.seq (.w4 241579848111165026 130395548673841010 196400962447639487 100596352621548142) (.seq (.w4 230038223098677429 61715263518215798 136308550418107958 126036865541148570) (.w4 78573724297139050 142640242757535902 230036887193587314 4293981760459626))))))) (.seq (.seq (.seq (.seq (.seq (.w4 140108462605012778 212869310296428438 41875963568914506 136167473618556786) (.w4 86346428618182238 1196850755833815 197953146624737514 49756717360680810)) (.seq (.w4 142637450891952422 241720499776458166 104501014741455882 106892478269425702) (.w4 64109046299166502 110693434161040466 135463979458954174 129978309790994194))) (.seq (.seq (.w4 126456655646756518 41875963568914506 45391763578359354 241579848111165026) (.w4 33744078545819506 62000827307857345 33710590787388854 212869417760657018)) (.seq (.w4 41875963568914506 45391763578359354 241579848111165026 33744078545819506) (.w4 63969159378701901 224406399897767510 241441369666948058 194012136175900466)))) (.seq (.seq (.seq (.w4 206817602586477058 235103544290116246 237217213604761194 41876633365581422) (.w4 136167473543450170 48315318919564894 206852782668058482 41594608631349557)) (.seq (.w4 133633734988074614 126313315396685534 123923217569613150 48771851213409842) (.w4 100562976480493574 2607610059493030 129550135826127446 41630484612976414))) (.seq (.seq (.w4 129126832428356421 114352711838142070 218076378315951542 135885899784586538) (.w4 127863790009257746 48771851213406330 100562976480493574 2607610059493030)) (.seq (.w4 129550135826127446 41595300240887582 47678670520258106 143622931187041433) (.seq (.w4 45391621751118470 147422705891973767 238907802800685346 47641106598659002) (.w4 48767483226555602 100562976480493574 131663947009301078 128142760902725130)))))) (.seq (.seq (.seq (.seq (.w4 136167473543450050 126036865645612638 25651351917104690 24700286052664038) (.w4 232428247754277162 128850421191478822 117024198761319966 130258350227657634)) (.seq (.w4 230178105795872186 73398253153227786 93101007599635718 102247737412750302) (.w4 111397095833405214 143767057456237642 74240053971062298 136449128981923082))) (.seq (.seq (.w4 126456793090559790 128141562695718818 136167473620914082 214983744265195102) (.w4 102072130216073074 122377940025412442 51581859414085226 129412276044238602)) (.seq (.w4 211183162060380882 74242944384830974 208224234410509247 23298566771284058) (.seq (.w4 122377938817093226 70160796989560923 65657416480917278 209913084346173426) (.w4 135886174744418078 136167692671586058 177930280647724570 130113768677509038))))) (.seq (.seq (.seq (.w4 121671301791816362 63690407276121654 48767178437758830 197953146444776562) (.w4 129978309789682474 212869310288170662 214983744042633954 211180898511291558)) (.seq (.w4 129412276044238334 74242944333847250 63651521658555974 193869998345750002) (.w4 180496539750700806 69175741970188194 130258586404198490 44826271079143290))) (.seq (.seq (.w4 73817841378332162 2604921356488258 135604493614124602 136871341458132742) (.w4 131804684497656406 241579848111165026 126036865620843086 4714814377007010)) (.seq (.w4 197948933084348434 131948634629801746 129548937603122614 23299426754694942) (.seq (.w4 2891158368390762 123641910207905894 206819731847217226 65378179075870210) (.w4 180499095198173158 49611474451631630 4423702 0))))))))
def a3 : List (Nat × Nat) := [(1512,7600927849313550843937),(714,277689355097153763580268818691731855867911),(1634,5620364978712663376285524706160686399958401064),(1670,39881018475821635282362382404951449625),(1469,12986944727638753280032),(1697,2274846169380129591824654633066578575410429963),(1558,626470505075494609084195528861),(677,191584963946568791840224668328740707804037427569066012),(527,7600927849313550843934),(452,39881018413911332772808779769388982289),(1189,45195719448512373769539100281573466129),(33,4464406813327919176924354359753037375714000747280880842110170785577551810829209519507527071662092)]
noncomputable def s4 := ReplayFast.carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s3,ReplayFast.get4 s3 0) p3).1 a3 = true := by
  simp only [s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : ReplayFast.Good4 f s3) : ReplayFast.Good4 f s4 := ReplayFast.splice4 h ok3

def p4 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 4855445495939205 63688822348251258 135604343161553558 136871341458132742) (.w4 123923380854790742 129831606686254518 241579848111165026 161638373477875847)) (.seq (.w4 496440359982338 33745835195434382 104501238176746813 178951206199166746) (.w4 61998842999150658 136308430160072246 124063942325112330 241579848152451134))) (.seq (.seq (.w4 192285586110091058 70375367181562 186694319224718838 126596362251734890) (.w4 237217213604762634 212869469202222702 214983744088115262 129552704370967714)) (.seq (.w4 98066217443462942 195976959106422221 195696944463283562 130397133457130786) (.w4 101685006646183878 135603561574762274 126456599910485782 51443333781723042)))) (.seq (.seq (.seq (.w4 211177874935192142 129412276044238334 98061136465828562 141654358755706849) (.w4 75086441597178334 129411043272363578 214980359802657490 4753852408469410)) (.seq (.w4 129127880551895713 219765352693307714 126456406485963230 106751337018756546) (.w4 180499095198173074 53978524089781774 131661301364621326 62705111845504438))) (.seq (.seq (.w4 129831606469987958 126036865618872382 237217003152019042 135464009622687326) (.w4 128142194120492159 45249016097866878 129831606469987958 136167473622227542)) (.seq (.w4 214983744265195102 74245521362851698 142781302325280903 143767057439591518) (.seq (.w4 43421494565997286 129412464946775330 126036865538398930 4717340891486114) (.w4 91693589756413055 130114928343845606 62423430578507386 160230865414850258)))))) (.seq (.seq (.seq (.seq (.w4 48765657986175850 192317784280989818 51586549581414482 237217170650236166) (.w4 126456651352051310 86346230893844386 214983744042631302 126036865539966118)) (.seq (.w4 241579848111165026 5560211192448979 101123826135928302 98167741950793862) (.w4 74242871377334038 93663399198263702 208224234380265378 135467204973890966))) (.seq (.seq (.w4 209070514791684231 113646997227897002 220891467475125538 174870570709749638) (.w4 48765657986176758 4292860639904882 212869310293020442 41876633365580182)) (.seq (.w4 79448676673460082 66786288398567330 69880013532499398 135325655677342830) (.w4 123922281348665102 122377600624297970 2889252421699538 129552884783846906)))) (.seq (.seq (.seq (.w4 128148855579414302 117451813338449982 215120607588322378 1483612880702994) (.w4 197947365624315910 129978309790994202 131663947019128722 2606278615304254)) (.seq (.w4 211180511883893326 69880013527256574 214980668904772718 95776007743016710) (.w4 208224234382101954 241579848049954198 134586965390852230 4153317127161218))) (.seq (.seq (.w4 131804894984604458 138562165896740938 192319339075797950 174867564130009094) (.w4 2891138063864578 126174227249043590 69600303725479874 208224234382100298)) (.seq (.w4 41871552506039702 135323233373978698 129978309789683478 136167473623797414) (.seq (.w4 214983744265195102 74245521362851698 215084217288297922 204845469563293110) (.w4 208224234410543006 51584329020280214 140249200092057350 123638027481974846))))))) (.seq (.seq (.seq (.seq (.seq (.w4 236931632578758742 129552704370972638 220930044777664286 125750180808692585) (.w4 102107171820996514 143767057457941338 142357380489612006 40884246932161898)) (.seq (.w4 237213107695588698 75083594119191118 41447802355124178 74245521421697038) (.w4 129552876090365810 129978442928033566 212594483435655 123360388013557026))) (.seq (.seq (.w4 68190695544786934 51163585412400930 138701031790808590 136871341537300094) (.w4 129552884683971158 126460005719150366 126036865620843086 123638027470706594)) (.seq (.w4 71536570547112022 122373383065111386 126172539263847074 129552992063655694) (.w4 211183973709057822 75083594034384382 190494466632419282 112382365690826838)))) (.seq (.seq (.seq (.w4 64390663045712886 110552683744528154 110131059751455818 83530261344093914) (.w4 70022400320278138 136871375817871118 140530666483158814 127019365076768626)) (.seq (.w4 68611580781726550 135463739008682842 123642163459459478 129412413428140118) (.w4 137573472988142290 114070068829950938 64391758264208714 110552683776247578))) (.seq (.seq (.w4 62420415593123450 95775836013528786 102107648477431794 136589638915525466) (.w4 129412276050923274 211180460421618386 74242811321323006 71600341162593818)) (.seq (.w4 76493550196562321 178811336327891298 136871186804182330 85219665314254734) (.seq (.w4 135466187041343666 114071387286342694 104504244553975590 129413706250651418) (.w4 124060239947045586 211180460432623678 236337064211451390 154179015911999166)))))) (.seq (.seq (.seq (.seq (.w4 209913827316008226 236935584103992950 127017849032611806 131521367064645310) (.w4 204847355060489826 129414475042065238 70441404413057746 204878742635089406)) (.seq (.w4 61295039669276401 211130022954374 64106293177158622 110127254392340794) (.w4 97604010165472850 218500124081196538 68754032086157986 102107141663164282))) (.seq (.seq (.w4 136871341525502810 140249200086948438 136167473623928730 126036865645612638) (.w4 127017848951478178 75087223170730390 236339679785977810 154179015911999166)) (.seq (.w4 219765245318041887 154181859213383390 237217187835350542 214983744157978274) (.w4 132787969964314050 129552871744673926 130259917904744222 121671538013441430)))) (.seq (.seq (.seq (.w4 211178866876815038 60734154476457470 129130517524317182 68753134432229530) (.w4 109144024810721458 106751345629662286 46236278739766242 122374989310398066)) (.seq (.w4 75085634219216258 135463614265100242 136308224095358770 136167473623928478) (.w4 211180460530273886 4752156027457022 59468553172354681 10907157495743674))) (.seq (.seq (.w4 42540056617484578 217797110882436798 148974615217770342 237214911441737822) (.w4 2745766272503462 225221813307508154 135042862296403426 58339672716939002)) (.seq (.w4 24278468778858590 237213163333943858 51580373276364454 130502954098033594) (.seq (.w4 33572589172363110 80012103337021183 121670936870455070 227506090679799798) (.w4 58336928163499562 197948542295021910 10913033010741270 192635736539726126))))))))
def a4 : List (Nat × Nat) := [(239,174243515512648415418930916799817806250015),(714,33897626315015319635378941217076289543),(1095,23020078208538640695622683860482128635145299968031),(33,7600927849314222497870),(500,47358858831532301309838599113920708640),(1547,2810106255638957779521662361079264875062222877),(958,3163259380847331845609740268592601553553526945429550522397),(959,252947570743657591228092983694933657925242003422019588),(1368,10618854617014934709930333223389332538746858660015428431622599092941091488436576471203544393263947414216757368769827504750596)]
noncomputable def s5 := ReplayFast.carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s4,ReplayFast.get4 s4 0) p4).1 a4 = true := by
  simp only [s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : ReplayFast.Good4 f s4) : ReplayFast.Good4 f s5 := ReplayFast.splice4 h ok4

def p5 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 135886161733293409 131948634627182346 2745766266211998 130396278732162490) (.w4 4718625138874414 214983744238454846 136167473618556786 98203549127216734)) (.seq (.w4 20056906918858325 114772351794741702 178806981103386646 218213787089961270) (.w4 104501237980665950 110553160485771574 129834720418928462 130396278820112118))) (.seq (.seq (.w4 130254119609636910 237217209309794090 212869310288301678 2745766219025862) (.w4 136167473505570370 214983744265195102 57738580138596210 123497487682045602)) (.seq (.w4 134478563630712702 40607006711812082 136730599672579358 129553138097000046) (.w4 124067468417109790 44263157712224594 128108123184498286 196965883789775070)))) (.seq (.seq (.seq (.w4 68611529318532770 135321730210007898 212869469200387850 129548941825215942) (.w4 236938934078082846 127723117022353374 128425223726629818 191580730430259334)) (.seq (.w4 41735608304600194 10625695441817246 98199915360617854 43562193413015305) (.w4 46093483839003302 51162778039422026 59746931548556978 136311496766852662))) (.seq (.seq (.w4 127721536395480974 493846118335418 776003999695150 42576086088089910) (.w4 4718625059831886 211183162060380066 129412276044238334 189328930618415826)) (.seq (.w4 215123498098298326 128143542699360574 65658382820246694 46092766598335078) (.seq (.w4 227649241997314906 129832968025869718 135463962160204518 131664200422329966) (.w4 45390105705387938 129549002032087118 236938934078082846 33569737312638942)))))) (.seq (.seq (.seq (.seq (.w4 49470526385750354 176381893327650838 138702642415075554 59779547417611718) (.w4 51440825451877721 182050703734539626 107175568247949018 93381275646368434)) (.seq (.w4 127580296502643282 40607006711811822 136730603967546654 39902975634116402) (.w4 125749179975140586 68753641084358222 129133970692442026 45390475161437070))) (.seq (.seq (.w4 131666416550090234 129552884783844974 214983744109350686 4718625134942066) (.w4 129412396213931810 113932263607737042 180499739483113874 196965978391380050)) (.seq (.w4 197947511527904646 136871341457606306 131663947009301078 241579848111165026) (.w4 212872011817359218 4718625086705094 46234148312746391 204988122608239826)))) (.seq (.seq (.seq (.w4 64248615583685298 136026929386032090 86240742329617930 130113133190907217) (.w4 92958384576076466 180501384548126314 240029742850705810 129130577787292366)) (.seq (.w4 219480411620180914 136871341458129114 131663947018735394 45390105788091914) (.w4 129549002032087118 236938934078082846 33569737312638942 71852664881298))) (.seq (.seq (.w4 4996465408051606 97322603985175474 68893098791603798 126598879170594586) (.w4 10204951846787382 2745405453041666 74239169108444426 211183162060380066)) (.seq (.w4 237217213604761086 129412276044238446 200487893535267538 100562976308527186) (.seq (.w4 237216947229622926 129548941905825390 240633293147410206 123501108219676541) (.w4 71668162431718 135319329333772578 123923638562786926 136167473503732646))))))) (.seq (.seq (.seq (.seq (.seq (.w4 240594509697191518 172586044371177050 174870145515325762 70972347187750) (.w4 130540950434940334 123642794885847134 237217170644998838 131945683984911982)) (.seq (.w4 106751337097924254 32865989615749010 129548941983157850 136167301845555790) (.w4 65376693177093726 135009779124864802 70388111180082 125187776362907286))) (.seq (.seq (.w4 96479441714087354 189365123199209078 123920361374292662 131945361862102806) (.w4 129412276044238498 93245146718345938 125611474739595970 85922638691670606)) (.seq (.w4 128991021308513850 174310017242960746 42573702296704326 58757903536291846) (.w4 162905423089829522 62981600264526110 130256383114153514 135887823972013030)))) (.seq (.seq (.seq (.w4 140671086140133130 129552876103864098 129274755486256926 107032820633638878) (.w4 106751337053620366 96901680110964210 170646758157490871 128142756726245786)) (.seq (.w4 191615497153611094 130257134704071190 131664080153284358 214980458517040738) (.w4 64249994284568074 241579848152452066 201714950585257778 164598340358311766))) (.seq (.seq (.w4 62277410310394390 216386785423203010 135882407971457718 129552876094033690) (.w4 93245146718342942 128426791482230562 241579848152451778 110235583154294578)) (.seq (.w4 125049220679665994 167553097379417658 46237631519070682 140530662183732970) (.seq (.w4 241579848111165026 110306388985450074 130115770204623129 174726182401933970) (.w4 150379928353572470 110271801615126134 136311496766197526 129271538555883170)))))) (.seq (.seq (.seq (.seq (.w4 109145304593143774 236935395004188450 15696033235406402 72157634298418) (.w4 129413629062351542 110307140531985106 38214280417317065 62277749526698458)) (.seq (.w4 216391226419383922 19633869736840782 71556405330858 135889387369728694) (.w4 129552880488877850 63971749140434718 107032820633635802 96901680110964210))) (.seq (.seq (.w4 136874579857445898 206676962907492106 112242040476734526 130256481841120890) (.w4 226380220918334422 46233671566954106 136026929418929490 136167473623797358)) (.seq (.w4 120122291952094814 104782846297443826 128427126507769646 130365008172355434) (.w4 62981926683351046 134795162857312022 46091529623508293 128286333199653154)))) (.seq (.seq (.seq (.w4 138842443685890126 2607627309354554 123356479534206670 236934518850788022) (.w4 140108329454606934 129552880390573734 68193873791094558 180499095198173786)) (.seq (.w4 135464009622687326 197947344141851319 634617980846386 131943184242245634) (.w4 109569341456879262 126735673900468614 62986973346730638 128426933233585706))) (.seq (.seq (.w4 237641028052912710 135889387327788870 129552824654303002 93245146718342942) (.w4 107032820653952078 136874579857445898 197919436436999946 51023599668232226)) (.seq (.w4 124766212407365238 131945361956343558 132367660216815070 129412276044238542) (.seq (.w4 120687096244706002 51581859414085226 133915699669310030 18649016613148014) (.w4 123785439269158950 123499158343321698 75544701674915834 0))))))))
def a5 : List (Nat × Nat) := [(424,1272636818350276609790397620231),(1527,927847637855658062),(688,44121377912327753611619595151458153142581389942813),(957,73444025413968692225493900804871536705),(1511,4248504317288542243084244648799175474225078301),(1709,3925249693468302683640836300392269795960291359),(536,152699384812596661713567108961675385859863578587285423052274465046897694296896365019189396211581387341984152619827212)]
noncomputable def s6 := ReplayFast.carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s5,ReplayFast.get4 s5 0) p5).1 a5 = true := by
  simp only [s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : ReplayFast.Good4 f s5) : ReplayFast.Good4 f s6 := ReplayFast.splice4 h ok5

def p6 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 132789889815089101 129975213118656018 129412276044238494 93242445263739602) (.w4 128566025700314190 54113887540056598 133912967866942618 129799227913473750)) (.seq (.w4 41732576007358874 129412276044235942 23015047256185554 123499158228241978) (.w4 222719272264990734 75510006986509830 236936249633603662 129975213118656262))) (.seq (.seq (.w4 129412276044238494 68193873791097554 128426881644824386 199779126139984059) (.w4 133630397703720510 129553142391963914 128430330556124958 128144096777375447)) (.seq (.w4 191618168582111302 70388111180082 58339621020436118 127582508303452794) (.w4 79593679123319374 135885964235839674 129552876094033690 68194685540044574)))) (.seq (.seq (.seq (.w4 68894266932398682 128567528970323738 65802001085993494 130259149106482903) (.w4 42719731318330734 100556942056686738 71850256642539642 41874515965709830)) (.seq (.w4 236935639836983370 135745454380750662 131945361956343578 129412276044238494) (.w4 126459193970203346 107032820614761050 130501167290715634 174307290076482346))) (.seq (.seq (.w4 75509594708052378 110130952286699598 236936249826938834 128428152989224002) (.w4 130256507701628530 63263401597538038 128566025751561982 129978309789555382)) (.seq (.w4 129552884693798802 63971749140434718 65375408820390874 180499095198174286) (.seq (.w4 135464009622687326 110130406982326967 136169045537395442 109145304637181842) (.w4 156717039909308826 60868970195911918 130115680016341358 94790415860439746)))))) (.seq (.seq (.seq (.seq (.w4 129975243230481422 129412276044238494 93245146718345938 156749017030134862) (.w4 193165082745835085 156715168498779054 136167473623797358 115055742346530394)) (.seq (.w4 129413628937963298 125612342390627026 164032856468263271 156715112501545602) (.w4 41732627485232150 48065762964737706 62277749645709978 98449852511489618))) (.seq (.seq (.w4 125892700640315626 129552987759123126 126459193970200350 64250174656809262) (.w4 241579848152452066 154431552544378674 160792582713049986 170648076622042514)) (.seq (.w4 170225305852251770 129978309784442034 136167473623928478 129271195062832734) (.w4 123641265870411742 80328535082601978 226939485594128361 39195710522724882)))) (.seq (.seq (.seq (.w4 351845988502962 42855864524149614 237214447699430982 136167473623797358) (.w4 31599408209006174 6304563286838850 351910302646541 191620977415755258)) (.seq (.w4 99434959018590430 128423922350231162 131663947009301078 241579848111165026) (.w4 6301844652363354 215948833528321 127300887300870566 99291524287631086))) (.seq (.seq (.w4 191621209415422042 115901292479315982 46095395162098914 214133413573104898) (.w4 128566257638377410 64673782989131326 6266600101711574 206818083542208006)) (.seq (.w4 135603020348065542 140389611257663254 136167473623797658 214980458615213662) (.seq (.w4 71144881352281610 113508050741038422 85642603611883290 353039905097963) (.w4 128848200728648322 46094454578025798 64672799508727074 47921306062229206))))))) (.seq (.seq (.seq (.seq (.seq (.w4 129552876094033870 129274755486256926 71144881393047518 6302974108306938) (.w4 211855740704781 151646449791336462 154459395657110854 162903834021004450)) (.seq (.w4 130255691595056006 136448802528757994 129552876094033710 124911893347241758) (.w4 103657019402030682 125893456562292514 135322417331734763 129413628937963298))) (.seq (.seq (.w4 6302136637397714 191618177181751589 70916380886202 167694221412208458) (.w4 63262207730454478 236932521577219234 129978309780769002 131804675917156130)) (.seq (.w4 214980458517040738 136874579857445898 80333263845658378 191618177181751589) (.w4 70916380886202 167694221412208458 131667159651258122 115933212584119970)))) (.seq (.seq (.seq (.w4 34132764503251129 51441482714254558 129553133797969518 126459193970200350) (.w4 129413628937963298 129130779599510226 206820969790380726 170647887752367327)) (.seq (.w4 46236244313967674 86488712131055174 140530662184521478 107032820648447054) (.w4 136874579857445898 216777714419699466 42578937950179034 145171906797044578))) (.seq (.seq (.w4 128392205106086782 43417762237712426 123501116915781766 71848684783213258) (.w4 33851289523523154 145174561118553038 23013648284582394 126318692703993930)) (.seq (.w4 135745454442218834 131663947009301078 214980458517040738 64250329256758794) (.seq (.w4 241579848152452066 240594677102087986 145209865910557262 197947820865815077) (.w4 86487097164499754 126737451998580194 128002646325661306 129978309784440862)))))) (.seq (.seq (.seq (.seq (.w4 129552884693798802 107032820650020638 136874579857445898 129133876172754698) (.w4 145212464293550774 100562976317970225 145172289157008954 129552884683971158)) (.seq (.w4 31462201079303966 129274725421226574 58899005157906398 17803552132896154) (.w4 115936524195532550 12461115318142157 130538253294049798 65798699290528990))) (.seq (.seq (.w4 86489983548722614 41870676362858090 236935992028761770 129978309790863110) (.w4 129552880390573734 64253224117145374 241579848152452066 240594677102087986)) (.seq (.w4 191614114058375199 124065149232546146 234437704139083566 175151148042490609) (.seq (.w4 106892078879803214 64250045799925650 234363483742604258 129971450720486346) (.w4 136167473623928478 214980458615213662 31740277750074938 130393285267231014))))) (.seq (.seq (.seq (.w4 129972112068777334 214980458506555038 41732627443682778 241579848111165026) (.w4 65796967507789134 222720930250034758 135886264941088614 64248890477973266)) (.seq (.w4 41873313476447202 136167473540042346 71818101517782622 135745454429374286) (.w4 71337403127603 191619285198376566 34130251865853562 139263599505250098))) (.seq (.seq (.w4 129271194960465518 124766010470766558 41732627443682874 241579848111165026) (.w4 5705707444012367 43417517421822290 48206560602823058 128004441508090942)) (.seq (.w4 170226886402315302 110834583993781810 64109359884078278 104785719543532510) (.seq (.w4 34133009309699886 128563955658329690 107032820591296866 222723116232674922) (.w4 145171997110634730 136872715945184854 222756286447161098 0))))))))
def a6 : List (Nat × Nat) := [(949,1356849990503521976248060502161),(773,91057006351397911301921019345153114224),(1709,58490778408471372823312879757547913248),(44,4746593936283341477601216419463246),(570,479156456722207389688893610191563531075616),(823,14433967928599137624859764578537975408189094592523),(1031,58490778408467745935173571427766485024),(1665,13428817571583052371114008527489331940367284822023),(88,657465579961860932447713066206420791967760),(1484,8397467283555924525468387996450846),(339,6110684608640448344018756846880432817254653984),(1582,263420966378137223094428707132395409919541028571422752)]
noncomputable def s7 := ReplayFast.carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s6,ReplayFast.get4 s6 0) p6).1 a6 = true := by
  simp only [s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : ReplayFast.Good4 f s6) : ReplayFast.Good4 f s7 := ReplayFast.splice4 h ok6

def p7 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 129412276131008097 232574546238872274 83670933493613754 108580945946284786) (.w4 125749910186954306 24278404443609122 130395183700836354 124908538978310330)) (.seq (.w4 124767165777250606 12459191203858842 80294003489178958 41873313392299626) (.w4 180500259201289826 241579848110509874 214980458614296150 62985714844469483))) (.seq (.seq (.w4 129832783438351926 129550135822716474 110837332762758942 129413628937963298) (.w4 145174853272017618 129835527892142315 62981956684811894 214980458615213662)) (.seq (.w4 128423922380211535 199783914977693166 353168754806334 121812219664076402) (.w4 154038226872505710 135605764894428794 140389937575300882 129412276044238494)))) (.seq (.seq (.seq (.w4 68897561232874194 110832230320637722 222756136002062114 51019201542164297) (.w4 56788884423245834 130394328967091566 129978309790994186 131804675917156130)) (.seq (.w4 241579848111165026 232607858901061130 42574883517568325 38915107383738374) (.w4 23438127436762782 128992284041481786 162764067188835274 231024416301057094))) (.seq (.seq (.w4 126738079001677374 109569028958784882 222721050344102354 129975213118392710) (.w4 214980458517040738 106751337044314138 47927426463501910 47784721773694474)) (.seq (.w4 107032820650020894 136874579857445898 89691762388700938 23857561964711406) (.seq (.w4 128567632069462010 34129874060383274 136026925117935098 90286365162407962) (.w4 31740265831402330 127866568853753462 77617586089006123 231025923705343550)))))) (.seq (.seq (.seq (.seq (.w4 38354794555968994 51305448251655238 130258084049781638 129975243183296270) (.w4 136167473632055198 115056755958812250 106751337053620134 126318207477419606)) (.seq (.w4 110835202383089614 129413628937963298 80294871140211410 128956263347064426) (.w4 78605802181428002 16962683640419178 135601744739634670 129412409198579474))) (.seq (.seq (.w4 68897561232874194 161500508310833346 208928712053429254 46095506843306762) (.w4 42573229992383854 39336130143257710 131663886975304786 241579848111165026)) (.seq (.w4 106751337180368474 126315162181371930 6408007668503595 128145398032433250) (.w4 71991303433686454 130397206506440698 191619981126468894 5277795450028246)))) (.seq (.seq (.seq (.w4 492600573756602 39337332733706246 135745454345880662 129552876095868526) (.w4 129274755486256926 126314122857224158 43421484784389698 231027749112712290)) (.seq (.w4 129412271755038478 83847066728733394 64671571099322305 174870239920853998) (.w4 125468636974351014 128426890170009934 181625566305256314 241580049974365966))) (.seq (.seq (.w4 71145323857120858 124767041219267034 107032820650018126 161500719750747179) (.w4 493798836733438 3484440431886338 128285645912739441 38073319778617842)) (.seq (.w4 128989818667597922 34270611548737146 181625570602582878 126318692705571878) (.seq (.w4 206815197412132178 240594677111130346 129553009243393806 126459193970200350) (.w4 107032820614761550 90286356572211110 129413628938226522 240630054749018834))))))) (.seq (.seq (.seq (.seq (.seq (.w4 89721035809559401 26958279328992830 136026925117672942 214980458615213662) (.w4 90286356572211110 26990255340325722 130400659600250673 72975585515605594)) (.seq (.w4 173463194739641850 43419205357208030 112242122076788118 128148756809847526) (.w4 23574244432875114 89724033696732010 237217187825519090 136167473623797358))) (.seq (.seq (.w4 107032820650020362 39902352956525062 212899426664450 353550977271146) (.w4 26952390925944174 39483426166610386 231024502043770898 63967290970279698)) (.seq (.w4 173501511201917914 186270775380482077 128146175593875278 241579848111165190) (.w4 68190570900426206 64248890461587818 170613730883865570 109566529215334666)))) (.seq (.seq (.seq (.w4 238342898799937750 154319358230987418 34552086452309590 135887338674389978) (.w4 129412409198579482 64250045807794898 125049100325424098 63972285916054586)) (.seq (.w4 39483426166606810 143592717161267218 194432707965293946 170225335919121138) (.w4 131663947009301078 241579848111165026 128532895366710918 34270650129127446))) (.seq (.seq (.w4 238342898770841210 129271542751625894 107032820650022878 136874579857445898) (.w4 128392157956476682 34128907618424646 163472633715955034 130257753301782034)) (.seq (.w4 129978309822057514 136167473623797414 129271195062832734 93241173816711134) (.seq (.w4 128145325050498126 84516476177778923 128988336953952838 135883086568820310) (.w4 214980458506555162 107032820633635178 125892958341630470 8096638392241447)))))) (.seq (.seq (.seq (.seq (.w4 123363196748109126 175010921623260738 128570071635267858 129552876095868526) (.w4 68194685540044574 128144749529991194 129831052577641327 129274755440512294)) (.seq (.w4 125048524786178014 109568724016072939 23155236113029126 129129096065518274) (.w4 136026929449337802 110833617622601502 48624804413901854 145174535434207526))) (.seq (.seq (.w4 26952390942461498 48765546357788250 49187771544312274 64249921226480310) (.w4 241579848152452066 175046110296215346 89301877068073313 218219125756205458)) (.seq (.w4 58340677646618182 120686092205363378 129833676742398706 145176060154021026) (.seq (.w4 125050552084663866 232572541380527162 136308537534385962 136167473632055182) (.w4 126459193970200030 84796417745159962 120122777161632674 64109359871887138))))) (.seq (.seq (.seq (.w4 241579848152452062 212899507539762 49187771544307050 209632407068187318) (.w4 129268351600365142 116040190660286430 135886183268291566 179553124362684718)) (.seq (.w4 88318252195974713 128426890329655430 129831297257112222 135607195175947862) (.w4 110834931882331926 63967896534058786 241579848152452058 125049096083148594))) (.seq (.seq (.w4 214980458408516214 143625624201369627 238345561638110086 93245146718339630) (.w4 129413628937963298 217126894193679058 136026929360476149 111535355143426927)) (.seq (.w4 125474521276157502 30332903852803134 135745445749261178 129274755486256922) (.seq (.w4 163505614732724134 114497177385242229 163470533581673326 63971749140437018) (.w4 107032820633635802 136874579857445898 183981533122203402 90277682))))))))
def a7 : List (Nat × Nat) := [(339,1228098785107947015459069239374),(1544,53340384815040302816476485386659962939),(1652,89729380596639182069646714282193682464),(595,89728021675199667781939847531432976462),(24,436943829066542780821729731353516045500433),(1709,7139987598689910279859763795312672),(191,145985393565235595310522425),(1031,11115389404048519110691103204556863),(1096,657467906212265607695637211354431861538832),(1232,657484189255199114006761276730788551295008),(841,657467906212230941747649054376807140679711),(602,38884097486410588023101006100098940960),(1020,8965335133540657475382185678192701),(1275,745940990095719682935757323444005238046748),(1542,631420149796838165127738400817),(1243,133595711753673661704675475),(1161,735063085847710269475881586328527394177056),(570,435603803547760808873173289651405840687136),(688,119691183188138018923978890)]
noncomputable def s8 := ReplayFast.carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s7,ReplayFast.get4 s7 0) p7).1 a7 = true := by
  simp only [s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : ReplayFast.Good4 f s7) : ReplayFast.Good4 f s8 := ReplayFast.splice4 h ok7

def p8 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 135605709048973253 65374734573571846 88315121307781827 128848127781837326) (.w4 236932564551274050 136167671195832078 107032820771786334 106751337062795406)) (.seq (.w4 138139742992174582 98732134975606342 115477538220871162 127584080298447262) (.w4 129271555735362242 64250174656813022 135464009565801442 193025302889038958))) (.seq (.seq (.w4 131661219705065082 241579848111165026 129833646733955679 238342752726356726) (.w4 31459817432878710 130398331727184774 129978309742495978 136167473623928478)) (.seq (.w4 106751337180368474 180499095198174286 135464009622687326 39478349394937218) (.w4 84836863398576146 100557015065892345 126736747640718502 236934905421696058)))) (.seq (.seq (.seq (.w4 62277796859547258 213694069540614 129978309887591786 131663947019128722) (.w4 214980458517040738 180499095198174286 135464009622687326 33848566428900023)) (.seq (.w4 112238759116341262 125051698869502766 142500067879883626 129834303807099162) (.w4 140248813477758722 241579848115228566 64250045921168986 106751337085864930))) (.seq (.seq (.w4 19880045446896206 180923360634144394 213993148533478423 197390368418894750) (.w4 86064884817926650 129978309779982730 129412276044238502 191586047701228242)) (.seq (.w4 634617971020702 38492890660405250 125469839663367106 174873469737699518) (.seq (.w4 140530675063657494 129412276044238494 236938122329135826 62277212744489467) (.w4 129130577819277818 96901598374333102 129412280345366282 64253224117148370)))))) (.seq (.seq (.seq (.seq (.w4 63967595858430946 129098602770402266 129271224934537030 127159873767446494) (.w4 60307463430542958 42854575998437030 55667069154432446 28646008082728294)) (.seq (.w4 170647922043194994 129832950891482166 237217016092365290 131804675917549458) (.w4 93242445263736410 110832230344756494 64672786672981650 45251077588191170))) (.seq (.seq (.w4 71146650928353038 129550226020437570 129978442928033566 38073319724978667) (.w4 49187771544307946 129831061188580254 64672786617275110 233977532621850562)) (.seq (.w4 132646468023160386 44826270997089994 135886183432130050 129271538555883118) (.w4 64250045787215838 241579848152452066 199749023794794290 68898342912197022)))) (.seq (.seq (.seq (.w4 135465340936980250 129412404903612210 240632481398463186 128565806695124693) (.w4 13444340825265710 124201282310832542 241579848115097502 234015117991153242)) (.seq (.w4 43001077317834053 233273415594086242 130503761453843618 129132935562203762) (.w4 54539708942977662 15692833449117302 223283171339339718 123501116771206058))) (.seq (.seq (.w4 179375372892704374 161359492587263058 136449141877444366 131945361956343598) (.w4 136167473623928478 240594599866732122 110833931094399482 126456711478447554)) (.seq (.w4 236935841778306482 64248744465338886 136309718642132910 199778971461553118) (.seq (.w4 241579848115097502 129800593706651442 129552725697041510 170264548969746206) (.w4 63265476175007337 214980458556360446 128287175101321958 69174436282435474))))))) (.seq (.seq (.seq (.seq (.seq (.w4 129412404903613998 48172850558474962 122794839540699114 86490241253314166) (.w4 136167473623797514 240594595596537438 129271362399574522 145875434365622238)) (.seq (.w4 122797420736217746 71702376809970 145172619804613170 128570926356172410) (.w4 129978309787980294 129271538555883170 240594599784290270 69597808404929018))) (.seq (.seq (.w4 64250045835708306 140389937640310702 103060471017967198 237074444588222426) (.w4 135886174744417390 69174436306554662 64109084955052002 128532942688421802)) (.seq (.w4 198936208626751490 129831061153715706 41873833210742094 135463979499064890) (.w4 129978309790863122 129271538555883174 240594599784290270 72975770096572922)))) (.seq (.seq (.seq (.w4 140673216381650722 178427323294355350 123497234280025669 223984440898819606) (.w4 135745441551289914 131945361956343598 241579848111165026 9782249904309583)) (.seq (.w4 70525519986958 128570625549473994 210476678489245518 135463962268211074) (.w4 131945675389082198 126599931458555550 64107916881107638 69174436242720682))) (.seq (.seq (.w4 45392124355483182 136167473667313218 167372357825531486 141482217469842918) (.w4 3592660895596778 216245171755091966 161641233950117446 23015439132202490)) (.seq (.w4 47784339570235982 237217209310056214 214980458513108590 233983416755228170) (.seq (.w4 64248890477972386 140389937640310702 128141558348449034 129412276044235030) (.w4 178425394853124818 130256507747241593 178386688547161834 199778975756651598)))))) (.seq (.seq (.seq (.seq (.w4 241579848115097502 178427293309275738 148829896091571589 197947387080147062) (.w4 148869104962441230 123497234280025669 2608056797827206 135885955613786766)) (.seq (.w4 129978309790863122 136167473623928486 9820299065888350 153758255294516541) (.w4 211742190631061370 129133876152569274 107458606591053270 73397789302001750))) (.seq (.seq (.w4 65234954836707230 110551253555939098 109428871235177566 129834312395721906) (.w4 62981956684811894 136730638328991286 129412400604450718 126459193970203346)) (.seq (.w4 9823580419984910 47819463758908733 46238481997829625 222548015868746326) (.seq (.w4 235985601722253562 68194174433302401 79167867359137402 128988276825328118) (.w4 125468332172577274 38352140309955210 235946401411439058 136026925020677066))))) (.seq (.seq (.seq (.w4 140249200086948438 129412276044238746 126599931458558674 9786699529657014) (.w4 65798699320282550 160652442141363619 51582068690748194 130256438977824006)) (.seq (.w4 135887823971748430 129412276044238618 153581256388057810 128852508738132070) (.w4 232572537091064730 92959063184574266 19636816054781274 35115414447787634))) (.seq (.seq (.w4 129553138097000198 129274755486256926 178391906991282142 65798699374936342) (.w4 240594483822659810 80327710377968722 206959564154277453 231162649786257014)) (.seq (.w4 129834303777343978 161360609316772242 170224571496860982 112523283596906766) (.seq (.w4 110552705238764446 67907824625584602 93099800669652766 114772892866644574) (.w4 80294716496087802 136589862111741570 136871380112969482 74816086))))))))
def a8 : List (Nat × Nat) := [(688,1356848781503973939266028986396),(1285,261365438793605959594297003506111638405132),(203,8965335129007111792793437531127871),(1709,8634004064236441706574),(1662,7600846769123739942945),(1146,1427419213962679153691223936770397851359641631),(1209,10060657057495829391695107198664749),(1031,1012702659508385773282139463824),(1363,174243515330081964139470337042503939907601),(1267,62266136791235961834553368),(1057,13154786022747459925679619612061772289280560971788),(69,62266136791235963982192718),(339,1262775918427266846717994844350),(1597,118243065416066206621815330551870526220125043798687756),(1676,699639490038565017560805870884329219153934),(872,34231170709327468714989597615117000749),(139,53173014370972833426143756242374615065),(342,601682367224665833859153041505819331870765),(570,1301284200894146782963960366593841009540559642882090894350303729260537192195417817240096568052194702071251384244549967897)]
noncomputable def s9 := ReplayFast.carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s8,ReplayFast.get4 s8 0) p8).1 a8 = true := by
  simp only [s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : ReplayFast.Good4 f s8) : ReplayFast.Good4 f s9 := ReplayFast.splice4 h ok8

def p9 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 140249200086943977 129412276044238734 126597229920066258 124764082093365754) (.w4 80011270146950998 66118777515871830 174869213520531021 153621550692636774)) (.seq (.w4 65093680498022274 51581296819767178 63967153525165614 92959960801674858) (.w4 8658179675981030 98871588117611650 139545199175863342 46098629294100354))) (.seq (.seq (.w4 60593405179790586 71719557596782 122797399297034070 135322863948729926) (.w4 237217209310318358 131945675399040622 136167473623928478 129271195062832734)) (.seq (.w4 240594599784290270 122832450459736570 145880275807962613 125047897782027426) (.w4 67909211890979558 9785273513217950 193867258270911930 134619644781461570)))) (.seq (.seq (.seq (.w4 129978412860638594 129552884783845026 66118807586803486 130256048236727929) (.w4 80012266635987526 240594887555878486 41729371983874283 47784348114819226)) (.seq (.w4 109707902393717370 44125182005413462 124061502803744826 80291009994232150) (.w4 124908693603290886 240594595571764826 44828963826766798 40602836387696514))) (.seq (.seq (.w4 131948634629805562 241579848111165026 34551223200025911 128533067169988854) (.w4 118997482880964610 72693749658750282 138843573195573018 49611813809229554)) (.seq (.w4 11892358571164906 237217209310056214 129552880390835822 129274755486256926) (.seq (.w4 240594599784290270 122797231884933626 125890690539489111 198376544399068790) (.w4 177683168610290778 135322434471266170 129412400604450718 214980458506558162)))))) (.seq (.seq (.seq (.seq (.w4 123638182238296758 71556416998874 196545461360494422 32863193649712978) (.w4 23155768783737330 28221497931007138 131663947009301078 241579848111165026)) (.seq (.w4 126597230003949146 9786699529657014 53551801884278930 182154788986355714) (.w4 32444210999793106 145875568619488166 118997508550623890 131663947009301078))) (.seq (.seq (.w4 241579848111165026 126597230003949146 9786699529657014 53551801884278930) (.w4 79131670450208770 77622250376595234 125468357942380938 122798752257345366)) (.seq (.w4 140530675068636634 214980458615213662 205831854967854030 81700991870372178) (.w4 211741606455740918 89865694753919062 102530548171343762 64107886657997278)))) (.seq (.seq (.seq (.w4 78745036432672962 174870261395556510 29063169787366994 135604399021032226) (.w4 136871380112969490 140530662184521630 214980458615213662 85641194878340622)) (.seq (.w4 126174098311647615 71005221889052602 64673456545269534 136449141877706306) (.w4 241579848111165230 18655076824156499 154600442375241730 123923488138270994))) (.seq (.seq (.w4 227080004040459530 241159932463389270 10204509435396626 237217166370738474) (.w4 173494205349170626 147145891048264865 214136974272304082 117167715100462078)) (.seq (.w4 64389915722189894 114633521178281754 130255549978446858 125749910096514646) (.seq (.w4 227086828856349506 136448763855572550 124908487538577198 233979937914031706) (.w4 178389574780518678 83951297046321846 126456380868200834 241579848111165026))))))) (.seq (.seq (.seq (.seq (.seq (.w4 130259844890007827 35114070136920370 126597337398843702 136167473543450050) (.w4 128535730231774814 232291204037941250 93100444922481562 67907794549147418)) (.seq (.w4 225818958748911514 140671292298301206 129274755486257042 79728085871433694) (.w4 83957254216683902 126456380868200834 72694101950109971 65800434488772378))) (.seq (.seq (.w4 136730612559711814 241579848114966430 147144392175552883 160095917589467554) (.w4 123078071140947910 82404954188483842 92959960829069094 128848479968369294)) (.seq (.w4 125749957340630646 7677118894116438 85076866336751678 123920743834127954) (.w4 79730400787630418 136730634022361718 136167473622227542 214980458615213662)))) (.seq (.seq (.seq (.w4 233983416755228170 198901003859989454 157598041879413414 357858833929829) (.w4 171348723174277126 77902136168480926 208082951444696570 111396842406348650)) (.seq (.w4 129833672511129990 138843573136724350 135182487291888574 131663947009301078) (.w4 214980458506555042 9786699529653774 129552605509387430 79735159585181470))) (.seq (.seq (.w4 8938175981656758 212457180304762 167549463843635202 114353150042506502) (.w4 71991080124091582 216246430127164970 107736787258773590 64109046299167586)) (.seq (.w4 108300875384949830 136589879341683666 129978309790863122 129412276044238494) (.seq (.w4 126459193970203346 122797369166859790 77902123481368794 130115486760208219) (.w4 109707906673872390 147707973472158930 130256314488915194 176559987511334378)))))) (.seq (.seq (.seq (.seq (.w4 66220950400734958 130674820365487970 129271349677592330 240594599784290270) (.w4 41869701452077562 136167473615539770 77902123482287710 130396317422618459)) (.seq (.w4 167555137518374406 355243233053530 134619369765671890 138844608427135602) (.w4 77902123318972030 129978309789945622 136167473623928486 214980458615213662))) (.seq (.seq (.w4 9788396047896078 235209905866346042 130397223619986302 99152595032673874) (.w4 131663886979632634 129412276044238498 126599931458558674 236937005735156406)) (.seq (.w4 60734154573056166 137891761168516178 151222626782741841 147849952085610126) (.seq (.w4 4152943510224998 131804675967614978 2604345800723978 72270669581158235) (.w4 3590277094378082 135745454313506434 136167473503601830 124064006777933406))))) (.seq (.seq (.seq (.w4 102813225838352831 93383217012344614 234119262214229622 42574939391464814) (.w4 34695727433056258 137856310551054170 136308434453991034 197952721365438350)) (.seq (.w4 161641272556195494 23014601585397774 214980458462779982 41869701503851094) (.w4 136167473615539770 126456496835333726 235250054134435438 238904027643938651))) (.seq (.seq (.w4 130255691584439210 103375059065181162 135323233320634170 126456805975068438) (.w4 129971150087722490 236932263991250594 44828916793937466 241579848111165026)) (.seq (.w4 4856656722565767 123501000768292182 63967406875412478 135745454351391366) (.seq (.w4 2604345800723978 129412276044241486 238940856988277458 126736060429570801) (.w4 215975954 0 0 0))))))))
def a9 : List (Nat × Nat) := [(570,4928984674563255913994063885297042307603349562),(1060,5801009334517459825700214036176907),(596,4543769835713279108787394134523932),(1232,647099198732547983723674858997779292111767139808958783089782342926347),(872,62266136791235965055934542),(1119,1639300796005307668517788707509846941020307462),(553,62266136849789907171549262),(1671,510089028850544360961293951054),(979,11693429351154368269570094235020786207788032606240),(470,5152328788692596632217665464442958),(1697,12806765041756919431124277079853030833497922156466044406341664),(1647,15311883079544498159725)]
noncomputable def s10 := ReplayFast.carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s9,ReplayFast.get4 s9 0) p9).1 a9 = true := by
  simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : ReplayFast.Good4 f s9) : ReplayFast.Good4 f s10 := ReplayFast.splice4 h ok9

def p10 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 141938372028864957 171070186051801962 211108384014438 66224279161738630) (.w4 135745454425184798 41869701452074654 129971150087722490 23014442791934458)) (.seq (.w4 122797369230301774 131948634700713562 241579848111165026 193836151006235686) (.w4 167408610349614782 192288450766116174 161924504044635386 128569139604555190))) (.seq (.seq (.w4 197952210270754126 236932263875776526 122797369196742822 131945361956339990) (.w4 136167473623928478 214980458615213662 233983416755228170 161920277975695639)) (.seq (.w4 161953744304407990 128428178725473853 19351999532437634 4292976582004366) (.w4 192319038410653706 129978309844206730 41873176037232286 44832120621040270)))) (.seq (.seq (.seq (.w4 129412276044235906 114353673014188754 130397137786965350 3595963672104374) (.w4 109427170329036138 133490875802914410 233976153982309882 129268085399424674)) (.seq (.w4 129550135906736094 129978442928033566 174832406780123734 125467979905960094) (.w4 152918348502208082 57772758326510690 90284565552366966 111398186746973702))) (.seq (.seq (.w4 99434718624550066 136730621149515314 126459193970200174 44832120836525582) (.w4 241579848111165026 16719919090699894 189367635778275925 45954730655025910)) (.seq (.w4 130956741989699406 3593317931224718 139683196405878430 44829831521964346) (.seq (.w4 44403285352976082 130253806045955698 144613810337285562 126597393133535306) (.w4 131948634521934518 214980458608132374 241579848111165026 119841623169014350)))))) (.seq (.seq (.seq (.seq (.w4 179373418614295622 167551959291857674 4855467016657418 161922442562045078) (.w4 130253913544262822 144613810337285562 126597393133535306 131948634521934518)) (.seq (.w4 214980458608132374 241579848111165026 28222239916530254 43981665599423566) (.w4 4573991994328446 38739337038594186 6438935518845286 73538788886252797))) (.seq (.seq (.w4 136449137582741926 49159550477995822 38774653399926138 228772702210556086) (.w4 31455861628014698 126315321155587666 147146105805673506 107738127256063306)) (.seq (.w4 102247737448270718 110552331604002590 130115147424664670 63124725778157178) (.w4 161920050282563306 194010495363911286 9785114591429882 2608056797824166)))) (.seq (.seq (.seq (.w4 126597393230401134 129274613653248694 129552884783847390 194049184501796638) (.w4 77617908122979921 124346018473902898 215402666589622522 111396842406349010)) (.seq (.w4 129833672425019818 151224005391224438 140530675101930346 19774096039153118) (.w4 131100739417341954 197102858888085606 41873176037102986 129971150087722490))) (.seq (.seq (.w4 240594599789271546 214980458610885262 136167473624062550 157666393161535070) (.w4 128284464875898122 10203577549394686 193865896651980922 9785273563289058)) (.seq (.w4 144613810195598778 131807798348939338 236932264097418766 131948634700713562) (.seq (.w4 241579848111165026 8657118658991499 235949888930383134 130394633782367622) (.w4 62981926562106998 2890974703064642 197953198103925398 236932263875776526))))))) (.seq (.seq (.seq (.seq (.seq (.w4 131945361956343598 126599931458555554 41873176132393654 241579848111165026) (.w4 108439813357342735 197949208080875578 46095764605311466 51863274265314554)) (.seq (.w4 211129901061510 4151886907506690 131663947009301078 129550135901752994) (.w4 124771155858886430 223422616250389899 102248123970293182 23858966549826654))) (.seq (.seq (.w4 135459894821716070 126456651350219350 41873175923592718 241579848111165026) (.w4 233980487589369226 75688145046018742 108301438011644469 129837486397132410)) (.seq (.w4 132506267342406702 46095343537032626 161501333921268670 227084174652543602) (.w4 128569616295464574 129978309790207766 129271405413863078 41876543286745054)))) (.seq (.seq (.seq (.w4 241579848111165026 194049154451179738 24703322625737557 125752877988122194) (.w4 163611820768169558 85219583788651430 82545378136755190 157276099689909882)) (.seq (.w4 18791832790964746 178528808984708462 129835669504986150 23436556469601674) (.w4 148552527211725478 221174033309700718 237217183535402858 124908543275109998))) (.seq (.seq (.w4 233979937914031706 129412276044235942 144610202500274898 47892681208437430) (.w4 27093467817640106 38915120268640274 139826553735414854 125474395435405194)) (.seq (.w4 128284464971451970 31736421767250090 130256314426787582 99434525262418914) (.seq (.w4 129978309789945614 233982635073670622 194007905565737238 85783452875948090) (.w4 111396842391800182 136166649004493806 64109213861218522 241579848150617162)))))) (.seq (.seq (.seq (.seq (.w4 144615111632555046 45951835917811823 8936948743603946 127585093877042990) (.w4 79730916174007278 178528882030218230 40607178570271782 237217110543896450)) (.seq (.w4 126597337383898754 136167473623931574 141481122439171678 62983945239462122) (.w4 130258942948085238 158543793658726990 136026929431645782 233979933619064410))) (.seq (.seq (.w4 221169025408107686 147144323369733730 126595804001405794 178528882030218230) (.w4 108300836851486302 155695608672754358 130397219357393882 158544283378978422)) (.seq (.w4 124908672127798870 102248386093059674 147144323401845854 126595804001405794) (.w4 178528882030218230 108300836851486302 34274329869785782 158540898865317610)))) (.seq (.seq (.seq (.w4 48767397481091386 237217797777719302 129271405413863022 129550136001763294) (.w4 107456965953130114 79731942629642326 110691991049408014 109430769628156882)) (.seq (.w4 156047103516937222 62277384566804977 114351066982321786 197106827434070414) (.w4 129978309705270534 136167473623928478 126597230028721758 99155969858571818))) (.seq (.seq (.w4 171210923496507742 107457897900348266 107737148011647062 111395678486072162) (.w4 178528809035959370 140108303689649190 126599931458555358 144610202423073274)) (.seq (.w4 2044681638976182 129412276044241038 147147809870027474 73115081618164578) (.seq (.w4 114353064088766486 167551289261493002 195696845626478202 123503169915786138) (.w4 161641813721027154 158122530333459110 147292218 0))))))))
def a10 : List (Nat × Nat) := [(69,7600846776273921122382),(1027,62266136845279157362999313),(1378,62266136782228762579812369),(1571,673501647507979531222736052234),(1123,685984627116375400713345393101465867634237873001098879542857097725991970136164661091747448169053756706595036458825900038)]
noncomputable def s11 := ReplayFast.carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s10,ReplayFast.get4 s10 0) p10).1 a10 = true := by
  simp only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : ReplayFast.Good4 f s10) : ReplayFast.Good4 f s11 := ReplayFast.splice4 h ok10

def p11 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 135888794669879693 237217213605023498 129271658821258862 233979937831589854) (.w4 136167473540173242 144610202609061470 221210068050451126 158155683149320781)) (.seq (.w4 238765085363864645 43421486010405806 114773665994444350 229197105182740034) (.w4 107738200339451990 64107878095194978 47924969642856154 62987149345360966))) (.seq (.seq (.w4 158122530322715602 99431097979178514 138841511734086702 39340236173285898) (.w4 10345788140619134 494095365768838 4573970519228438 221169089655931018)) (.seq (.w4 144611576847865226 131945361956340902 136167473623928478 214980458615213662) (.w4 233983416755228170 31595855107031318 123780932955377218 123499098302384246)))) (.seq (.seq (.seq (.w4 98870909725641298 232710783589223978 135463979448468766 129271401123614490) (.w4 9788395941599198 130679493177181434 126597337302243926 129412276044238498)) (.seq (.w4 44265859253082834 240594677050443450 177684886761675223 156150251428053026) (.w4 136170759277186630 126597182784081502 128144122629000230 3166634411888654))) (.seq (.seq (.w4 57742321057989138 44123124655263274 136731235246348758 126599931458555502) (.w4 144611679933373110 2181682362909946 129412276044238402 156185195122596562)) (.seq (.w4 229335308622826169 117309187146847190 97041627201080310 102249086079010590) (.seq (.w4 188099628300569674 128002667715040338 136167692671586058 126597230028721758) (.w4 128144122629000230 129268347391512590 96583003100223454 178673240225286614)))))) (.seq (.seq (.seq (.seq (.w4 107738127328287118 64108878831356798 108163814397250634 136167692671585910) (.w4 126597230028721758 128144122629000230 129268347391512590 208893301219203038)) (.seq (.w4 111397563976714278 126313302571816974 152631152711632314 124908693595031126) (.w4 233983416837541466 144611679973738906 129412276044236026 114352891351243474))) (.seq (.seq (.w4 165686892295822006 216669046378923614 24560506378061546 10344220427223046) (.w4 194007591927873846 129271555656323414 44828852366415838 128423024703898754)) (.seq (.w4 241579848111165026 239186481840820567 129132093853338718 9505701298373550) (.w4 156148245487228938 129271302219694142 129837473614993374 129412276044236026)))) (.seq (.seq (.seq (.w4 102248642662603474 114633581324605226 80016634561894826 102248642718830166) (.w4 98871781555901666 172336947931713146 62987149448646258 129129087456579190)) (.seq (.w4 129552824560062218 129274755486256926 86490327201552350 128565102284049982) (.w4 144611679861934126 221596433641997670 127721192733481450 47752317246833950))) (.seq (.seq (.w4 127582512581380422 212461335810058 218217244664725846 104501238110556634) (.w4 63968317441509278 111397095789759322 130255846370511946 136730638315756010)) (.seq (.w4 126459193970200174 240594075898416654 129550097170893210 128289593067769630) (.seq (.w4 128563959796009038 144611679861934126 68472037331212779 123501121173789098) (.w4 129978309883266646 241579848111165026 240594599866732122 73679998687189498))))))) (.seq (.seq (.seq (.seq (.seq (.w4 235985996798034198 94505294466059853 236935429427105270 178531111225329602) (.w4 103375058972904306 62981978161612766 98449848183360094 129133253447977186)) (.seq (.w4 149253452993206834 70731710138042 128283627245738474 73678053056122438) (.w4 139686224388099522 135604557945311546 237217209310711574 129271194960596590))) (.seq (.seq (.w4 233979937831589854 86490528942850326 133493920903269994 129412276044236026) (.w4 46096579537115858 233978322918903366 74781942415638 49891450370721154)) (.seq (.w4 126600610072301298 129552880389003958 121147165533736734 216666765742247545) (.w4 9503837184004046 129268347332526318 59040744530057182 24418274241217902)))) (.seq (.seq (.seq (.w4 134616930178106610 240594599887441770 121108528010169966 129552884708347518) (.w4 129837705439678238 63968562320540343 129133219092304826 223143211301274294)) (.seq (.w4 156152227025194562 131945361956343558 241579848111165026 109430537697299934) (.w4 128145445335407286 110554744340844558 215401309516138266 109427209106556750))) (.seq (.seq (.w4 102248642717780378 178529479074716302 157696645834408878 129133219133194458) (.w4 233982635073670918 10207430147771962 2182816377012226 156153313723485762)) (.seq (.w4 237220378987400814 129412276044238502 8098325266012882 128424343253225858) (.seq (.w4 197954417955114586 70680252191346 136167473646605702 126600610167983710) (.w4 55349831001381558 130113734317769538 128989887457334190 11192888789501218)))))) (.seq (.seq (.seq (.seq (.w4 218217244718727498 68612714697920986 111397095825278746 233979933546188586) (.w4 203299264117148710 212809224356182 128286242995377634 166146645882898510)) (.seq (.w4 240594599787565398 136167473624062550 128564737367150174 128141781794621486) (.w4 55844159187914766 38492581388161893 126738014566023674 178531111229004366))) (.seq (.seq (.w4 214980458422011442 197951239559649786 212298208842354 15696252311115234) (.w4 156154159647752754 241579848111165026 129978412860643926 74805889992166982)) (.seq (.w4 144611679861936514 35115414387722319 125750725182066226 103095817365163538) (.w4 63967351069805638 114774439135218258 195841010498867282 130253926363501078)))) (.seq (.seq (.seq (.w4 74805915895007458 123921606972608070 48767397343072642 193872734240047106) (.w4 86487952015300066 136026929412640362 129978309790863142 136167473623928478)) (.seq (.w4 214980458615213662 233983416755228170 156187840900563222 238341829252553269) (.w4 51443368193628578 165020196304391698 46233903576191466 135888060326281222))) (.seq (.seq (.w4 9785277800189722 129129087389601338 33710887051267946 126599931458553606) (.w4 233980839695817398 241579848111165026 57744601786289774 57915325482733938)) (.seq (.w4 48628300477695210 40608260845932150 230881217636925686 138841795147535866) (.seq (.w4 129978309790860222 240594599784287910 136167473540045306 156150174143024734) (.w4 230918974851714650 126319126406959029 175717130192754354 236968702454990870))))))))
def a11 : List (Nat × Nat) := [(1123,45362217830661559555772183609637879825),(1027,7600846769123739942929),(1378,386594999607497436427503150989265678319628),(1530,4888642607053939007036529245765648),(1116,115457138711693739864629279),(1109,7600846769124746731598),(1640,62266136732661677612810271),(1683,560252408688360017022769213353289685724427091470491286937991815806087973211375736462617296908)]
noncomputable def s12 := ReplayFast.carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s11,ReplayFast.get4 s11 0) p11).1 a11 = true := by
  simp only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : ReplayFast.Good4 f s11) : ReplayFast.Good4 f s12 := ReplayFast.splice4 h ok11

def p12 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 93382164704598605 8240103184602374 237219077644943422 126597229926616686) (.w4 156150173956905466 240593178232557146 45391780719036238 230883773168160322)) (.seq (.w4 129553271229317398 236974118450171678 114773378198080069 45957165948405782) (.w4 353336364568070 236935798756803978 129978309790207766 129550131606785698))) (.seq (.seq (.w4 63268873447608094 80015822812942678 128426898848684726 9788301454280750) (.w4 93492108425891386 130254781179692842 161640860321650482 128430188856416750)) (.seq (.w4 230883773168159478 129978309783783650 233983416755228170 41733078495592726) (.w4 241579848111165026 214980458535651078 2181742676711843 166146521505267714)))) (.seq (.seq (.seq (.w4 120545628620557990 114353716993131730 130394792744389386 130256400248799254) (.w4 238486634219766070 131947436355158078 63262774691433994 236932525927633238)) (.seq (.w4 128425219543991562 144611679861934126 129274725418867106 129412276044240862) (.w4 222478024006114002 130398765589136857 153057909258257618 43143099006652518))) (.seq (.seq (.w4 71861295449574 50174428574973970 222439837456205194 45388804435414738) (.w4 73678336573902398 131804675907721814 233983416755228126 127019996438921494)) (.seq (.w4 129412276044235938 129272148379507410 82931814717528030 96336900480239402) (.seq (.w4 79733707915462450 238342804271992246 23157014315860262 53972828931952098) (.w4 130254029429478298 189227048549154830 126456651270915358 138560470484058390)))))) (.seq (.seq (.seq (.seq (.w4 197947537347252098 129269313673564010 41736007661852638 237217003243114838) (.w4 129412276044238502 73679998821669586 107598300402324479 214134603295558494)) (.seq (.w4 114351187210864858 125049233576630902 126738177869415862 161360566416116782) (.w4 46233903464255098 193873017707888642 197947537385002466 33710865576431486))) (.seq (.seq (.w4 63268546978188870 144611679998248098 240594599884423446 131663947009301078) (.w4 129412276044238498 240632481398463186 68048708130768865 153899585345358514)) (.seq (.w4 234015405680037314 9820358982178185 199780118253340601 140670909931787002) (.w4 129274755486257046 144650296024569822 129835837029948021 70022417459382962)))) (.seq (.seq (.seq (.w4 64107890959518802 135605786366774218 129412276044238614 123925919179807442) (.w4 156190770069703534 141233456249768905 157559580434961426 156150539109597266)) (.seq (.w4 56791551639490574 126313323994613426 131947436428693094 212963849737874) (.w4 237217003143108066 136167473623928478 129268424808926814 156187690586413022))) (.seq (.seq (.w4 233981226426636917 128952655484096046 26531600140671018 30190143431316910) (.w4 31743401093301318 131100881029631606 205406710114484306 224269021176598118)) (.seq (.w4 212298097164454 124064118443021794 8521178728432586 191615398213649258) (.seq (.w4 136167473623797358 11368531696881246 30189967244853793 238339479891153766) (.w4 64247632012841238 199778795372613238 124201235065015866 179796120763302210))))))) (.seq (.seq (.seq (.seq (.seq (.w4 42854575970259286 140389937583297862 224269021176598118 131665935458305730) (.w4 58617767357517474 197947537226400714 193865892366454438 129412276044238350)) (.seq (.w4 129271349677595346 170227237405169630 203865525572666238 64248744449085718) (.w4 128145398196275118 2889119388991854 204003239398804918 140249200110408094))) (.seq (.seq (.w4 12040397621759894 131665935458305138 193865892375367330 129268424704986638) (.w4 237219077502343134 129412276044238502 170222581840059090 110835468848529914)) (.seq (.w4 199778975756650386 140667512635851830 129274755486257046 240594694225860574) (.w4 188098773544502327 38777140265685466 241579848110512258 28786658756496986)))) (.seq (.seq (.seq (.w4 30193386039874878 129271349677592346 5876981997702642 31742387541184117) (.w4 129274755486256630 170264518905239518 169240684535940401 47077057080006950)) (.seq (.w4 8521178728432586 30755167958406650 634089684140042 131663886937162954) (.w4 241579848111165026 240594694225859302 233980048332787254 17809561003689686))) (.seq (.seq (.w4 129552824654302862 129696967951322910 214980458422016694 59608593793122546) (.w4 226517758569546046 75225345178142002 211473676308070 70972309837282)) (.seq (.w4 34132627057743238 197947537417506394 30755047601281622 138561904923705354) (.seq (.w4 129552876094035622 30793698009616158 106332689398041689 62140233352416874) (.w4 154747137069090518 30755051785617490 204003217776905782 129268424591868182)))))) (.seq (.seq (.seq (.seq (.w4 197954619739150302 197102858895298214 70680252059294 136167473619080582) (.w4 129978309888511582 106189825944092995 130256507714475026 241579848041694950)) (.seq (.w4 240594694356012634 99434211815359339 129412026844122746 240594694224681682) (.w4 129831061216985963 99437372968996470 214980458615213662 46626250015051366))) (.seq (.seq (.w4 47078526165519878 102248024085726914 135887222657190870 169698510944931602) (.w4 163470958618544145 157556346325766814 179793969000678878 135745454467649030)) (.seq (.w4 129412276044238446 214980458506558162 227928341902724710 160199934134652474) (.seq (.w4 143204906300277538 4292525629310122 111115632565519446 129834733370149834) (.w4 179795167298519070 130394719680663158 197953838054709582 52988856408542886))))) (.seq (.seq (.seq (.w4 126599385877513922 131804676007595630 241579848111165026 30758483573016630) (.w4 40856012887756358 157556900309307026 207665429126778474 227928204271619706)) (.seq (.w4 131947436404837978 126599287093134478 241579848111165026 129691852645800534) (.w4 11333291293874870 96336946664017466 56791551639493202 207802880875758906))) (.seq (.seq (.w4 64107886664550426 14290951838435246 135886183327406414 129271667415256850) (.w4 197102859073427422 131667159644835342 129412276044238498 129691852640164562)) (.seq (.w4 11333291293874870 122233629105494351 23156223955503006 238339896599317986) (.seq (.w4 241579848110512634 240594694356012634 123641665275232690 60135579914012494) (.w4 207802756411229774 67907790261786114 1020378 0))))))))
def a12 : List (Nat × Nat) := [(1683,18943649103161209166486842520425963545),(1709,927837740371550286),(1662,626465669372135084674356764817),(69,386594999607497436427503150989265611210764),(1027,626464762862237800140617555999),(1109,21468102513276831191205558078068203536404929830918),(1449,2620617982577738182512351228807265756668592134),(41,117610010256384112581202563022934601405829746541340519989812045154303827173382),(1209,5192806942727421478593329055113275),(80,319899656076359280058506246392201001140230),(218,581894084600915467065709568078),(334,707829528780881077996767542429947091468318),(1205,5132006769844350473883810419335198),(1619,2620617982577738182525045023754249300609171462),(1277,5798538151604456708424140165201046465862393886),(7,389101849038790068569026742908084447047939165777299540722077807117957346413497785208019574814)]
noncomputable def s13 := ReplayFast.carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s12,ReplayFast.get4 s12 0) p12).1 a12 = true := by
  simp only [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : ReplayFast.Good4 f s12) : ReplayFast.Good4 f s13 := ReplayFast.splice4 h ok12

def p13 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 31741034647060509 135886174785572470 129412263164841730 15276578169494226) (.w4 73961331906118742 65798549158956646 198515562805038662 58338311222788938)) (.seq (.w4 67907403790225922 238059413736984170 72272679625365262 60872805590172622) (.w4 30758097020323662 129271525676877878 203302644296652766 131804675970236422))) (.seq (.seq (.w4 193865892411540018 129412276044238350 128567662235818706 68193735370309954) (.w4 65796732223555390 236653997301499822 9503695442346378 128423922351938170)) (.seq (.w4 135319440918255950 131947436404837978 126599287093133602 241579848111165026) (.w4 52671351956642390 54537509949476374 62844985878972026 178528431119863374)))) (.seq (.seq (.seq (.w4 64530305325535162 68048665150949150 233980758122630774 128430231770696066) (.w4 2322230958689998 124904866775105598 240594694356012634 53692968985630202)) (.seq (.w4 131804675970236422 126599287093134978 241579848111165026 47041852422429270) (.w4 128004531704759886 161077270393065082 64390590034677834 136728542322558746))) (.seq (.seq (.w4 241579848115097490 240594694356012634 191614114058375435 204005554357600310) (.w4 160797259927850566 238339479861136866 128143778950484246 131947436325408518)) (.seq (.w4 131806672946665106 132226935620305458 45813834220897158 237216900126539778) (.seq (.w4 131660266218786414 241579848111165026 153515976106515126 11194898886365525) (.w4 203999390953181026 129271306538778866 12037081970579422 133212055148756998)))))) (.seq (.seq (.seq (.seq (.w4 71766871442706 129978309781427590 129552875983539714 240598108775321374) (.w4 56789012287164682 105735264874857422 207803817214414158 73963819835658006)) (.seq (.w4 124061034625568378 129271164815610122 203302644296652766 131804675970236422) (.w4 126599287093134614 241579848111165026 11333218371836502 119700891109331211))) (.seq (.seq (.w4 120826623629790138 130396630980823950 241579848115097490 199744905019068006) (.w4 62142698658005378 68894374415109738 241579848115097502 240594694356012634)) (.seq (.w4 65233906960339287 69033849074419490 13585078380070734 136167812929618314) (.w4 129274755486257046 89691530505295838 174870265711364254 38495532044326310)))) (.seq (.seq (.seq (.w4 136026925117670466 136167473623797414 214980458615213662 180779273138506499) (.w4 62138816012815310 215117553838657078 241579848115097490 240594694356012634)) (.seq (.w4 105628250336463354 111115632662646338 229617174525316042 209210182770825846) (.w4 74380065510460162 89864075426205130 127861054140778266 131807897139481530))) (.seq (.seq (.w4 241579848111165026 10203624896138854 8098966263366530 64531532606967362) (.w4 229617174458078226 129412293222663910 129696156202375890 229581054876916406)) (.seq (.w4 159387166328556486 77619123650496714 16964818186866258 38352140366843374) (.seq (.w4 89864075432758018 135604472153573146 136730621149515562 140530657893748530) (.w4 136167473623797414 214980458615213662 30998603486662246 138561213578151290))))))) (.seq (.seq (.seq (.seq (.seq (.w4 168819803672874638 12596308038720042 130255760375612362 128423922351932686) (.w4 133212067973632266 10203813768138438 70736000254098 197108768967950342)) (.seq (.w4 131804675907718670 197954619818577498 136167473624062550 168920517442080350) (.w4 224265207178789746 138560161249170930 237213404060259038 133212093651688146))) (.seq (.seq (.w4 129800336005992110 238344887356299394 38920639496394114 11894617721081406) (.w4 2886039941484090 210332479159340922 10344967934383578 212040389296278)) (.seq (.w4 135604489217446622 110834605460885254 11334876207843106 129978262545043250) (.w4 130256232817954462 34136183293546106 197947537417506394 133212093742783062)))) (.seq (.seq (.seq (.w4 129412276044238522 76378635475666 45673225581690962 129976256784566362) (.w4 128563955573788318 130256232865662986 107032820645564898 135464009408254986)) (.seq (.w4 197951256883039846 136167473624062550 210302179446689374 154741235666583594) (.w4 237217166235861074 233665834952229834 236931877451530246 128426872988965498))) (.seq (.seq (.w4 210336086984820830 72413361243230942 129271358159131514 131948634684856286) (.w4 129552876094036522 106050613181484830 11334876207843106 135464009622687326)) (.seq (.w4 169979681072418406 10348309235571185 2182820500281934 75226487600516670) (.seq (.w4 34129100967579194 136167473622227542 240594694380785246 214980458419785162) (.w4 210754403846101627 9503549518446894 128141558316991758 74665156797075006)))))) (.seq (.seq (.seq (.seq (.w4 73960584622049346 169941485926288966 135886174768139722 129696156202372882) (.w4 106049724228507130 180499095198173210 130397416994701634 131663886982781482)) (.seq (.w4 241579848111165026 1338859427238623 210755353039798542 123501065410117690) (.w4 124202987519151674 207801171516393466 135323018598878094 129271349583089430))) (.seq (.seq (.w4 197954619739150302 136167473624062550 180499095198173210 136874579857441090) (.w4 169944367748681482 193869994268333927 10203783585923078 237216955789672806)) (.seq (.w4 129412276044238446 238515118267505362 62844792551447025 86483777273266742) (.seq (.w4 115901090644168162 12878448716219834 153902540343941750 140674397503294318) (.w4 64248744466648982 106751337044315106 135464009408254986 34132627098111490))))) (.seq (.seq (.seq (.w4 235671356160413242 237219077617031862 129555418714017446 129978442928033566) (.w4 160935471979993723 128148761084493886 235670110620292954 214980458512846446)) (.seq (.w4 237219077718478438 68191468609670822 11334876207843106 135464009622687326) (.w4 238343633195799263 2181501938372162 241579848111165026 58588412539244134))) (.seq (.seq (.w4 56792887476160190 238342911639486830 153901659890980398 129553142391965786) (.w4 214980458422144798 241579848125713974 130223841356746342 232572661644070290)) (.seq (.w4 74472621674878 2891537523350054 128007224736678262 129693613582389466) (.seq (.w4 68894236871301814 129268428978325274 237219077502343134 157841248692014758) (.w4 6035 0 0 0))))))))
def a13 : List (Nat × Nat) := [(432,5798474173368351980194188437353218569360859166),(1449,707808593419660102998222992141632726851614),(1459,631417430230369975264940908691),(750,5132031528040857671568185938133070),(1109,6021636807074529292486891790344667148575014941),(1528,510084192593859074984413610017),(704,79426504779676764263674033439411003470),(80,581894084600861387031910506502),(1494,24426876850002576512719959321487745035),(1207,510084192114095073991747657734),(1497,120900182808232039934959627),(1508,1846955065380309576298984363953521832622818093524258459132168170102790)]
noncomputable def s14 := ReplayFast.carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s13,ReplayFast.get4 s13 0) p13).1 a13 = true := by
  simp only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : ReplayFast.Good4 f s13) : ReplayFast.Good4 f s14 := ReplayFast.splice4 h ok13

def p14 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 169944419282392977 180499095198174114 136874579857441090 212341853949202186) (.w4 232572550064576893 136726781358571798 240594694380785246 129271302223758210)) (.seq (.w4 18371431808079838 196962117129147782 129971330539392578 104782296437819162) (.w4 129272569259298354 64248744542148574 136867553338526690 131948634684854026))) (.seq (.seq (.w4 241579848111165026 193866450861070227 128007751841710946 136732390766218754) (.w4 240594694380785246 214980458509828994 170085045186368227 18366244387357778)) (.seq (.w4 63969154979397862 127863205872733146 214980458548495310 107032820610307942) (.w4 135464009408254986 129552884783846906 128571068044480286 58899245557979026)))) (.seq (.seq (.seq (.w4 31455371978802882 129837606592775606 153762975411670498 129412276044238394) (.w4 34276920781904594 128570127526334042 193867636266927811 57248875591309910)) (.seq (.w4 170224129008143989 135886183325172614 240594694356012634 71555387329986) (.w4 14285900945889746 203297382999197378 131948634684853870 214980458517040738))) (.seq (.seq (.w4 106751337044317742 73962740729450398 240594694353522246 107032820613054986) (.w4 241579847994905610 130223841258835762 128002624870878062 169944419183957906)) (.seq (.w4 107032820645563298 136871341342135306 214980458615213662 205653001901903462) (.seq (.w4 129834303848516834 62137488910519926 136871375810397910 129412409198317454) (.w4 129696156202375890 110833969781742262 63968652448302882 106892078868270042)))))) (.seq (.seq (.seq (.seq (.w4 17944619357670966 237357641845768270 109569080482925626 129693884174896746) (.w4 493193363790518 131664153225135302 128004012041636942 126598879179247226)) (.seq (.w4 129552824443933298 136874579857444638 214980458419654410 201361203181427291) (.w4 201328900614461201 128430201795186234 237217179245415278 12177750755315290))) (.seq (.seq (.w4 138702642412060682 130396549343676442 126598879179250218 135464009408254578) (.w4 129552876094036662 237396330915237662 62843250807347021 214980458517040758)) (.seq (.w4 128004012041636942 129413628946353786 209949282287557330 124203043388460613) (.w4 209917207494332334 128004286981151274 352215459630694 131664153225135298)))) (.seq (.seq (.seq (.w4 180499095198174150 129971416395746830 241579848111165026 128535755902750514) (.w4 141233859940651618 129696967951323618 129833676742365919 128145862075289058)) (.seq (.w4 128570037201341898 169943659077244506 135885947097389610 140530662278631186) (.w4 240594694356012634 492720924331858 42854575952954566 106049715546821958))) (.seq (.seq (.w4 107032820614761550 11334438139401226 129412276044238446 169979835594644178) (.w4 232572490016168297 103234089596814210 129693879879929642 42854575978126006)) (.seq (.w4 64250681505289542 180499086607977442 129971416395746830 241579848111165026) (.seq (.w4 34276822003027762 214980458548498042 128846126436092791 89441437704720398) (.w4 128991244692162718 170791932335163050 121952995888402866 193587565805112722))))))) (.seq (.seq (.seq (.seq (.seq (.w4 136590918743294926 237217209310318354 214980458512977806 17244579532836454) (.w4 39196702619927950 42854575998436670 63969206528578886 64249861136124890)) (.seq (.w4 107315455248763874 180499090903075966 129971416395746830 241579848111165026) (.w4 47259855303806770 128146175515758901 146719224613246550 34276675963655726))) (.seq (.seq (.w4 140389937581592186 15411951347371622 64249861136123794 106751337044315106) (.w4 135464009515602954 58339539517115970 214980458419783082 42854575996607066)) (.seq (.w4 56932332110812486 129552824443933298 130259917904744222 165581577443312958) (.w4 161081247461083190 128426808576773682 56929871121024634 237355215194096518)))) (.seq (.seq (.seq (.w4 12175594541353926 42860073500085218 138701865161526798 129975247477997890) (.w4 129412276044238494 129696156202375890 58621756304366262 192464414603411458)) (.seq (.w4 131664140290297686 191474264693509842 28218744759190370 217370839654531074) (.w4 125615447651193014 57069319995330258 12034852739519811 152211448533550310))) (.seq (.seq (.w4 191474918543920510 192464556235227218 136730444982584574 129552884683971158) (.w4 129696967951322910 214980458422016694 192497610276274426 174870261395559473)) (.seq (.w4 23433670253153898 167689892205891966 194570765361679830 211108469735466) (.seq (.w4 115897688891398774 40602827670229294 129978309789554170 136167473623797414) (.w4 34132627164827230 11329636448276058 168539143592709690 138139743958402130)))))) (.seq (.seq (.seq (.seq (.w4 152211448533552986 74946627591146858 131663886874118234 241579848111165026) (.w4 11333441813155430 154782613501707210 63969051880002569 38915434017787634)) (.seq (.w4 193303307475812358 138278797948819046 129978309790994186 136167473623928478) (.w4 196719898350128734 126315866609095545 129414904579560866 129696156202375890))) (.seq (.seq (.w4 124060441854417590 75365786274666671 2891760797552210 106754846175464886) (.w4 39061750511634790 216442740474018 10344723054133250 9506706251252002)) (.seq (.w4 154744787646349374 129975247478002146 8803435389587234 129268424767116794) (.seq (.w4 131948634511054814 241579848111165026 129831039697850671 130257998102207094) (.w4 136167473619994198 214980458615213662 126593716744556134 160797126788415971))))) (.seq (.seq (.seq (.w4 10767605573815778 31033546043359234 2889119392662350 129412276044238262) (.w4 8797134668765906 1760870048110767 1235286282535758 77617637533224529)) (.seq (.w4 75370261976438 148977557068385774 174871025947837698 129971798515060282) (.w4 129693613592219550 238343010423216822 210761172714062330 197951406991017090))) (.seq (.seq (.w4 214980458422015446 129552884783841602 26571573358956318 238344384816681990) (.w4 16965651248775674 147147475906924858 79308961438045150 106893251389884310)) (.seq (.w4 105908200599914278 196686680885891374 135463962184843514 136308224095358770) (.seq (.w4 136167473623928486 214980458615213662 241263962813959890 129834269456796714) (.w4 23855865476746866 163754993552790198 4791 0))))))))
def a14 : List (Nat × Nat) := [(1208,8356862840897082064729100255731771),(824,145985393565235598733598798),(1430,86441664383098256839909383),(1491,76170960639785874448457806),(80,7600846769123270180923),(1360,1544899190078745857136188569413452023750855552616156618777),(1367,2942582275137224533673942507056947919704459981221680898073),(1397,280421750187092240821333424538317561782279),(120,24910543555388658034207331109671111354807173662137339963990048),(8,187856138768345585170003764071803702575115),(188,317311007283039302812616338656754895975486200668749855),(1099,347124572207851019717887533338161802641439),(1197,325957463939536947963278054811684211815187277838895598707308661385232005855476775853811179532)]
noncomputable def s15 := ReplayFast.carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s14,ReplayFast.get4 s14 0) p14).1 a14 = true := by
  simp only [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : ReplayFast.Good4 f s14) : ReplayFast.Good4 f s15 := ReplayFast.splice4 h ok14

def p15 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 129271349677593269 240594694252730334 9500096144278614 136167473503470850) (.w4 128423213899779678 229758258823004482 23862277924261246 129271560036221582)) (.seq (.w4 74665148237158366 129696967951324878 57073025671338678 180497068012147134) (.w4 38074041143072250 39059014714858186 212457043460226 10625996050989070))) (.seq (.seq (.w4 45106620577284386 128145398129819718 205408642804025398 136730603987340870) (.w4 129552884783845170 129274755486256926 133496850072410078 88845263033663810)) (.seq (.w4 78604578117061898 85359655433473122 29349102939082354 135604399020770082) (.w4 241579848115228574 85396403302370906 126315858120216805 2890403478966322)))) (.seq (.seq (.seq (.w4 237217213604763130 129412276044238502 173213026837797586 196545187574782361) (.w4 39899239060275414 70375187087378 38915107420308578 129552876095865918)) (.seq (.w4 129274755486256926 128430300491618270 114356208058795107 85358491628012198) (.w4 74946636121309434 233981269273020470 238342855808716138 31596534680060766))) (.seq (.seq (.w4 129412842976379774 129696156202375890 180465367844461238 64109188082766754) (.w4 109569733275618378 221702328222813962 117728874052522070 79731276915215606)) (.seq (.w4 136167696965635118 88282987401514786 88737119006427406 64248615563103502) (.seq (.w4 176842162513710042 129837181454322786 128426933236470878 31596534680066678) (.w4 135886183325172606 129412297525104394 129696156202375890 211001636239907510)))))) (.seq (.seq (.seq (.seq (.w4 140530666461400362 60735305513930286 128283403904549970 113086508446188314) (.w4 129412263164972150 113121701224848082 42010438992203321 129412276044238522)) (.seq (.w4 129696156202375890 232041279678913206 213432294596742385 130819496404386638) (.w4 176418897811412474 30470883861792254 70375187087698 38774365636723806))) (.seq (.seq (.w4 128848621700976110 34129109470350434 175433134035504710 106047799967945186) (.w4 106751345629662478 140530666573597666 125612363858644646 31317997442371282)) (.seq (.w4 130118368667435694 127724869293250794 129412843083337318 147147809832278738) (.w4 116604601902500714 178950149649271818 136871341441094666 129412396309614366)))) (.seq (.seq (.seq (.w4 127723993118218962 79731277020695823 102814243705786454 136167696965635046) (.w4 113191684594405154 220747487189077134 213054036576014 140385977504038934)) (.seq (.w4 240598108775321498 129268424703151666 128247370316191710 2463058636900446) (.w4 214980458399334674 129550234792169062 8381252989030174 172018343994265154))) (.seq (.seq (.w4 159811311524315446 176418897866329746 10203470064321770 126314105679316758) (.w4 114071327202153338 64389516292852850 128846547134123250 96337321277066818)) (.seq (.w4 136871380113362190 129552884689869398 129274755486256926 11336710179985374) (.seq (.w4 127723993028169270 24138049081478415 65658726337382691 86488926913365918) (.w4 169237008065039978 123497234203217466 2322712028321810 134619644781462658))))))) (.seq (.seq (.seq (.seq (.seq (.w4 30471180223584558 211469158515394 10625996050989070 237217170654953762) (.w4 131945675399040622 129412276044238498 128004819552639698 214980458422016630)) (.seq (.w4 68292908110905594 86485241835097174 2889029149070350 140389924700360118) (.w4 240594694380785246 115901404028113935 40603033941511942 169206793983819842))) (.seq (.seq (.w4 30469844671991514 70375197704898 129832843434590774 123497234246864442) (.w4 130674828821467834 128004819552636526 226661644162106314 129549203997917222)) (.seq (.w4 129274755486256926 226802569563707358 12033061725341062 138278797948819046) (.w4 237214078169058942 129552880390835822 129274755486256926 17845750186711006)))) (.seq (.seq (.seq (.w4 180499060887981021 128566871839281070 136871341441090042 240594694380785246) (.w4 154741824196120114 154041366561590543 64389370268421470 104079682737343438)) (.seq (.w4 106365704870628106 113226769060401789 114072224800378154 64390529906576490) (.w4 175432657330046750 79734798826933254 130115052952027642 62561676999200362))) (.seq (.seq (.w4 117590146708604666 135464554977756026 136308412980465446 241579848115228566) (.w4 240594694356012634 102247909337501999 161077978974585198 140671842043369166)) (.seq (.w4 129274755486257046 154783395186153438 140670909931787821 31356647963037590) (.seq (.w4 2610109752610429 86488523210556218 183036377265933794 62561775895252594) (.w4 129552884693534458 64390787619819294 106895583624891338 129412280317183774)))))) (.seq (.seq (.seq (.seq (.w4 31318225192557266 129270636587321274 225362915956037598 178667205909217318) (.w4 130255687347932738 240594694276454786 11329636279849262 147145203917982710)) (.seq (.w4 180499692265605986 129411352565320670 31318225192557266 129270636587321274) (.w4 23156313169172446 178667205909217358 180780793572953706 240594694276451182))) (.seq (.seq (.w4 8797134695894530 64390787604611394 147145203917982666 180499692265605986) (.w4 129411352565320670 31318225192557266 129270636587321274 178529465039427550)) (.seq (.w4 191474927060720246 229754836772127622 11333523314118254 180499069428501586) (.seq (.w4 129411352565320670 31318225192557266 129270636587321274 1341551502530526) (.w4 114350096201749462 128427431452017538 128288317411756126 147144907427748226))))) (.seq (.seq (.seq (.w4 107736671365436382 102249047413295998 135463064604182302 140389804441276210) (.w4 241579848111165026 240594694356012634 225362915980935490 136167473723146278)) (.seq (.w4 31595912105627230 1378751194402370 211821380961357 148973438194881386) (.w4 128144513249253778 75368754088709446 120266280720862126 116602974114483334))) (.seq (.seq (.w4 135603918063864842 140671296593268522 136167473631924110 214980458615213662) (.w4 102953392009055794 148938890766126694 39054728180728102 75368754183212602)) (.seq (.w4 162065314762395242 64248615600064422 112806605312035802 102953391919005734) (.seq (.w4 136871350047674126 136167473631924126 240594694380785246 129268424728052034) (.w4 112840187681118174 69599161265886765 111395678486072190 98012234))))))))
def a15 : List (Nat × Nat) := [(1714,631415918556469520527327346737),(606,42041014008594668383836876337102356505),(1303,347130055983341784693190192468861780123772),(829,691537516140009691886178982791767597326524),(828,11155956707901720158791308871573651),(584,49849538735808858452329262201312722956),(1198,1639259955972847099957814760363946506369220619),(755,348491517758049245088655933795733552889952),(1099,77077138495662782461624379),(222,123318034321322574694588447),(1632,1190975394414383026185309741087),(9,34231170739040749814656772581758337055),(801,347130055273333632495900155029881310404632),(747,676523220684782285823770409529881972555800)]
noncomputable def s16 := ReplayFast.carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s15,ReplayFast.get4 s15 0) p15).1 a15 = true := by
  simp only [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : ReplayFast.Good4 f s15) : ReplayFast.Good4 f s16 := ReplayFast.splice4 h ok15

def p16 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 140389800146308013 168641907208556126 126317971214499922 1339645538143802) (.w4 105206166831307382 31738221444927082 128004188196771662 131804684497656406)) (.seq (.w4 241579848111165026 154741214415621734 229760510423008202 31174567054314631) (.w4 125609782685275874 239079549961044938 129832413993304817 69318661240850214))) (.seq (.seq (.w4 106756435274434478 167689892108504558 135745441551030738 34136213358055218) (.w4 160336136218021466 217370616401300862 197954572595692406 105202241113888214)) (.seq (.w4 131945361956343414 241579848111165026 11333441813155430 214980458422014254) (.w4 26494784696946238 178952206953021922 110833192469074954 106893251389884306)))) (.seq (.seq (.seq (.w4 64107886658390874 69174590862856046 77418970154922 163748379203407330) (.w4 197947344082508082 102953391919011286 128285663081205098 136871350047674126)) (.seq (.w4 131945555129997910 241579848111165026 126175232311103078 214980458422014254) (.w4 89829145443369210 112245244480259866 130115744358402822 125468366395736070))) (.seq (.seq (.w4 2185913079234854 128423922527573498 129978309790207762 129412276044238502) (.w4 34133563360221906 11329636448276058 121532582002920582 238342898716837678)) (.seq (.w4 191479226323240370 102951626779329414 129552824559539670 129274755486256926) (.seq (.w4 11336710179985374 196719266978926894 31037072333019429 44684158995857750) (.w4 197948516510926062 131948634627839514 8797134667320994 149817025700332783)))))) (.seq (.seq (.seq (.seq (.w4 151789854400908170 109708834321665542 31738045291892238 129552824554690382) (.w4 129274755486256926 11336710179985374 128007757337398786 147144322423297494)) (.seq (.w4 151824428981881846 27093184279681537 129837069700235266 151787337651917842) (.w4 127300994560099106 120263823895759622 44406236074149670 109708361934899418))) (.seq (.seq (.w4 136167473622224398 11333441814072926 112802138563874354 31601568353816118) (.w4 129696607149428290 214980458534345398 28781677689998663 30470858110212226)) (.seq (.w4 10344207541797570 220712479984517410 193305545153774674 128849390523321002) (.w4 9640584528989822 162063179976347726 180499095198174286 237217213604760902)))) (.seq (.seq (.seq (.w4 129552876095868526 133496880136916766 11329636279848450 31601568353815686) (.w4 129696607149428290 214980458534345398 108580550704663879 28787553145783470)) (.seq (.w4 131097058477938050 39059817852764318 30470931136316870 492587662770882) (.w4 10203792185425922 199079218152149070 119560587438786146 128422998955855322))) (.seq (.seq (.w4 196687651629632366 140248873769307270 136167473623928486 240594694380785246) (.w4 124064818419273202 8802653705143242 86486546364334402 140530662176001406)) (.seq (.w4 138839046363843719 239044412946972674 112805059082655994 162344556362925498) (.seq (.w4 106892203485631454 64107886719732654 128284327381764974 12878435934342714) (.w4 135460874083303798 136308224095358770 136167473623928486 214980458615213662))))))) (.seq (.seq (.seq (.seq (.seq (.w4 154741214415621734 72694569964307403 135884315090819654 111115804432502546) (.w4 130256911529084958 62843057502487990 41452466824353654 10626919469351042)) (.seq (.w4 42010868407801338 31595821688625374 70582129009954362 237217179245415882) (.w4 136167473624059502 126171504255635034 74383677551087918 240594694187585094))) (.seq (.seq (.w4 153723913831517790 42015159062695394 49611611982466802 146578096270020110) (.w4 67907627040445450 63969816384310142 72694819056060190 207804276829521942)) (.seq (.w4 135886007217886990 237217213605023498 136167473623928430 214980458615213662) (.w4 99435757958660418 129690637168741262 64391070001896118 180780793556703674)))) (.seq (.seq (.seq (.w4 120298711896362546 120122815820793165 180499095198174286 140249084127939930) (.w4 127018759461605274 130502206666247210 159811526201511786 130259273592278542)) (.seq (.w4 46937466475580482 146859880483980522 128142447375482950 238059615548673602) (.w4 128285611614604670 128566730103916610 127864730604864458 237217213605941002))) (.seq (.seq (.w4 131945671100010094 129412276044238498 129696156202375890 11333441706072758) (.w4 106611767791227183 135745454446282750 63968415151001030 135182487360966730)) (.seq (.w4 151751239537987338 110691991056094938 126741381957355738 136871380127519570) (.seq (.w4 214980458447572466 130253917859024506 129412276044235074 134584852242701010) (.w4 71882776580426 237216900087219842 136167473623928430 57351572554321502)))))) (.seq (.seq (.seq (.seq (.w4 129271358103945538 151684550512941022 232572489829127725 238199756086383986) (.w4 209773978894667594 140671086234371770 131664204716773154 133496850072407714)) (.seq (.w4 61573619723994062 154744847934099034 129549203897255166 107032820610305822) (.w4 180499086607976358 136874579857445078 14288764669103882 238345033355563530))) (.seq (.seq (.w4 232574010349912954 114912161425852034 64248615560349606 151650152098106330) (.w4 140389937581723402 31737349672734310 130399843644147414 11333342846718254)) (.seq (.w4 241579848111165026 72131083144171735 180498107357137898 232994775412969018) (.seq (.w4 170788865697191518 60593890600617470 59180116001359234 129831898732889730) (.w4 135886020056649942 237217213605023498 129552880390573678 129696967951322910))))) (.seq (.seq (.seq (.w4 129268429003233974 154744847787300830 223987622352748866 170932613901782594) (.w4 170788865627721222 49611813824041542 140389924690401878 129412276044238498)) (.seq (.w4 34276920781904594 130395033360600666 227260487159583022 73964647593610817) (.w4 34276920781901258 214980458534342266 215118215387846907 154744847765802562))) (.seq (.seq (.w4 201507764658179674 14292128616747317 170083391640242866 199783013081484142) (.w4 135886183323605242 241579848115097502 130394329009819238 151651204385804590)) (.seq (.w4 106751337044314086 227220677133402542 225007325890546630 128423686264524345) (.seq (.w4 31455793019820662 224972798617786834 68897934774699090 64248615560350662) (.w4 241579848084032474 211652198 0 0))))))))
def a16 : List (Nat × Nat) := [(315,13428906793621154422674388770399295634328906891295),(1078,10993685047138642248649262383841427),(212,26035138952572506018755864891338589596083250479129),(801,1228113596884500289257685246097),(528,77077322940585522226208915),(854,631425893486023678642837905567),(784,5172640919437137022546255421890707),(1099,9408767315332242718779),(757,557140121178882456045449633939),(242,557140121178882439552708010126),(1077,9298086850889985409083),(1431,89729380596639182512494710778369785915),(1614,5385910390020510026486451121062681358239252539)]
noncomputable def s17 := ReplayFast.carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s16,ReplayFast.get4 s16 0) p16).1 a16 = true := by
  simp only [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : ReplayFast.Good4 f s16) : ReplayFast.Good4 f s17 := ReplayFast.splice4 h ok16

def p17 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 130394329009822009 227262420004704558 235809722754471097 197952012623086722) (.w4 46379404247236610 131948767865405690 8833027717795490 235809722754471097)) (.seq (.w4 197952012611027198 131804684601596502 3694632926908114 128428445064299174) (.w4 151646020363947706 214980458422141178 137993453221383802 134616925883010902))) (.seq (.seq (.w4 180499692359716714 129975204529641786 129412276044238498 117447539643751122) (.w4 14286992000354274 23862277936974514 73963037070792114 135886183323470702)) (.seq (.w4 240594694286544798 34269846969716950 154744847934099034 215321871450434) (.w4 237217273733514630 136874141818359310 129552880389000970 3736915873304350)))) (.seq (.seq (.seq (.w4 194008906378284883 159814253591334458 3733754776453358 134616930178106610) (.w4 237217209191960426 57357868872175266 180499692146986566 34273712448018746)) (.seq (.w4 154744847934099034 129412276044235074 10203594728348370 65800824202167794) (.w4 223985664899483722 135323306388690526 240594694376722178 180499692146986566))) (.seq (.seq (.w4 34273712448018746 154744847934099034 129412276044235074 38914042352835282) (.w4 198197780273892870 74663245532958030 23862277922689546 137997842669699730)) (.seq (.w4 135320729297030662 129693617977233154 8800016599161526 136874141818359310) (.seq (.w4 214980458422144778 129549203920064122 129978442928033566 49617006369472763) (.w4 180499692146982914 237217213604763962 136167473623928430 34269924384378462)))))) (.seq (.seq (.seq (.seq (.w4 214980458534342266 31455376403896635 162062359831711298 106048895182117246) (.w4 126598879170856738 49611813773709042 136871380112442210 129552880389003862)) (.seq (.w4 34276950846410526 130395033360600666 129834063197442350 240594694297033018) (.w4 201472631745185375 162062359831711298 106048895182117246 107034117686757146))) (.seq (.seq (.w4 129412276044238638 11335928495545042 227224637170848046 10210810273140950) (.w4 201502649151980626 194010551266121697 136167473503738154 70680329522778)) (.seq (.w4 128423213792298590 63968377684560750 64390641602726982 201471223044574290) (.w4 122235231079305010 241579848195968618 11333995863936614 9788524792546255)))) (.seq (.seq (.seq (.w4 115761985208521050 8374926603654102 229617062785781314 68612714685337686) (.w4 82544527733230582 64109046299166502 110693434161040466 126596710281055234)) (.seq (.w4 70680316941322 227224637170845278 136871380112445190 129274755486256926) (.w4 11336710179985374 215089002018705710 226663645728411082 31032699934802226))) (.seq (.seq (.w4 79728042852031094 190492109847858646 205691689765375074 112382365659761410) (.w4 64390529906576282 110552683744528154 130115147489938506 62137488915107434)) (.seq (.w4 151651578046778594 136586078337830522 140389920401854218 129412276044238746) (.seq (.w4 129696156202375890 124207397267937974 159251041640812847 62141109525351950) (.w4 136871341457607906 129978442928036438 11333308645314138 237496472364028119))))))) (.seq (.seq (.seq (.seq (.seq (.w4 109569643175676898 195418862457785870 104080747859873338 136871341472812666) (.w4 136167473622227542 214980458615213662 98731254578089574 141199514104041046)) (.seq (.w4 130396519315999810 209913230312671010 129412297524581386 128008088026553042) (.w4 103937884380236867 120263686481971782 136167671196224462 106364798631742198))) (.seq (.seq (.w4 156154022268308049 130394406152506998 129411490019085262 129696156202375890) (.w4 98731267358137014 128109669261577814 130258994559649866 62137518859685498)) (.seq (.w4 41448382276898410 10625996051382278 197948516477501710 131948634644615382) (.w4 32863580292058726 128423042076315226 241579848111165026 126313134938034479)))) (.seq (.seq (.seq (.w4 126598432540788330 107175259010307038 93382164704593694 124626063329529014) (.w4 82265041352068726 135461728979060474 129978309790994222 11333308561428258)) (.seq (.w4 7951751874544898 72136164442642 10625695421890850 129272105490651398) (.w4 129556131677804510 157035225064345374 110554805573325301 64107878108039766))) (.seq (.seq (.w4 136871341443321162 134476433248653527 176420482654340226 114494574766525958) (.w4 241583138056637998 98871987671731878 914915169373226 174870184017337006)) (.seq (.w4 112806158652212398 119984449084788690 64109046277409862 93100707032139546) (.seq (.w4 134618231682173522 126595812571418226 130258951474841018 127863025487385430) (.w4 237217187834957590 131804684507221614 11333308669169254 2745757684272694)))))) (.seq (.seq (.seq (.seq (.w4 241579848111165026 7958228775010662 151750440679444038 180780604577877258) (.w4 130255884884446394 130396824219096074 42437143896064226 49611732028556442)) (.seq (.w4 11892491749360874 10203792175857678 128427680560519430 136167473628647178) (.w4 214980458615213662 11333308669169254 117450065225161334 114636201251638346))) (.seq (.seq (.w4 180499803909851362 136871341439649494 129274755486256926 129133987933394910) (.w4 107036367224144194 102952430030489378 135463730331454090 229370703492615986)) (.seq (.w4 208083801965398357 119983057582361922 64109299721766758 93100230165989158) (.seq (.w4 92536859332774494 114772360378912370 130258951474841826 130396300277782902) (.w4 135886174736420066 140249058358136578 241579848115228558 129696156202372574))))) (.seq (.seq (.seq (.w4 128001091524303542 65096704099124979 92959406778288094 94930577865774626) (.w4 62843267959163642 123921267730745062 135886174744416558 241579848111165210)) (.seq (.w4 240594694356012634 154779959102082646 107175155863983113 98873864535082790) (.w4 62137518933216886 241579848111820554 129129074570235482 114777826688860482))) (.seq (.seq (.w4 102248643767241286 85783478614952698 79589182237117666 129412271754776342) (.w4 128001091524303570 7670504509310915 128569736484159846 126596615778145670)) (.seq (.w4 237217011810632974 240594694278680174 154744774729993814 129268386037304954) (.seq (.w4 62561732734162910 241579848111165026 151756603901680246 180780604577877258) (.w4 191584424109738210 197891990 0 0))))))))
def a17 : List (Nat × Nat) := [(80,927837740371394619),(755,23386869870378511693910233051157673703672996692026),(1077,84909570277146333683701454398960066618),(824,72845381478550533663875150),(1629,42540468506036745069854292495062769811),(444,596749365072398577159654875214),(1099,62266136845279159510589518),(496,7600846783420746965070),(1491,76171218894202906382180430),(1284,344407298587508048617409624918392753741971),(1509,460109283182942819551159260404253963984900)]
noncomputable def s18 := ReplayFast.carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s17,ReplayFast.get4 s17 0) p17).1 a17 = true := by
  simp only [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : ReplayFast.Good4 f s17) : ReplayFast.Good4 f s18 := ReplayFast.splice4 h ok17

def p18 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 70731708569493 125049168989454898 110130527170399762 93241968498512374) (.w4 180782812187658018 114494574820134470 109565137562048334 62561792980749050)) (.seq (.w4 136871341449874658 131945683988581998 129412276044238494 129696156202375890) (.w4 128001091524303542 116075376116439670 128986292509415921 119422830637682246))) (.seq (.seq (.w4 197948520811925014 191615849310130022 42574638617138566 19774224851861510) (.w4 125752865005701410 189369645915114966 107032820633636182 136026916528002058)) (.seq (.w4 129693622272200498 235672197826022966 129552876094036662 130113940579880734) (.w4 98875458001508586 130395200785419446 129270924375820006 82296592180910046)))) (.seq (.seq (.seq (.w4 131382446173913405 128564286290723706 119422830563363958 68898338613300814) (.w4 12033658756859678 73205656780866 193871669272313862 80012610211747298)) (.seq (.w4 98871579602128398 130400475005128310 224406661827986870 154744409768134374) (.w4 237216942960745078 131804675909553774 241579848111165026 240594694356012634))) (.seq (.seq (.w4 128389907287707222 128148739564836838 52707819452695722 71985849373250) (.w4 197108768943439878 129978309789553266 129552880390573734 65093160751140318)) (.seq (.w4 107456940039408574 119985780606305146 68894902614427422 238339643138443034) (.seq (.w4 136166657594430422 93381288571899406 129270400343414022 109710389179389918) (.w4 129689941384563894 197145409245616822 199359791253754989 136167649683245934)))))) (.seq (.seq (.seq (.seq (.w4 494228465026531 225397446310039866 197106926267469378 126319169355186834) (.w4 231731522500759110 102812031742709846 64108088522508198 93101810713954086)) (.seq (.w4 189367807554161246 237216900020505646 136167473623928430 214980458615213662) (.w4 120826151086655426 129130139745980006 57774084589584706 10203470094468718))) (.seq (.seq (.w4 7671569863476354 23154677767242883 129412409198185954 26952389837560530) (.w4 69882723651361234 193831529496774426 19921271665132974 39054655166284070)) (.seq (.w4 31317451996070994 129978309879336518 120827035931053658 120122828822089318) (.w4 124626303730911142 2747875203288566 136026929487875650 79594323318869602)))) (.seq (.seq (.seq (.w4 107032820633638150 241579848205538314 129129662906699570 775715228975426) (.w4 19352686715405806 181060348601241146 109566688120213098 238339020393483798)) (.seq (.w4 124625474859765314 93244365138368518 237500019994855202 135463979458956470) (.w4 136167473628647194 214980458615213662 11333308537178050 19355414185155167))) (.seq (.seq (.w4 10344813313065230 26952420873668230 45533050841402826 129978309778931790) (.w4 240594694278418086 51581296768255938 237498486718664290 129270726807323282)) (.seq (.w4 64249826776389598 129412280385211362 120158764716858066 117906428015349989) (.seq (.w4 19353043233735221 181062689339283934 92538701865093438 106049363349933334) (.w4 129832293681924698 126880306905287650 136026916528000774 240594694282743602))))))) (.seq (.seq (.seq (.seq (.seq (.w4 124764129292126970 51586850165162922 241579848111165026 128533973586349686) (.w4 135885835344877330 129696156202372882 2328208549190326 58758509307298342)) (.seq (.w4 237213859145515014 69880181033209454 214980458420964826 129412276044236218) (.w4 129795757568629458 19918170702287694 106751337044317970 124625487795654834))) (.seq (.seq (.w4 110832999122012742 136026916527999578 136308537533861682 214980458615213662) (.w4 129129663004610150 19953346684059970 210053585524038297 208085897792130638)) (.seq (.w4 104080709300846666 152211238016192058 108723418629213318 119983199311304466) (.w4 66642338310457366 64109252500982126 93382164704200486 126595812550707794)))) (.seq (.seq (.seq (.w4 78041653959529482 19916315319273622 135182504482246414 136308434454515466) (.w4 240594694272126862 129129662899619778 129268390340395330 136167473549219806)) (.seq (.w4 237498486816837214 121531134557524958 164455820529013583 194430487337178618) (.w4 39336134438225542 129831039555011670 68897342209200974 63968570812206110))) (.seq (.seq (.w4 180499095237756706 136871341450398910 131945555129997910 129133987933392542) (.w4 33006748572909890 129550432336809562 130259917904744222 210021451735964254)) (.seq (.w4 76071178914171370 119419003797444378 161077764297395334 107459414015020050) (.seq (.w4 72835311825260630 84937107985206270 103374912966429766 63967153464739958) (.w4 92537735506496086 107036368307685602 19916315319273642 124765357699175830)))))) (.seq (.seq (.seq (.seq (.w4 135182504482246414 136871358637870858 136167473631661858 214980325471227486) (.w4 98871987771477606 237498486602403414 128145252171682783 233279746414548666)) (.seq (.w4 10625682518770194 2181665154072866 104079296285447674 129978309789552134) (.w4 240594694272126630 207801493688485826 68893841730504726 63968562320576106))) (.seq (.seq (.w4 108019301638277714 93381288567050326 98872236782062150 178954990045039662) (.w4 126593716640746686 129412276044236046 130256464661387986 208403596565092958)) (.seq (.w4 134615929506956673 130534739985895634 29346135158100842 204425116777516470) (.w4 129978309733714306 69879974874648230 93381288550403598 129832435462117138)))) (.seq (.seq (.seq (.w4 129550247555961810 129271358166205358 103376158555445214 63968416252238430) (.w4 130119150351878738 129412396337666450 136871375796116178 64109587599529102)) (.seq (.w4 136026929372531286 178954990045039354 11333308551990318 157555706444942383) (.w4 237216384669259998 136167473624059502 126595503427096154 93099804972488466))) (.seq (.seq (.w4 110554745390040998 114774245781341978 79590067006148374 178954989981470294) (.w4 109743975927713374 128147555342685717 71852863909072310 146584452923330118)) (.seq (.w4 129978309789945610 237496644177694306 72837991839370766 129832435480987422) (.seq (.w4 92959063224292306 136026929393240646 11333308519222010 241579848151014006) (.w4 2892095805361019 83 0 0))))))))
def a18 : List (Nat × Nat) := [(496,927837740371812430),(376,560851142664421265327549909154854348152928),(288,1532658679343349379788008122789311495680015055175773560843),(191,9797196182455036190793688854954016),(1687,9408979001559038976078),(837,145080507323768006046720157),(1476,1025137672370662875124537606177),(1235,149916210557189977454420169),(1271,9408767315332242718765),(1413,1806556384994287342079306594478149559168147470),(734,77077691897984994352717902),(20,2538003450795996301019350309457311923276290672812959588363)]
noncomputable def s19 := ReplayFast.carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s18,ReplayFast.get4 s18 0) p18).1 a18 = true := by
  simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : ReplayFast.Good4 f s18) : ReplayFast.Good4 f s19 := ReplayFast.splice4 h ok18

def p19 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 198938480776773713 128142765217485250 207802863760249110 68894374314578898) (.w4 93099800669390730 126596873407629906 136730621149253398 129552884683971158)) (.seq (.w4 129274755486256926 69883505335801822 178954990045039354 149783027719933526) (.w4 129693557739949098 110836233352714934 103377193592227618 135464009622687326))) (.seq (.seq (.w4 154322270359424043 232572515607839390 58759698868536062 127581876873925262) (.w4 143625431001140802 93240813040113478 107034117686757146 238341365430031370)) (.seq (.w4 98875333448242142 136871358637608726 241579848111165026 11333308645314138) (.w4 133495740868429762 45529765221302274 31318010433837522 115054999260306066)))) (.seq (.seq (.seq (.w4 64248615560350298 107034117744168518 135465341038303254 136308224095358770) (.w4 129696156202372766 98872064921901750 85639107529345238 136167473548955182)) (.seq (.w4 236340732211301982 10203470092899726 197947343950905614 131663946920957670) (.w4 64389631264263842 162483438267076578 135745454429375222 240594694380785246))) (.seq (.seq (.w4 193131978019638870 237216955822965678 129412276044238446 69882723651361490) (.w4 70973113814027898 75226264208082718 123922247005701934 180465342190653198)) (.seq (.w4 135463094656375438 60734141690253106 193169300243154002 136167473622227542) (.seq (.w4 35116136020905566 128423342615891578 39302321434201690 145875572814185986) (.w4 85362155195794078 190067354591235662 108020512801099286 63967153481780074)))))) (.seq (.seq (.seq (.seq (.w4 239186670818757214 79589182238952634 130400522320675814 129412276044237562) (.w4 130255438254381778 129271302223763118 206286319421954014 27797494344386253)) (.seq (.w4 5561959185583658 64250599858570018 107033864353943430 206256297681030986) (.w4 157842309498474046 237496468054674370 135888279273409158 136730621149253418))) (.seq (.seq (.w4 136308224095358770 136167473623928718 124062709546944450 12599022543766502) (.w4 11333308588428866 241579848208420454 75406670069305866 156432061319023053)) (.seq (.w4 143201388849335886 240872213503875538 93241294098599466 63969124883302702) (.w4 106752389368448802 180502406781012962 12598305280689610 162482502043897410)))) (.seq (.seq (.seq (.w4 135886183282182530 129975247478525706 136167473623797538 214980458615213662) (.w4 11333308669169254 85676963372271554 203158805880180741 71586413610682)) (.seq (.w4 35119507501417554 131804676011661910 65233898370402399 72833868634195738) (.w4 98729626622693346 128423961069293126 129975213118656262 241579848111165026))) (.seq (.seq (.w4 11333308669169254 23154334170417090 129271293701855862 180923376774125534) (.w4 94507845623025230 188944757681098230 106892963589985290 72833868634195738)) (.seq (.w4 128566708593430498 136871350047674134 241579848114966430 11333308645314138) (.seq (.w4 128143779029518274 191581185801653862 144333378912849642 60592331493413622) (.w4 71586407056770 237218540779668562 35118025704151762 80012760467149831))))))) (.seq (.seq (.seq (.seq (.seq (.w4 107032829304834658 96899897538709486 125749953136626542 123921654226424838) (.w4 135463979459217502 129693562049203994 69876508833553078 129550427933707898)) (.seq (.w4 23158689266339614 129271293701855862 72156594542558 205269520307390074) (.w4 69736432768584266 146722806717156866 157840956588101646 104786046012954498))) (.seq (.seq (.w4 93099929557470638 69174431944084446 124061167608727466 136026916528656150) (.w4 129978309790994222 129553142391574430 129274755486256926 129133987933394910)) (.seq (.w4 98872064921895234 49614071822519754 189785106643222530 34134177540674394) (.w4 85924001301073486 211602651383531454 188944757681098254 106892963589985290)))) (.seq (.seq (.seq (.w4 72833868634195738 128566708593430498 135745441551289774 140671086234373938) (.w4 129693617878929298 69876508833553078 51443428293938810 241579848111165026)) (.seq (.w4 128144096857096850 75368715523133018 215117635470395779 75368715402677826) (.w4 49577081502109274 58342215180682942 51443402550875410 125755712684101238))) (.seq (.seq (.w4 80015719835310674 187537193688829454 180502226345465146 106892963622225946) (.w4 69315169432438566 199779877704239022 13863078661918274 135463979448598902)) (.seq (.w4 129978309790994194 140389920401330078 11333308567850654 127018600576649154) (.seq (.w4 136167473540304314 75365653236223582 49581239030451802 19358158503347902) (.w4 197918848025693722 131947569351954062 202345403378896314 775647521998317)))))) (.seq (.seq (.seq (.seq (.w4 221315874458767950 127019605525463114 123503216082781354 72837158652677646) (.w4 93099813554293734 135745441551288926 164912925330050866 102952739160656577)) (.seq (.w4 33008707134231562 209635762620796406 135463756086579790 129552824654303026) (.w4 129696967951322910 69876508833553078 75365653103316602 123925816180411994))) (.seq (.seq (.w4 135466049698565775 240984038425041494 73214384344618 53413143203350306) (.w4 126594923454862346 35119507462362834 124908538984730378 180391003735526938)) (.seq (.w4 205583014142613109 146437371788333873 228070204670019218 127582508234114318) (.seq (.w4 238341365536068870 2469741671028434 131099983442154062 23861461927530054) (.w4 129978309733713066 129412276044238502 129696156202375890 69876508833553078))))) (.seq (.seq (.seq (.w4 231550653837414010 179092390301995450 81983424608146570 85221318846778922) (.w4 65234181728964826 111395678486071594 109428845463145546 135886174710077462)) (.seq (.w4 124908680717864714 130395415612690010 128423033401314042 241579848111165026) (.w4 11333308519222746 156326465266583942 237499457314163785 56510974350496255))) (.seq (.seq (.w4 162063192864265902 129272152735286246 129133987933394910 98872064921895234) (.w4 128423033356357226 241579848111165026 9503790000279899 20055420794503718)) (.seq (.w4 59320866374746242 215224615584990866 56652880115074750 59325951761257830) (.seq (.w4 237217011657541050 131804675909553774 2465923382183874 241579848111165026) (.w4 129272152837522342 180743930942396382 155683878 0))))))))
def a19 : List (Nat × Nat) := [(702,1148531166422392910),(1372,14251068384551395457306882124062338217584388988957),(1154,62266136849782760211595294),(1451,4178609704519524861165789652451359),(1093,557133773100727267441090125969),(1687,163818783515609891255509050),(530,34231170739041052046017100645065277456),(1572,1427420575092146837437218407247145453819805708),(1437,174245675670428071371934924282241290076177),(535,927837740371681358),(1151,5132046384832301957261027466960954),(1110,4178609709657791734985087042977809),(421,5111677304312667177871018935189521),(1187,42041906565857009027607222265585197203)]
noncomputable def s20 := ReplayFast.carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s19,ReplayFast.get4 s19 0) p19).1 a19 = true := by
  simp only [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : ReplayFast.Good4 f s19) : ReplayFast.Good4 f s20 := ReplayFast.splice4 h ok19

def p20 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 241019956155978229 93241822390848590 167131275817191202 122234685619638026) (.w4 229618561784122603 106048895182114298 26953189821319770 127582031613070306)) (.seq (.w4 32864013973523690 128423033431726710 129553035014115082 129274755486256926) (.w4 129133987933394910 98872064921895234 180465415148736106 96901259043343330))) (.seq (.seq (.w4 94930577815178474 123923514005196554 107034336777372583 136730604011328558) (.w4 125895448423010098 38073422791379582 130117144508568598 86061053616915898)) (.seq (.w4 141376014922747290 129551703550137298 69882723651358494 109427290705432186) (.w4 156289983862738746 11333308515290730 129411137981320806 88316704939023058)))) (.seq (.seq (.seq (.w4 206959813288596502 141376014814873998 136871358637608718 129832465683123814) (.w4 214980458420963422 136167473723147706 115092056319790686 184019405018695629)) (.seq (.w4 110691991015196478 135886174744415430 129831335998066462 11333308537178206) (.w4 241579848208420454 38070549458226375 78463518549413458 180923377857792190))) (.seq (.seq (.w4 115055780921022750 238339016017380794 140530541929631498 214980458517040738) (.w4 130256318723065794 181766651758448170 75368887267165094 240594694166351446)) (.seq (.w4 77342622283139834 64250080163596490 231024501028520766 128987074310901230) (.seq (.w4 98730352559590982 164035308698406322 110691991025945174 111959560432063442) (.w4 137149573667817390 135745445838525486 130395415612690010 75368887267165094)))))) (.seq (.seq (.seq (.seq (.w4 129689941384563450 29245585637710518 110552567886976009 92959960829069094) (.w4 136871341419731650 168394558808689775 63967351034156142 135323233479101010)) (.seq (.w4 236617057412648726 125469839629027410 226237907089557694 77056182289765602) (.w4 93662750658332582 136308550418106962 159634316966956954 39055711728244074))) (.seq (.seq (.w4 125469839578697298 78890266456164542 129978309789681806 131664209008201630) (.w4 174868955775438498 70582734600737814 51581296717139386 129692612764569206)) (.seq (.w4 111963945516210870 11333308590654270 129271332403613282 75368887346599902) (.w4 39056450642020751 128989750141587898 80012601667949542 63967771979748362)))) (.seq (.seq (.seq (.w4 180923377863690638 51582443496345166 111963945516204970 156289983814763326) (.w4 237217213605285642 129552880390573678 124911893347241758 240594694356012634)) (.seq (.w4 130395415423028822 123640183596059386 237075505502392667 180502226236541990) (.w4 64249925548574746 98729454827144990 14288778640299566 135885835327963530))) (.seq (.seq (.w4 140671296593268490 140530666483289886 214980458615213662 11333308669169254) (.w4 209667446476312170 217514811273970769 98731284538529438 32727232062887922)) (.seq (.w4 102249717419411830 110693434129581854 126596710278960018 94649377684263982) (.seq (.w4 136167473622227542 98872064921898462 79587764939853282 23017853024145014) (.w4 214980458585461082 11333308515290730 241579848208420454 39056450517111699))))))) (.seq (.seq (.seq (.seq (.seq (.w4 27940362171651262 175573953174897626 156434191716257358 85219738311265834) (.w4 64394030281460606 128565652065421082 110693434161040466 109428845463148206)) (.seq (.w4 130395415528803854 23438128424487674 136167473543579862 130257925038998446) (.w4 156289683267719678 129128945641920326 129415462910099778 23474536866192082))) (.seq (.seq (.w4 39622707541378713 204287561828730438 106753308487386906 135465341039613934) (.w4 136167473628122930 125048275739674562 176277623353575638 23017853024145014)) (.seq (.w4 75368887316844890 240594694166351446 214980458615213662 110693618828350355) (.w4 238344316142551706 129414518042067598 129836893690731218 203159586526693470)))) (.seq (.seq (.seq (.w4 204285178126991362 35117922623620014 124768742110073342 136167473623797358) (.w4 129271195062832734 129133987933394910 98872064921895234 209632399543176810)) (.seq (.w4 130256043832021515 241579848102254254 11333308669169254 204317948795751162) (.w4 110836039935136497 107037437696480134 135463962321158322 129412280345366322))) (.seq (.seq (.w4 130393628826344146 209632399553530618 128533780161826410 135324363031647918) (.w4 11333308670086750 209632399543176810 69742779698614794 157842700406951738)) (.seq (.w4 106048895182116738 136730638266468954 211777031393316766 70375366267461) (.seq (.w4 241583137965540438 174868912905159767 19633577617329746 199778056729991634) (.w4 203723976232470446 237216900020505638 131664204717297262 75226320093515426)))))) (.seq (.seq (.seq (.seq (.w4 35117789389065786 32866178571241546 11333308515290730 136167473725247078) (.w4 162488704058330718 98872065052054314 170614289310092890 175854874155354442)) (.seq (.w4 6266084755179298 135324053754156042 136308412980465418 11333308670086750) (.w4 128144122497011322 86520671042344774 68898269811248709 106751345629661074))) (.seq (.seq (.w4 129274755486256098 129837675375171550 86489584067479646 128424918973979251) (.w4 128564651254548398 86490455994603498 75368887316844090 129689941384563450)) (.seq (.w4 135325655736588982 241579848111820554 61574023451809759 130540155965085030) (.seq (.w4 33004515142861298 144186160317533814 13446625749041154 125047932141241310) (.w4 67349435970558582 213153078872577174 129978309789552070 131663947018866590))))) (.seq (.seq (.seq (.w4 129412276044238498 124207394155993810 65374644367855130 154993295547763654) (.w4 155061373952787538 150800753611178069 70465520211594 237214915703673142)) (.seq (.w4 45001819091704530 140392909639193841 44969601515621898 214561574640226306) (.w4 140671086139479190 136167473623928722 126456406616247882 129412044062920314))) (.seq (.seq (.w4 44972900182760146 170929461457653366 140249200086946698 128708588602461858) (.w4 126454714314069982 106049620995935866 130222578637278814 141093732492182782)) (.seq (.w4 140249200086945218 128708588602461858 130397142104479710 241579848104085518) (.seq (.w4 202176241879389427 237213120422810750 19774096045182630 191195817531901570) (.w4 126880641995052798 108304354363641266 45565151498930602 0))))))))
def a20 : List (Nat × Nat) := [(826,2832539047511976614828447011109868867804725306),(233,2832539046016270553973525060684446881333116986),(1291,9372081034554963992723),(795,5071199148767275465423050683605050),(501,340319755596396995345751298589109626470458),(1504,410085487421807744498305385369163520889875379208200250),(277,3579615355676117573147011266440534618353942534),(1527,113261442916430),(1428,11115357212165154651606893507911711),(1101,85737802114260476091138078648886853648),(319,1066726906503953916569968905590716995977773552975229452304),(515,9736188032018919919360952948121745),(1524,359215184347251592650183797326379648006856279063011358),(1214,6110732253988143111921993738438001458720284702),(1340,43849509597036384098477548283339406132966632988702),(323,1771325639945963004712678630855552814710046918777860386176231995067568849632402081490826590191415364181871608582736801759773934786286155953361521688714907074564)]
noncomputable def s21 := ReplayFast.carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s20,ReplayFast.get4 s20 0) p20).1 a20 = true := by
  simp only [s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : ReplayFast.Good4 f s20) : ReplayFast.Good4 f s21 := ReplayFast.splice4 h ok20

def p21 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 58621134636516621 122512140389123250 146585307683160066 237217166352910038) (.w4 131663947018866286 129412276044238498 123641746961537746 104782296425236370)) (.seq (.w4 126455796633896802 214980441331794914 210619691258056258 126879039964256446) (.w4 229479748422143458 130256275861081090 188662522307350598 123502362387220470))) (.seq (.seq (.w4 72554154566948818 129978309789683462 129412276044238502 124207394155993810) (.w4 106047692574885778 126599506256137294 70300533719865299 142182207032332046)) (.seq (.w4 139826966151106270 17527617842255050 237217166418313282 131804675909556946) (.w4 241583138074201650 132088937312128674 237214872941037082 127864030530312914)))) (.seq (.seq (.seq (.w4 108160733775627514 60169169839263962 129132506140708434 149960864196660694) (.w4 128567842525220702 203013829145330906 61009982542122518 43141930775019530)) (.seq (.w4 202596049087954962 131804521188099042 129978309863738954 129412276044238494) (.w4 132083611509168850 126738739435638446 29488337086777574 127582568501679446))) (.seq (.seq (.w4 17525891206287722 155872809369534530 9220167395775854 50172925336682542) (.w4 126879108642702730 70972232373886 127861075693868682 129978309789683462)) (.seq (.w4 129552880390573734 126600743207505694 216246919812548850 128566893342297874) (.seq (.w4 238339600170159918 134582683382517322 71006593028938 187502822090277426) (.w4 173740959923374846 70161402546426610 45248109724109682 130396618170371702)))))) (.seq (.seq (.seq (.seq (.w4 238340892907604210 128429054961715114 14988974167625142 135607117828790274) (.w4 136730634034417430 140249200086948438 136167473623928726 214980441435344478)) (.seq (.w4 93240757204880842 103655387217464226 214593348880109126 134615663192511685) (.w4 238343173669718354 237213592837361278 131804675909553774 241579848111165026))) (.seq (.seq (.w4 187147408360017482 24277231793541689 194289943068083914 238342241692093974) (.w4 128004518906239574 61188296850083202 124768471499213505 56789253910365898)) (.seq (.w4 45251043258862450 125892657689725718 130400612444212850 123500859144998302) (.w4 172759126154743218 129273827734393930 103659295654221778 135321176026188878)))) (.seq (.seq (.seq (.w4 140671086140788518 129552880390573970 128711805532835614 123641746958915550) (.w4 134615422690825811 184441789346023058 45251124968102486 119840807258523346)) (.seq (.w4 97463582047672422 241579848111165014 140953930173091394 123504050353537638) (.w4 68612607373150866 98310875935214422 32164144765275522 128567614851846994))) (.seq (.seq (.w4 14566727342034522 237217170654825994 140530541929238126 126599931458031266) (.w4 79167218831265210 201045462832584238 124768067787886026 136167473549217326)) (.seq (.w4 145561646313049694 19780882051173882 44966218208975382 13581831229476422) (.seq (.w4 127723228691497850 131804624467985850 214980441337171554 199780637967060506) (.w4 124206968894195630 241579848115097502 19778136612244954 130399019052892162))))))) (.seq (.seq (.seq (.seq (.seq (.w4 183034577573579190 96197459992841806 199356617319975562 128427358414113738) (.w4 211180331468915306 131804624467988070 214980441337171554 64248774596693518)) (.seq (.w4 140389937569928786 130256353186352734 91275164383546926 135463958020951974) (.w4 79167218831268562 190771548966258891 212805013278238 21040256854985166))) (.seq (.seq (.w4 171634781030649422 79168636118571290 129130474644377170 172759108895444602) (.w4 100984737953549102 188098773575731102 128425631830576534 13018636552572486)) (.seq (.w4 127723245773586846 136026916527738330 136308537528097366 136167473623928730) (.w4 123641747043454538 69178572315625622 140670910107027234 77377806655229846)))) (.seq (.seq (.seq (.w4 211182371578515009 127761827486436954 165160040404027009 129130577820321358) (.w4 94648888056679958 141654423229760482 111256963953397362 121530551488022498)) (.seq (.w4 188801297046375990 141091305677064090 13585091199700546 108301395001409950) (.w4 135463979459217834 131804937900726870 214980441337171554 201045462832584238))) (.seq (.seq (.w4 129412404903611850 149962963297868498 138419535328123094 134616930178105946) (.w4 45954768369848170 188803247014741346 211179275012079814 353336430366298)) (.seq (.w4 138842602596795786 2326233868209790 237217170600955314 129552880390835822) (.seq (.w4 127022143923097374 64248774596693518 140389937569928786 87053410299874910) (.w4 92960768317753495 128569006543803114 211180460317409670 199781015932833370)))))) (.seq (.seq (.seq (.seq (.w4 124206968894195630 241579848115097502 128706793201667670 170400570685462494) (.w4 122233650493593121 130396304692383123 128426688424641790 14566744628858470)) (.seq (.w4 17385020603040634 199779521379633302 123644018940774318 131804942205652590) (.w4 241579848111165026 126597161284472394 126175897941743187 33010176044762186))) (.seq (.seq (.w4 237216844113839546 22451475658641054 105065106197022422 79874891995877182) (.w4 135886183328320130 128426834557210206 219062764812932907 200064080039315870)) (.seq (.w4 135182525948562346 136871358637870858 105100008084934542 105062671863973833) (.seq (.w4 56790615276719598 238345303935746950 38915584179640914 203013829114659378) (.w4 143063636317636310 144190975018208886 78183121599007234 66501845602604226))))) (.seq (.seq (.seq (.w4 71004904088996806 64248628441844570 69315332646176542 128429054894606254) (.w4 13863078662966854 126031105883177334 135182504482246414 140389937575300882)) (.seq (.w4 187818041648942754 214980441397595706 129412276044238502 22486947891714770) (.w4 104784766117944021 64249315665447754 128428389174808606 13300120012262982))) (.seq (.seq (.w4 22451574516813322 135886174805364282 129412276050005762 201082476996532946) (.w4 183174739593860685 22485487508721026 157418615339554317 148269617620391142)) (.seq (.w4 13725815802105410 129273827666231666 214980789229653790 109145304569809738) (.seq (.w4 199780131102854194 180499086607976358 124204967507072594 241579848115097502) (.w4 149535434800271479 57378518 0 0))))))))
def a21 : List (Nat × Nat) := [(502,124528694193470363936063516),(1439,130215686840249031939576855987472261942246555662000142),(939,871577492225609516479219867723),(1234,15712413890803119425387773517860709303246773141516),(1310,200107135779528384881475726264123944984621),(1236,343043676472451993925582375923665647124508),(562,6088419259122275591547965942114405415947714600),(907,510083587651270828472070840345),(1589,1940320019642822285271340395106597345176076295),(868,5132046384832301957252780056010848),(1428,8892389102699999248417),(159,5531254559375635321159002623876676534192545937),(1053,8892258465870581858337),(437,52251047495576482807740420036720471122215575701454230980435083280)]
noncomputable def s22 := ReplayFast.carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s21,ReplayFast.get4 s21 0) p21).1 a21 = true := by
  simp only [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : ReplayFast.Good4 f s21) : ReplayFast.Good4 f s22 := ReplayFast.splice4 h ok21

def p22 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 17663622118704853 238342915938255466 188662908912603138 128145406720937538) (.w4 14285810711855490 106047800048291958 106751345629661074 135465968070888418)) (.seq (.w4 140671086234373938 129552880398700434 128711805532835614 39025605196715998) (.w4 33004313483613766 62139447374843550 17385642182804450 94932166922403842))) (.seq (.seq (.w4 130255687306644982 14566538471474430 63967359627630126 180499095237756706) (.w4 136871341458132750 140389937575303766 129412276044238498 62136290566806226)) (.seq (.w4 130394350447824490 6864871915195978 155591334436345113 131804684601596502) (.w4 19778445875840466 149533888470253570 155589156716347586 237217015967974370)))) (.seq (.seq (.seq (.w4 136167473623928430 128705122668187230 238345072011450334 20904686202946039) (.w4 99013554084708354 71989143027387898 129696851963612790 199780633567756674)) (.seq (.w4 66500690252599234 63967269430037446 135322361475696418 129978309789945622) (.w4 129552880398700446 124208205905465118 129836893690200706 124060635225593426))) (.seq (.seq (.w4 201893966904397242 237214550739848946 237815193308175058 6861023440601637) (.w4 124626986663347545 6829751906801854 199778971461552726 140389937598628254)) (.seq (.w4 124060635119292070 352490168058418 53555633113859466 238340506561740802) (.seq (.w4 129836893690200706 131804624467990098 241579848111165026 173318661559458407) (.w4 63967290942494254 130255567158315602 125749905801416278 140389937573861990)))))) (.seq (.seq (.seq (.seq (.w4 238342727063375454 237815034387038710 104077483721298825 14144532164843054) (.w4 140389800146308546 14183092485426782 132928363835759077 123498810493437558)) (.seq (.w4 94509026687127118 67911604291962814 64107878129666646 72833868692000118) (.w4 71990478895517302 135745454406570710 140671086234373914 214980441333108626))) (.seq (.seq (.w4 238340506455444938 241579848111165026 127863794371726954 176172091788168718) (.w4 25685972507629761 94509198540475982 195138293799782398 49049855880664394)) (.seq (.w4 5419159977788638 69172490618734370 41734762220685226 129132020838367646) (.w4 33989153592116266 135886183429508602 129978309790207762 131663947018997662)))) (.seq (.seq (.seq (.w4 214980441231396298 136167473723147702 126597272940645994 241579848045237258) (.w4 14148036863528754 237814944192725494 17383238147838793 64109694899914722)) (.seq (.w4 169662274207025918 130255721762589550 14989695767088742 126593802539440742) (.w4 124060635064505354 129978309790994186 128705122558873250 238340506455447518))) (.seq (.seq (.w4 241579848111165026 215786294300184170 202454856436352958 17381614655573630) (.w4 74167783591382 181062543497038270 180501981574139406 68190549427947970)) (.seq (.w4 64107886697974358 69033849135500866 31315154175983974 51440091132008362) (.seq (.w4 135463979458959990 129978309790994202 131804684507221918 241579848111165026) (.w4 128705122560576970 17703874642384862 64670956872866293 12598116303832866))))))) (.seq (.seq (.seq (.seq (.seq (.w4 140671249341940602 124208205905465234 60732956087255542 103091247572653706) (.w4 126174927202881110 185425616017492610 68189471394695114 64107886664551294)) (.seq (.w4 135886183272351662 129978309790863142 129552880398569374 124208205905465118) (.w4 129836893690200706 31317877287884370 12631728717891374 81138763477093357))) (.seq (.seq (.w4 105484944535128310 72975521030670286 68189484312890362 136167662606290702) (.w4 126597156920037266 202981880009000750 62840325929633470 96337699266039382)) (.seq (.w4 131804624467987958 241579848111165026 128429518806647426 71337403648691) (.w4 130256451934686806 173321436104821502 64108144395094014 141654444611798810)))) (.seq (.seq (.seq (.w4 237217179245415090 129552880398569070 214980441231396638 124063869301231210) (.w4 104075911776765742 12602101927448166 140389937569923474 96370951006522974)) (.seq (.w4 185427690481190793 129692771737472438 14144502165340574 140671253643071238) (.w4 241579848115097490 31317877189184970 62136668553118099 129552824446553722))) (.seq (.seq (.w4 22595739312918302 201047464423132746 155024196721213843 62843229214806734) (.w4 70302350542834306 13585086844176346 185427737729237406 63967269435410342)) (.seq (.w4 180499095237756706 31317877185908238 135886183323206134 140249200093368074) (.seq (.w4 124208205905465238 129836893690200706 62140348137969234 126595576362765818) (.w4 186975261740960654 64249925523802138 128565802358474526 14707469298634342)))))) (.seq (.seq (.seq (.seq (.w4 22588906018767254 135463957984644870 140671086140919570 129412276044238742) (.w4 124207394155993810 216208657089105514 104781089520554934 68754186578626338)) (.seq (.w4 135323005634806138 136730612559056662 126456578330400734 203542033862825842) (.w4 32299509242987954 229901462601928310 140674358894725538 214980441333108626))) (.seq (.seq (.w4 123644019001855434 64248744455111066 136448776893564846 103516595442748938) (.w4 180499692259840626 68752369802742750 135464009418739290 241579848111165026)) (.seq (.w4 17382549971242618 126318701381360246 52428693791115262 21181621229129174) (.w4 155164603606564874 135886496899469042 41732524448091922 72975229020343914)))) (.seq (.seq (.seq (.w4 48626135878534946 14849190203033074 129977265986535854 64109188141616654) (.w4 136871152417048490 128711672391077642 123641673944340446 129412276044235162)) (.seq (.w4 43734864045349586 113223839921018953 220045260141300966 229900492048763442) (.w4 130397258074622698 128002637650663658 14851586954560730 135325290544038318))) (.seq (.seq (.w4 136449146172804886 140671086234373934 129552880398831510 129834123516644938) (.w4 123644328236357202 93101763525280154 64248890484001662 69455919852226478)) (.seq (.w4 126597526251966550 69033694495446026 129408810005366690 15168598403783378) (.seq (.w4 118154775879945009 128988680682015222 140108320869781250 14432153343954526) (.w4 64389786871598654 69455919829813170 203004586 0))))))))
def a22 : List (Nat × Nat) := [(1428,1085480769759592481),(1105,23203278857567657964289489646076119151317961015343),(48,6085148765112853496423448748335115),(753,410085578698744227632451094766323379792646650729332764),(160,927822342577987617),(102,927822347007279137),(107,4178570087715638700423239937753102),(1548,225454664403166304840456220162237437022369934312552114403858956312)]
noncomputable def s23 := ReplayFast.carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s22,ReplayFast.get4 s22 0) p22).1 a22 = true := by
  simp only [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : ReplayFast.Good4 f s22) : ReplayFast.Good4 f s23 := ReplayFast.splice4 h ok22

def p23 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 71993670009952305 69174436247178698 135882734469711778 173707473143270854) (.w4 125750511363624406 130257856421890630 190213271886697722 240170750851747414)) (.seq (.w4 136026929300442618 129552880389003862 124207394155990814 211180460492525162) (.w4 93099959583313350 64109188141616654 22592311872522154 135464009622687326))) (.seq (.seq (.w4 190913385903063471 140951388616722694 22308942973178730 79306036513669746) (.w4 64390504099940526 68752374102558498 140671253643071038 241579848115228562)) (.seq (.w4 129834123516644938 123638572982802002 145034402419147162 17382679864739554) (.w4 97463710840983162 129978309789683194 211177874855366310 241579848111165026)))) (.seq (.seq (.seq (.w4 79309472593019506 201047464243954074 53518405485923914 61996493741557438) (.w4 134479322824410578 53411511065974410 67063570483741298 63968283047433370)) (.seq (.w4 174024780035328594 124204984686022230 128423398476156506 211180370184831366) (.w4 16541268885340802 149680359739561502 53273561027510858 352447213666906))) (.seq (.seq (.w4 137717827892477954 145034244553903858 140108329461026570 22031234582253222) (.w4 79309472593020342 211177874748411318 128710568582644354 129552876095739870)) (.seq (.w4 129978442928033566 196540105475070550 151222905846956494 197947348424261826) (.seq (.w4 40321919765909918 19773627851932250 50173445031919818 134619829280769418) (.w4 136871341459838602 123782647670837026 190632907277271238 127726544257483378)))))) (.seq (.seq (.seq (.seq (.w4 41729105646520526 201047464243959666 131663942793498186 241579848111165026) (.w4 70685561587437166 101685006615512946 53557126736218786 126599566270726146)) (.seq (.w4 185564339148755978 130394908664729206 237217213604762922 124204855833071214) (.w4 13725824311168602 136167473549088626 238339608917118558 14429361464086062))) (.seq (.seq (.w4 128710568582644354 39759999441147870 188558803331514978 241579848200818289) (.w4 67204115700816335 87192129043499854 224410535992824010 351845918513614)) (.seq (.w4 188521973834646914 144890320168357458 107034332543389198 120966794139469602) (.w4 129978309790994186 131804684507221918 123639157098352074 51445996605083202)))) (.seq (.seq (.seq (.w4 241579848111165026 79309472593019506 201047464243954074 123500120496868938) (.w4 126313314387461610 59181593661607798 233272402025448818 129978309781426198)) (.seq (.w4 6970291726126602 79309472593020342 45251004497464758 241579848111165026) (.w4 129836086237791990 144925118172829266 123356973542081061 125751817096466006))) (.seq (.seq (.w4 71145963811703666 107034117686757146 130253926439785482 135463979459220718) (.w4 237217213605941030 126456578330398318 211177020156085410 129412276044236214)) (.seq (.w4 127726544230095570 22588807230195918 214980441397595754 44826368633308650) (.seq (.w4 42579006590752110 180495830963785230 53413143203350022 240170123811424034) (.w4 22028391242075770 6970403578381750 136871341446596814 128708451163904598))))))) (.seq (.seq (.seq (.seq (.seq (.w4 41732524441147358 201047464243959666 241579848111165026 48451301769675162) (.w4 193867391480300794 70388078019770 36241537537083418 237218854205853178)) (.seq (.w4 126456655646756462 129412276044235938 214980441259186898 129831022546716386) (.w4 69174572584113746 238341017560352546 140670935710107514 128711805532835730))) (.seq (.seq (.w4 201047464338593758 14429365706231386 72976285616997731 42576932109485494) (.w4 136167473622225222 214980441435344478 61997283879747994 129831022546718330)) (.seq (.w4 64253991761843794 180501646448594426 130394582306719142 129978309790994186) (.w4 214980441333108382 211177874852744650 129554993512776322 124067468417109790)))) (.seq (.seq (.seq (.w4 55346317670942050 127300483570664854 128992640522459598 90145825274269466) (.w4 199777077389494058 185286240047400870 129271156245858734 214978744758241454)) (.seq (.w4 233272402033708802 106895630819331694 135464009465530142 185428914483170866) (.w4 141935975416530826 124064238607729850 140671399559499210 22594811518322894))) (.seq (.seq (.w4 136167473688415850 56267050362408542 211180460482433873 93098538009692906) (.w4 135464009497252874 64107916859215298 129412276049610774 67906278480747218)) (.seq (.w4 42577421769705242 124064238607730894 224413017338908106 241579848104478270) (.seq (.w4 22592311995731562 141935975416532122 135745454383498426 53517146975833546) (.w4 224410535965558462 91414812046200342 239608269221595078 80156899603319442)))))) (.seq (.seq (.seq (.seq (.w4 17384904513094438 177402604223530558 238341597309899626 67348985002003906) (.w4 180502252076340374 102530548127565734 65234181717166558 64107878074616798)) (.seq (.w4 42577421769836562 135604356117890402 135745441551290118 129978309790994202) (.w4 131804942205259678 129271173563223626 22594811518324234 136167473688415850))) (.seq (.seq (.w4 14429365910179422 124629172829720011 352490132674966 53557127762478474) (.w4 190635123589054466 136026929319969226 131804675907721814 128426984854586530)) (.seq (.w4 136167473549082986 201047464444887666 180499692225498698 136869314166721502) (.w4 181061439664230154 177124689719662178 68752374097841926 211180391705543026)))) (.seq (.seq (.seq (.w4 22592311821930078 190632906255080146 90848786892262110 87192528424865362) (.w4 78182425895703578 64248628441843554 69315332629267058 128284318949377966)) (.seq (.w4 124204756938331050 129273827691659674 135325230535344770 136026925117542146) (.w4 131804675907721814 241579848111165026 60276966022909514 166145211356219078))) (.seq (.seq (.w4 55245500938388674 142357431950579054 238344706937914634 186693760948437618) (.w4 127019975022284742 176697456493663674 52430643614778726 131663886958923338)) (.seq (.w4 129550131709808290 62002236052410142 201047348455476858 72694569994585499) (.seq (.w4 74523268257616474 128567606343174874 46236081024336506 142359944608550406) (.w4 50458450514740646 62000792822941030 48858578 0))))))))
def a23 : List (Nat × Nat) := [(1354,21923940812471187319761015806646166551889308934178),(1030,179605216452930204400956859257970886707358615482941454),(1318,6110751314452400365953861867371069048705515548),(1651,1247920636221591603419802435662),(1428,113259563302945),(358,628935806757788636778018226238),(372,3855365277389799872339179951444259517130585053461163671735958336048137796100693442592)]
noncomputable def s24 := ReplayFast.carry4 6 s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s23,ReplayFast.get4 s23 0) p23).1 a23 = true := by
  simp only [s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : ReplayFast.Good4 f s23) : ReplayFast.Good4 f s24 := ReplayFast.splice4 h ok23

def p24 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 135745454358466169 131804675907721814 41734800858353226 136167473618556786) (.w4 229861104030387806 103516002708691342 101122984261913566 128146819820489234)) (.seq (.w4 135463648641614458 128708610083983142 126036865538398174 130255464015792862) (.w4 129550428063598002 62037420424498974 117310205054097797 136449128966065022))) (.seq (.seq (.w4 103551762565762862 224406954015267125 113651124848234054 128426117132389190) (.w4 128708399724172542 41732524512712670 50879589307586418 51302789586816366)) (.seq (.w4 136167473549089398 52426606570442334 3588808104381255 101546008591013514) (.w4 135463902070900450 131804684497656406 41734800858353226 136167473618556786)))) (.seq (.seq (.seq (.w4 50913386512846430 203018287324795105 3588932654662226 22735218439684154) (.w4 237217170648274138 129552880390835822 128711805532835614 158370973918762974)) (.seq (.w4 20900734689809310 53552270029160466 113511877706060010 52289485318981402) (.w4 128708610082803214 211177874922215390 129412276044238334 152385068196240082))) (.seq (.seq (.w4 123503650895888469 49616160276025074 3209017030410834 232430180481043609) (.w4 128570544007350278 123501361740714482 129978309789945622 201050062797999782)) (.seq (.w4 126036865459490314 241579848111165026 185569603733916382 128567614830086214) (.seq (.w4 232435093854293154 139263818696691318 161641740635937002 52428573627717114) (.w4 134616925883008358 3166595685357490 214980441396940218 41730218046328486)))))) (.seq (.seq (.seq (.seq (.w4 152355570429400946 136167473623928430 141618617227218526 101403523052537714) (.w4 94086702576502554 17385020606453006 135885826901875318 214980441435344478)) (.seq (.w4 124626892278533642 43418976636340294 113506882666567914 41732524512708518) (.w4 136167473618556786 119385886523199070 130256516276620406 48065758604499178))) (.seq (.seq (.w4 72694565672259078 128565969959847706 20337935202323990 138135363220607602) (.w4 12174439172870558 49892970778132498 53557127765364466 152348427781473638)) (.seq (.w4 136871350047674134 140108329454606934 214980441333108390 127863884496574034) (.w4 123639436199660254 126036865459492414 241579848111165026 49050869557530859)))) (.seq (.seq (.seq (.w4 128563710714382334 130118656460134886 89584919738256910 135884263441370074) (.w4 136871358637870858 41734800779188822 136167473618556786 97886825353907806)) (.seq (.w4 186695314617241170 28922771530514642 70383776891022 49048507312969962) (.w4 68756634862028134 68893407984816978 128424343334881050 238344273202711058))) (.seq (.seq (.w4 152352147243598458 41730265220060734 241579848111165026 128992043638656586) (.w4 181025195463481202 185287056168913162 100841496424155206 136026925117280006)) (.seq (.w4 128992468767018594 180499095198174718 135464009622687326 16821898834249127) (.seq (.w4 186407003264586778 166707813538271646 128851903069095462 90708070924358802) (.w4 90285059479899630 102249051674970290 188100551715263498 135321768842302546))))))) (.seq (.seq (.seq (.seq (.seq (.w4 237217213604761346 131804946500226670 241579848111165026 121673694244179530) (.w4 101404347558596202 68751588174269510 127441642045638566 39903014391978446)) (.seq (.w4 55943377152311298 143448393374957578 101089080804967030 174870630775720202) (.w4 160514225835937774 177829090145015010 4575675740394714 135463957903769614))) (.seq (.seq (.w4 131945683988978262 241579848111165026 126036556383194698 97884523147365762) (.w4 110551704526720594 160476061821503394 219907941305879566 130256464719712946)) (.seq (.w4 135322945533969674 241579848111165026 101405073476622194 55981709750765534) (.w4 126458768652305745 211178703727690962 55946615728836094 52428676639820510)))) (.seq (.seq (.seq (.w4 86908712776138883 51159333333143463 4297035509465094 21887748359001594) (.w4 135463743284641866 129552884683971158 201050874547474206 200522297216664046)) (.seq (.w4 181064609208145069 140955868301691322 93240615610814038 179375437304104738) (.w4 55943291265814134 109004558533728718 135182504482245442 136167696966160138))) (.seq (.seq (.w4 211183162064703070 52428676633005566 218744568922311390 135463979458956290) (.w4 152597923607154458 70375367181958 32159978570843498 108160734841341678)) (.seq (.w4 129552824654299630 128711805532835614 211180460492527582 152672264138460670) (.seq (.w4 94089670455399497 129130148287810878 68757356240507122 68611529240284330) (.w4 110974629921621798 87614706641079370 136730603970432774 129412409198186270)))))) (.seq (.seq (.seq (.seq (.w4 126036865538398930 109285646970981938 203015680234787955 135465564196246462) (.w4 21923886171101782 128426074212210793 45248487728418422 128144156936180962)) (.seq (.w4 129975204624138862 241579848111165026 211182736838168138 126596358038687230) (.w4 231446869222003827 217022604706086 223562984209055746 103516397735707542))) (.seq (.seq (.w4 129552824654302786 201050874547474206 126036865461063178 183314777024403667) (.w4 95492638782462010 232434784770133978 69597052477441954 102247741707717462)) (.seq (.w4 188099031282028118 86911040599824346 126596705989234138 106753037924242442) (.seq (.w4 63968025378753434 127863721261206554 136730603970432790 129412280345366322) (.w4 211180460425419474 109037969099525630 161637007653672337 123357871162459494))))) (.seq (.seq (.seq (.w4 218637824971705858 237217183540118738 129552880390573678 123923217712221982) (.w4 129413890950630042 126036865478105810 194571375106229979 2041249787347262)) (.seq (.w4 128569912620815866 201047520178540294 131947956015535322 241579848111165026) (.w4 219726664740182614 72692864901125286 124063078908758014 123923514004147990))) (.seq (.seq (.w4 97182067234278042 136026929406609630 110554973107028287 72698289439180570) (.w4 95494167694608434 204563792822046147 93663918969392694 8520835053715774)) (.seq (.w4 128147214896795206 237217170705025690 129552876095868526 128711805532835614) (.seq (.w4 211180460492527582 126596023039364606 239469700570450587 112525362240359838) (.w4 102248300065262078 93100706907359006 82439850781248082 0))))))))
def a24 : List (Nat × Nat) := [(440,5172524538564784501607917838516273),(735,10993697431072064051019565514326163),(1423,62265103701491547223212094),(22,5731528376976624000261409911795495212012404740),(885,2843664912469095999681823674272439561423011883),(1236,89730029755073993645517751607811080270),(372,62266800815457127249723446),(1019,5517171962198124751022542194614286),(397,10953132608237319132510681912025166),(1001,149916247504722967320338605),(1424,510075729522524179260378669101),(768,737774545759006620836698384568915682549802),(155,236860954253852880685649733304461792903185),(774,631411686836359379183861219382),(438,308313820370968033697825634333692992870629415988977689),(79,73444613643463093913658072364881657914),(678,345766932551922845961211038585122378596414),(585,3855431984490172291441728567386418357435644947709377669061078723989913087790186676268)]
noncomputable def s25 := ReplayFast.carry4 6 s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s24,ReplayFast.get4 s24 0) p24).1 a24 = true := by
  simp only [s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : ReplayFast.Good4 f s24) : ReplayFast.Good4 f s25 := ReplayFast.splice4 h ok24

def p25 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 129129083050461477 135745441551945494 140108329461026586 124767719989513822) (.w4 147530510737017254 112525675844933398 82686656768313854 88877684608927518)) (.seq (.w4 127163482669910502 32303185806428682 130256516345562702 128004480247469470) (.w4 135463957985300238 129975247478525714 130397142176567182 45391145052868058))) (.seq (.seq (.w4 241579848111165026 227048561768863602 237217166432474986 169489557557025490) (.w4 74524337732651862 128004656442316002 197529409404473014 633333775532158)) (.seq (.w4 49892970824400906 134621315382182126 135464065361580658 131804676007595822) (.w4 211183037405398282 214980441397595646 241579848111165026 177546995693096558)))) (.seq (.seq (.seq (.w4 73397789361511126 102247737447876458 124770786546355270 135463957984644870) (.w4 97744837922852626 130397146480709190 128710568579110770 129412276044240862)) (.seq (.w4 164561116942768850 10205342711873538 125751864284614262 197947343951302106) (.w4 210899049844118130 95494305049020638 131945361956343310 241579848111165026))) (.seq (.seq (.w4 128992043638656586 109005164135782258 95527170217413030 71882855486865) (.w4 68751588103619942 130256516234282246 128004480247465754 95495894319959002)) (.seq (.w4 237217213604759974 129552880390573678 128711805532835614 211180460492527582) (.seq (.w4 130394882957446654 122377376205999130 200942104555492082 52565578658812141) (.w4 2604311561441006 87331522255066330 237217170645387706 129552880390835822)))))) (.seq (.seq (.seq (.seq (.w4 128711805532835614 200871685357377502 110834102929265018 135465340937242402) (.w4 241579848114835250 206961637459728350 92959063203974246 128846641702963722)) (.seq (.w4 194714255943994058 130256516212266106 198373396223561118 136871358637741138) (.w4 129412276044238446 201050062798002898 126597217115508234 2744533502956959))) (.seq (.seq (.w4 93803685739564622 97185001820064370 45248676783525462 136167473622224502) (.w4 214980441435344478 126597217115510354 129129611418045035 224831902249293087)) (.seq (.w4 135323018694039466 131945675399040622 241579848111165026 128147618708524618) (.w4 97744459914975479 93807340846517702 73397789254556374 93099942408423274)))) (.seq (.seq (.seq (.w4 110551253555939098 128147425337871454 134476274411700846 109005164107340406) (.w4 129552824559800086 128711805532835614 126456569812031454 52428676637071218)) (.seq (.w4 97744459914972187 190214092327947718 93662836530809754 110552417456424862) (.w4 135885779694851298 241579848110771978 126036865538398174 130397146403637690))) (.seq (.seq (.w4 69175952405859735 187538538010579698 184440419212659306 126036865538526838) (.w4 136167473701391946 93840686988201566 220608746816083089 112525362278109618)) (.seq (.w4 64109046312405502 93382164731856678 184440419212659306 136589711850016374) (.seq (.w4 136026925117542146 128708708861939506 128144156884801502 126036865522140326) (.w4 241579848111165026 122410293868957290 94089670455399497 129130148287810878))))))) (.seq (.seq (.seq (.seq (.seq (.w4 136167692671717126 127863854510706186 65656896682396706 104501719185034074) (.w4 183032477362490698 241579848065944962 79165496639130955 74525772250418614)) (.seq (.w4 238341610264271446 67488532809551663 114810886187585438 191055115464544045) (.w4 119697764381559810 64107886693912662 102107141659494250 183032224002935886))) (.seq (.seq (.w4 122374959215351010 135463957984123510 136308537538055790 214980441333108634) (.w4 87613143221472850 211179927768337978 129412276044238334 126594970771856082)) (.seq (.w4 185284522135162263 80856455226265818 184864280948575306 135463957971405858) (.w4 122374551183890398 78323528317341290 97744425555266054 41873313422839378)))) (.seq (.seq (.seq (.w4 129552704370969626 135889417438957342 89547563208347078 122658293970176802) (.w4 63968562324641286 241718597000170626 90285295757499050 102107051476191270)) (.seq (.w4 136589879365798202 136871358637870858 132930416910208802 122374551278389690) (.w4 97745971725274730 41873313422839378 129552704370969626 83148043677798174))) (.seq (.seq (.w4 194289882938541697 130256417438761878 170648111025031390 111399462443226278) (.w4 140248873769307914 132789868392681118 52428676620552634 128145217797688898)) (.seq (.w4 126036865522140326 241579848111165026 129832869356145759 109002462603314642) (.seq (.w4 136167473618556786 102247879311691358 125749286299077726 202732663377953038) (.w4 225116203381751810 213153856251691226 102248643668282950 122377016533126238)))))) (.seq (.seq (.seq (.seq (.w4 129978309789552142 214980441332977318 132930605878416978 211179927768337978) (.w4 129412276044238334 121672361653934802 170683664792359666 122655772824377469)) (.seq (.w4 90287374547096806 67346150265392254 170646693772858514 135324620632296498) (.w4 68191606058583934 128144156864349986 126036865522140326 136167473550003818))) (.seq (.seq (.w4 180499103823497394 136874579857444538 107351644685277150 32305844261427005) (.w4 215822843331150046 81702087082449358 181062698027911422 201612956859830746)) (.seq (.w4 136026929412378182 131945675399040622 128992043558309534 93240667070860990) (.seq (.w4 106751337085863778 64250045823259378 135464009565801442 41873313435029178) (.w4 129552704370969626 214978113458999070 186232912136965726 240174113854390910))))) (.seq (.seq (.seq (.w4 124063078909416522 109145274600458082 63968291634875470 180499095237756706) (.w4 41873313435029178 135320695049882650 136167473628647178 128992468865191518)) (.seq (.w4 52463745124339210 124628348123811445 238343624506673826 131804624467988230) (.w4 241579848111165026 125752710584536650 234789084974222774 126597139710281978))) (.seq (.seq (.w4 106893251457650774 118576773618534174 174871983811398962 172757463925852690) (.w4 123640157875541078 136871350047411990 140530662184521630 125893529597188062)) (.seq (.w4 68612641690289618 90285338678331210 129411833717132122 127054553752607442) (.seq (.w4 197949182197305269 130255970900315762 93945191990890070 136026925108497182) (.w4 125788156870466134 0 0 0))))))))
def a25 : List (Nat × Nat) := [(567,42207877508779644282329344063308251190),(1498,1639277654478045753179297469195003095865876509),(1427,45312037086343761610446450944938962875260945662114),(666,4928807733548884269617647242310518861036372013),(850,347128062019606599815322786922784065437754),(815,8113944350726798655004542443274256),(1212,82422155845767422238140101835382718638),(372,7600927833915757412406),(877,2427663771853440412107267891063748413877487515876587061289),(902,42374030936448306851724167560464810038),(893,54460764962600809943068655239078876858912206095041050927236434478878146728898335120433164)]
noncomputable def s26 := ReplayFast.carry4 6 s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s25,ReplayFast.get4 s25 0) p25).1 a25 = true := by
  simp only [s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : ReplayFast.Good4 f s25) : ReplayFast.Good4 f s26 := ReplayFast.splice4 h ok25

def p26 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.w4 126456569812028917 45389117796191738 129548933310388082 125791502649462558) (.seq (.w4 915470294127361 90709282105132242 123784756486146586 131947956015535322) (.w4 211177879156103766 129412276044238334 214417503184984786 124484703081273630))) (.seq (.w4 125752564527995510 125470556886206966 126315814998835270 41873734327142450) (.seq (.w4 124063972312552374 135745432961355526 140530541929631514 128992468767018594) (.w4 52428556377986930 66782302691330902 90285338678331602 188098773545453474)))) (.seq (.seq (.w4 135467204973890946 2607472591800839 93945144884791406 241579848111165026) (.seq (.w4 126036865538397778 143450463622991294 130117144539502054 123781707027253778) (.w4 201047468637226150 214980441330096042 136167473543319206 126036865645612638))) (.seq (.w4 160513066225012159 92821881941330914 151929621312903130 204988126897049018) (.seq (.w4 128569848186474070 66782276898327046 68612383935104954 121673299002198870) (.w4 136026916528000774 128711805532835634 52428556380739550 104645699265531267))))) (.seq (.seq (.seq (.w4 135780634513311766 64108767270865513 180498266431622930 135889374428597218) (.seq (.w4 129412297525104394 211180460425419474 36525301798079998 121671538003742294) (.w4 64288408488707538 219201075594730101 135885307121439754 129412297525104394))) (.seq (.w4 36525301800966866 121671538003742294 106931867460371922 66359948570465153) (.seq (.w4 64248937718941470 121671538004397638 241579848110247686 52428556460822090) (.w4 206815124444057347 20483242496036562 35823018877714930 135886174652138062)))) (.seq (.seq (.w4 131663947113241174 39899715759836834 63968446358258799 200485094142184974) (.seq (.w4 201047468645351918 214980441385271370 41873536912658086 129552704370970170) (.w4 17423636615859998 130254497622071357 136026929328490038 241579848111165026))) (.seq (.w4 200165601253988210 100563247068676594 17385020478522934 36945100411440762) (.seq (.w4 4855445495939094 41874627617292410 128146819646821594 86908072757893750) (.w4 135463962278956514 129552884683971158 128711805532835614 126036865607866334)))))) (.seq (.seq (.seq (.seq (.w4 197916219438337530 63688822346816106 129978309778675122 129831606652833446) (.seq (.w4 241579848111165026 199642438815878587 211748367435114 241583138051003738) (.w4 131696674577911454 12039998193992005 71775346164878 138842151684347342))) (.seq (.w4 131663904067358566 41732687759219286 51443578724224454 43561738228368823) (.seq (.w4 48626277592794922 70298377623898094 130536891776177662 123356492297473602) (.w4 123641794150991286 129978309790076686 214980441333108390 129831606583367250)))) (.seq (.seq (.w4 136167473618556786 126491633962782302 49472485001204561 4859306672067594) (.seq (.w4 136871341481989650 41734800779188822 136167473618556786 161535363052539486) (.w4 174028568052697681 775969639960182 2040803107345894 86768572289193466))) (.seq (.w4 135888549852813942 131945361956343578 41734800858353226 129552704370970218) (.seq (.w4 125052630835597086 51300728130670247 204989660206403086 174023856500575194) (.w4 37225080702961014 136026916527997982 41732631920578354 136167473618556786))))) (.seq (.seq (.seq (.w4 37123414756494942 126594936349594089 106755640705486454 136026916527999570) (.seq (.w4 129552824654303026 201050874547474206 106788471384774514 128849089778096473) (.w4 238341279553754366 190350221180076678 151083289492653550 129978309711303146))) (.seq (.w4 214980441341235102 126036865459492434 129837181459959394 178072396965154398) (.seq (.w4 174871580019723794 94226834472372746 140530357227687094 127444644031563262) (.w4 117169269999338866 101403767793192090 36666142347822874 136308434454905886)))) (.seq (.seq (.w4 125893619871583818 135182319711487442 136167473618556786 129130547768790622) (.seq (.w4 75086759481216563 70022039584183306 70863311918402534 92959960829069094) (.w4 120970534989793910 45248487754501698 135604510781935106 136026916528000774))) (.seq (.w4 129412276044238642 136906238137539282 128425210923780037 135886183325566218) (.seq (.w4 241579848111165026 151050356711692146 125050595061599922 70301457232891314) (.w4 3920351004722 0 0 0)))))))
def a26 : List (Nat × Nat) := [(964,11034259765633912496556456375640094),(960,8892258491163979923510),(972,77076621928266525644898358),(895,1020139064530171812329636470862),(912,294557058544507198241919075184095108762571270742267385546928424975100127750487289983104074017049554468892)]
noncomputable def s27 := ReplayFast.carry4 6 s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s26,ReplayFast.get4 s26 0) p26).1 a26 = true := by
  simp only [s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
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
  let v : Nat := (if page < 38 then (if page < 19 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x27ec4fd49fa13f327e44fc49f813ef27dc4fb49f613eb27d44fa49f413e727cc4f949f213e318f631a462d8c1117f62dd45558a7414e429c05360a3813a8209441108210fb01f5c3ea87840cbc18b82f904e909c812f423d83f907f00fdc1fb036b064807e408480ff01a00268049804b0032006000b0014 else 0x286c50d4a1a1433286450c4a18142f285c50b4a16142b285450a4a141427284c5094a12142328445084a10141f283c5074a0e141b28345064a0c1417282c5054a0a141328245044a08140f281c5034a06140b28145024a041407280c5014a02140328045004a0013ff27fc4ff49fe13fb27f44fe49fc13f7) else (if page < 3 then 0x28ec51d4a3a147328e451c4a38146f28dc51b4a36146b28d451a4a34146728cc5194a32146328c45184a30145f28bc5174a2e145b28b45164a2c145728ac5154a2a145328a45144a28144f289c5134a26144b28945124a241447288c5114a22144328845104a20143f287c50f4a1e143b287450e4a1c1437 else 0x296c52d4a5a14b3296452c4a5814af295c52b4a5614ab295452a4a5414a7294c5294a5214a329445284a50149f293c5274a4e149b29345264a4c1497292c5254a4a149329245244a48148f291c5234a46148b29145224a441487290c5214a42148329045204a40147f28fc51f4a3e147b28f451e4a3c1477)) else (if page < 6 then (if page < 5 then 0x29ec53d4a7a14f329e453c4a7814ef29dc53b4a7614eb29d453a4a7414e729cc5394a7214e329c45384a7014df29bc5374a6e14db29b45364a6c14d729ac5354a6a14d329a45344a6814cf299c5334a6614cb29945324a6414c7298c5314a6214c329845304a6014bf297c52f4a5e14bb297452e4a5c14b7 else 0x2a6c54d4a9a15332a6454c4a98152f2a5c54b4a96152b2a5454a4a9415272a4c5494a9215232a445484a90151f2a3c5474a8e151b2a345464a8c15172a2c5454a8a15132a245444a88150f2a1c5434a86150b2a145424a8415072a0c5414a8215032a045404a8014ff29fc53f4a7e14fb29f453e4a7c14f7) else (if page < 7 then 0x2aec55d4aba15732ae455c4ab8156f2adc55b4ab6156b2ad455a4ab415672acc5594ab215632ac45584ab0155f2abc5574aae155b2ab45564aac15572aac5554aaa15532aa45544aa8154f2a9c5534aa6154b2a945524aa415472a8c5514aa215432a845504aa0153f2a7c54f4a9e153b2a7454e4a9c1537 else (if page < 8 then 0x2b6c56d4ada15b32b6456c4ad815af2b5c56b4ad615ab2b5456a4ad415a72b4c5694ad215a32b445684ad0159f2b3c5674ace159b2b345664acc15972b2c5654aca15932b245644ac8158f2b1c5634ac6158b2b145624ac415872b0c5614ac215832b045604ac0157f2afc55f4abe157b2af455e4abc1577 else 0x2bec57d4afa15f32be457c4af815ef2bdc57b4af615eb2bd457a4af415e72bcc5794af215e32bc45784af015df2bbc5774aee15db2bb45764aec15d72bac5754aea15d32ba45744ae815cf2b9c5734ae615cb2b945724ae415c72b8c5714ae215c32b845704ae015bf2b7c56f4ade15bb2b7456e4adc15b7)))) else (if page < 14 then (if page < 11 then (if page < 10 then 0x2c6c58d4b1a16332c6458c4b18162f2c5c58b4b16162b2c5458a4b1416272c4c5894b1216232c445884b10161f2c3c5874b0e161b2c345864b0c16172c2c5854b0a16132c245844b08160f2c1c5834b06160b2c145824b0416072c0c5814b0216032c045804b0015ff2bfc57f4afe15fb2bf457e4afc15f7 else 0x2cec59d4b3a16732ce459c4b38166f2cdc59b4b36166b2cd459a4b3416672ccc5994b3216632cc45984b30165f2cbc5974b2e165b2cb45964b2c16572cac5954b2a16532ca45944b28164f2c9c5934b26164b2c945924b2416472c8c5914b2216432c845904b20163f2c7c58f4b1e163b2c7458e4b1c1637) else (if page < 12 then 0x2d6e5ad8b5a96b42d665ac8b5896af2d5c5ab4b5616ab2d545aa4b5416a72d4c5a94b5216a32d445a84b50169f2d3c5a74b4e169b2d345a64b4c16972d2c5a54b4a16932d245a44b48168f2d1c5a34b46168b2d145a24b4416872d0c5a14b4216832d045a04b40167f2cfc59f4b3e167b2cf459e4b3c1677 else (if page < 13 then 0x2dee5bd8b7a96f42de65bc8b7896f02dde5bb8b7696ec2dd65ba8b7496e82dce5b98b7296e42dc65b88b7096e02dbe5b78b6e96dc2db65b68b6c96d82dae5b58b6a96d42da65b48b6896d02d9e5b38b6696cc2d965b28b6496c82d8e5b18b6296c42d865b08b6096c02d7e5af8b5e96bc2d765ae8b5c96b8 else 0x2e705cdcb9b17352e685cccb9917312e605cbcb97172d2e585cacb9517292e505c9cb9317242e465c88b9097202e3e5c78b8e971c2e365c68b8c97182e2e5c58b8a97142e265c48b8897102e1e5c38b86970c2e165c28b8497082e0e5c18b8297042e065c08b8097002dfe5bf8b7e96fc2df65be8b7c96f8))) else (if page < 16 then (if page < 15 then 0x2ef05ddcbbb17752ee85dccbb917712ee05dbcbb7176d2ed85dacbb517692ed05d9cbb317652ec85d8cbb117612ec05d7cbaf175d2eb85d6cbad17592eb05d5cbab17552ea85d4cba917512ea05d3cba7174d2e985d2cba517492e905d1cba317452e885d0cba117412e805cfcb9f173d2e785cecb9d1739 else 0x2f705edcbdb17b52f685eccbd917b12f605ebcbd717ad2f585eacbd517a92f505e9cbd317a52f485e8cbd117a12f405e7cbcf179d2f385e6cbcd17992f305e5cbcb17952f285e4cbc917912f205e3cbc7178d2f185e2cbc517892f105e1cbc317852f085e0cbc117812f005dfcbbf177d2ef85decbbd1779) else (if page < 17 then 0x2ff05fdcbfb17f52fe85fccbf917f12fe05fbcbf717ed2fd85facbf517e92fd05f9cbf317e52fc85f8cbf117e12fc05f7cbef17dd2fb85f6cbed17d92fb05f5cbeb17d52fa85f4cbe917d12fa05f3cbe717cd2f985f2cbe517c92f905f1cbe317c52f885f0cbe117c12f805efcbdf17bd2f785eecbdd17b9 else (if page < 18 then 0x307060dcc1b1835306860ccc191831306060bcc17182d305860acc1518293050609cc1318253048608cc1118213040607cc0f181d3038606cc0d18193030605cc0b18153028604cc0918113020603cc07180d3018602cc0518093010601cc0318053008600cc01180130005ffcbff17fd2ff85fecbfd17f9 else 0x30f061dcc3b187530e861ccc39187130e061bcc37186d30d861acc35186930d0619cc33186530c8618cc31186130c0617cc2f185d30b8616cc2d185930b0615cc2b185530a8614cc29185130a0613cc27184d3098612cc2518493090611cc2318453088610cc211841308060fcc1f183d307860ecc1d1839))))) else (if page < 28 then (if page < 23 then (if page < 21 then (if page < 20 then 0x317062dcc5b18b5316862ccc5918b1316062bcc5718ad315862acc5518a93150629cc5318a53148628cc5118a13140627cc4f189d3138626cc4d18993130625cc4b18953128624cc4918913120623cc47188d3118622cc4518893110621cc4318853108620cc411881310061fcc3f187d30f861ecc3d1879 else 0x31f063dcc7b18f531e863ccc7918f131e063bcc7718ed31d863acc7518e931d0639cc7318e531c8638cc7118e131c0637cc6f18dd31b8636cc6d18d931b0635cc6b18d531a8634cc6918d131a0633cc6718cd3198632cc6518c93190631cc6318c53188630cc6118c1318062fcc5f18bd317862ecc5d18b9) else (if page < 22 then 0x327064dcc9b1935326864ccc991931326064bcc97192d325864acc9519293250649cc9319253248648cc9119213240647cc8f191d3238646cc8d19193230645cc8b19153228644cc8919113220643cc87190d3218642cc8519093210641cc8319053208640cc811901320063fcc7f18fd31f863ecc7d18f9 else 0x32f065dccbb197532e865cccb9197132e065bccb7196d32d865accb5196932d0659ccb3196532c8658ccb1196132c0657ccaf195d32b8656ccad195932b0655ccab195532a8654cca9195132a0653cca7194d3298652cca519493290651cca319453288650cca11941328064fcc9f193d327864ecc9d1939)) else (if page < 25 then (if page < 24 then 0x337066dccdb19b5336866cccd919b1336066bccd719ad335866accd519a93350669ccd319a53348668ccd119a13340667cccf199d3338666cccd19993330665cccb19953328664ccc919913320663ccc7198d3318662ccc519893310661ccc319853308660ccc11981330065fccbf197d32f865eccbd1979 else 0x33f067dccfb19f533e867cccf919f133e067bccf719ed33d867accf519e933d0679ccf319e533c8678ccf119e133c0677ccef19dd33b8676cced19d933b0675cceb19d533a8674cce919d133a0673cce719cd3398672cce519c93390671cce319c53388670cce119c1338066fccdf19bd337866eccdd19b9) else (if page < 26 then 0x347268e0d1b9a36346a68d0d199a32346268c0d179a2e345a68b0d159a2a345268a0d139a26344a6890d111a213440687cd0f1a1d3438686cd0d1a193430685cd0b1a153428684cd091a113420683cd071a0d3418682cd051a093410681cd031a053408680cd011a01340067fccff19fd33f867eccfd19f9 else (if page < 27 then 0x34f269e0d3b9a7634ea69d0d399a7234e269c0d379a6e34da69b0d359a6a34d269a0d339a6634ca6990d319a6234c26980d2f9a5e34ba6970d2d9a5a34b26960d2b9a5634aa6950d299a5234a26940d279a4e349a6930d259a4a34926920d239a46348a6910d219a4234826900d1f9a3e347a68f0d1d9a3a else 0x35726ae0d5b9ab6356a6ad0d599ab235626ac0d579aae355a6ab0d559aaa35526aa0d539aa6354a6a90d519aa235426a80d4f9a9e353a6a70d4d9a9a35326a60d4b9a96352a6a50d499a9235226a40d479a8e351a6a30d459a8a35126a20d439a86350a6a10d419a8235026a00d3f9a7e34fa69f0d3d9a7a)))) else (if page < 33 then (if page < 30 then (if page < 29 then 0x35f26be0d7b9af635ea6bd0d799af235e26bc0d779aee35da6bb0d759aea35d26ba0d739ae635ca6b90d719ae235c26b80d6f9ade35ba6b70d6d9ada35b26b60d6b9ad635aa6b50d699ad235a26b40d679ace359a6b30d659aca35926b20d639ac6358a6b10d619ac235826b00d5f9abe357a6af0d5d9aba else 0x36726ce0d9b9b36366a6cd0d999b3236626cc0d979b2e365a6cb0d959b2a36526ca0d939b26364a6c90d919b2236426c80d8f9b1e363a6c70d8d9b1a36326c60d8b9b16362a6c50d899b1236226c40d879b0e361a6c30d859b0a36126c20d839b06360a6c10d819b0236026c00d7f9afe35fa6bf0d7d9afa) else (if page < 31 then 0x36f26de0dbb9b7636ea6dd0db99b7236e26dc0db79b6e36da6db0db59b6a36d26da0db39b6636ca6d90db19b6236c26d80daf9b5e36ba6d70dad9b5a36b26d60dab9b5636aa6d50da99b5236a26d40da79b4e369a6d30da59b4a36926d20da39b46368a6d10da19b4236826d00d9f9b3e367a6cf0d9d9b3a else (if page < 32 then 0x37726ee0ddb9bb6376a6ed0dd99bb237626ec0dd79bae375a6eb0dd59baa37526ea0dd39ba6374a6e90dd19ba237426e80dcf9b9e373a6e70dcd9b9a37326e60dcb9b96372a6e50dc99b9237226e40dc79b8e371a6e30dc59b8a37126e20dc39b86370a6e10dc19b8237026e00dbf9b7e36fa6df0dbd9b7a else 0x37f26fe0dfb9bf637ea6fd0df99bf237e26fc0df79bee37da6fb0df59bea37d26fa0df39be637ca6f90df19be237c26f80def9bde37ba6f70ded9bda37b26f60deb9bd637aa6f50de99bd237a26f40de79bce379a6f30de59bca37926f20de39bc6378a6f10de19bc237826f00ddf9bbe377a6ef0ddd9bba))) else (if page < 35 then (if page < 34 then 0x387270e0e1b9c36386a70d0e199c32386270c0e179c2e385a70b0e159c2a385270a0e139c26384a7090e119c2238427080e0f9c1e383a7070e0d9c1a38327060e0b9c16382a7050e099c1238227040e079c0e381a7030e059c0a38127020e039c06380a7010e019c0238027000dff9bfe37fa6ff0dfd9bfa else 0x38f271e0e3b9c7638ea71d0e399c7238e271c0e379c6e38da71b0e359c6a38d271a0e339c6638ca7190e319c6238c27180e2f9c5e38ba7170e2d9c5a38b27160e2b9c5638aa7150e299c5238a27140e279c4e389a7130e259c4a38927120e239c46388a7110e219c4238827100e1f9c3e387a70f0e1d9c3a) else (if page < 36 then 0x397272e0e5b9cb6396a72d0e599cb2396272c0e579cae395a72b0e559caa395272a0e539ca6394a7290e519ca239427280e4f9c9e393a7270e4d9c9a39327260e4b9c96392a7250e499c9239227240e479c8e391a7230e459c8a39127220e439c86390a7210e419c8239027200e3f9c7e38fa71f0e3d9c7a else (if page < 37 then 0x39f273e0e7b9cf639ea73d0e799cf239e273c0e779cee39da73b0e759cea39d273a0e739ce639ca7390e719ce239c27380e6f9cde39ba7370e6d9cda39b27360e6b9cd639aa7350e699cd239a27340e679cce399a7330e659cca39927320e639cc6398a7310e619cc239827300e5f9cbe397a72f0e5d9cba else 0x3a7c74f4e9e1d3b3a7474e4e9c1d373a6c74d4e9a1d333a6474c4e981d2f3a5c74b4e961d2b3a5474a4e941d273a4c7494e921d233a447484e8f9d1d3a38746ce8d1d193a30745ce8b1d143a227440e879d0e3a1a7430e859d0a3a127420e839d063a0a7410e819d023a027400e7f9cfe39fa73f0e7d9cfa)))))) else (if page < 57 then (if page < 47 then (if page < 42 then (if page < 40 then (if page < 39 then 0x3afc75f4ebe1d7b3af475e4ebc1d773aec75d4eba1d733ae475c4eb81d6f3adc75b4eb61d6b3ad475a4eb41d673acc7594eb21d633ac47584eb01d5f3abc7574eae1d5b3ab47564eac1d573aac7554eaa1d533aa47544ea81d4f3a9c7534ea61d4b3a947524ea41d473a8c7514ea21d433a847504ea01d3f else 0x3b7c76f4ede1dbb3b7476e4edc1db73b6c76d4eda1db33b6476c4ed81daf3b5c76b4ed61dab3b5476a4ed41da73b4c7694ed21da33b447684ed01d9f3b3c7674ece1d9b3b347664ecc1d973b2c7654eca1d933b247644ec81d8f3b1c7634ec61d8b3b147624ec41d873b0c7614ec21d833b047604ec01d7f) else (if page < 41 then 0x3bfc77f4efe1dfb3bf477e4efc1df73bec77d4efa1df33be477c4ef81def3bdc77b4ef61deb3bd477a4ef41de73bcc7794ef21de33bc47784ef01ddf3bbc7774eee1ddb3bb47764eec1dd73bac7754eea1dd33ba47744ee81dcf3b9c7734ee61dcb3b947724ee41dc73b8c7714ee21dc33b847704ee01dbf else 0x3c7e78f8f1e9e3c3c7678e8f1c9e383c6e78d8f1a9e343c6678c8f189e303c5e78b8f169e2c3c5678a8f149e283c4e7898f129e233c447884f101e1f3c3c7874f0e1e1b3c347864f0c1e173c2c7854f0a1e133c247844f081e0f3c1c7834f061e0b3c147824f041e073c0c7814f021e033c047804f001dff)) else (if page < 44 then (if page < 43 then 0x3d0079fcf3e9e7c3cf679e8f3c9e783cee79d8f3a9e743ce679c8f389e703cde79b8f369e6c3cd679a8f349e683cce7998f329e643cc67988f309e603cbe7978f2e9e5c3cb67968f2c9e583cae7958f2a9e543ca67948f289e503c9e7938f269e4c3c967928f249e483c8e7918f229e443c867908f209e40 else 0x3d807afcf5f1ebd3d787aecf5d1eb93d707adcf5b1eb53d687accf591eb13d607abcf571ead3d587aacf551ea93d507a9cf531ea53d487a8cf511ea13d407a7cf4f1e9d3d387a6cf4d1e993d307a5cf4b1e953d287a4cf491e913d207a3cf471e8d3d187a2cf451e893d107a1cf431e853d087a0cf411e81) else (if page < 45 then 0x3e027c00f7f9efe3dfa7bf0f7d9efa3df27be0f7b9ef63dea7bd0f799ef23de27bc0f779eee3dda7bb0f759eea3dd27ba0f739ee63dca7b90f719ee23dc27b80f6f1edd3db87b6cf6d1ed93db07b5cf6b1ed53da87b4cf691ed13da07b3cf671ecd3d987b2cf651ec93d907b1cf631ec53d887b0cf611ec1 else (if page < 46 then 0x3e887d0cfa11f413e807cfcf9f1f3d3e787ce8f9c9f383e6e7cd8f9a9f343e667cc8f989f2f3e5c7cb4f961f2b3e547ca4f941f273e4c7c94f921f233e447c84f901f1f3e3c7c74f8e1f1b3e347c64f8c1f173e2c7c54f8a1f133e247c44f881f0f3e1c7c34f861f0b3e147c24f841f073e0c7c10f819f02 else 0x3f0e7e18fc29f843f067e04fc01f7f3efc7df4fbd1f793ef07ddcfbb1f753ee87dccfb91f713ee07dbcfb71f6d3ed87dacfb51f693ed07d9cfb31f653ec87d8cfb11f613ec07d7cfaf1f5d3eb87d6cfad1f593eb07d5cfab1f553ea87d4cfa91f513ea07d3cfa71f4d3e987d2cfa51f493e907d1cfa31f45)))) else (if page < 52 then (if page < 49 then (if page < 48 then 0x3f927f20fe39fc63f8a7f10fe19fc23f827f00fdf9fbe3f787eecfdd1fb93f707edcfdb1fb53f687eccfd91fb13f607ebcfd71fad3f587eacfd51fa93f507e9cfd31fa53f487e8cfd11fa13f407e7cfcf1f9d3f387e68fcc9f983f2e7e58fca9f943f267e48fc89f903f1e7e38fc69f8c3f167e28fc49f88 else 0x40128021003a006400a8011001a00240028000fff9ffe3ffa7ff0ffd9ffa3ff27fe0ffb9ff63fea7fd0ff99ff23fe27fc0ff79fee3fda7fb0ff59fea3fd27fa0ff39fe63fca7f90ff19fe23fc27f80fef9fde3fba7f70fed9fda3fb27f60feb9fd63faa7f50fe99fd23fa27f40fe79fce3f9a7f30fe59fca) else (if page < 50 then 0x40968129024a048408e8119022a04440868109020a040407e80f901ea03c407680e901ca038406e80d901aa034406680c9018a030405e80b9016a02c405680a9014a028404e8099012a02440468089010a020403e807900e201b4034806500c2017402c805500a201340248045008200f401c8035006200b else (if page < 51 then 0x4118822d04520894110821d042a08441068209040a08040fe81f903ea07c40f681e903ca07840ee81d903aa07440e681c9038a07040de81b9036a06c40d681a9034a06840ce8199032a06440c68189030a06040be817902ea05c40b6816902ca05840ae815902aa05440a68149028a050409e8139026a04c else 0x4198832d06520c94190831d06320c54188830d06120c1418082fd05f20bd417882ed05d20b9417082dd05b20b5416882cd05920b1416082bd05720ad415882ad05520a94150829d05320a54148828d05120a14140827d04f209d4138826d04d20994130825d04b20954128824d04920914120823d047208d))) else (if page < 54 then (if page < 53 then 0x4218842d08521094210841d08321054208840d0812101420083fd07f20fd41f883ed07d20f941f083dd07b20f541e883cd07920f141e083bd07720ed41d883ad07520e941d0839d07320e541c8838d07120e141c0837d06f20dd41b8836d06d20d941b0835d06b20d541a8834d06920d141a0833d06720cd else 0x4298852d0a521494290851d0a321454288850d0a12141428084fd09f213d427884ed09d2139427084dd09b2135426884cd0992131426084bd097212d425884ad09521294250849d09321254248848d09121214240847d08f211d4238846d08d21194230845d08b21154228844d08921114220843d087210d) else (if page < 55 then 0x431a86310c5a18a431286210c3a1854308860d0c12181430085fd0bf217d42f885ed0bd217942f085dd0bb217542e885cd0b9217142e085bd0b7216d42d885ad0b5216942d0859d0b3216542c8858d0b1216142c0857d0af215d42b8856d0ad215942b0855d0ab215542a8854d0a9215142a0853d0a7214d else (if page < 56 then 0x439a87310e5a1ca439287210e3a1c6438a87110e1a1c2438287010dfa1be437a86f10dda1ba437286e10dba1b6436a86d10d9a1b2436286c10d7a1ae435a86b10d5a1aa435286a10d3a1a6434a86910d1a1a2434286810cfa19e433a86710cda19a433286610cba196432a86510c9a192432286410c7a18e else 0x441c8835106220b441488251042207440c88151022203440488050ffa1fe43fa87f10fda1fa43f287e10fba1f643ea87d10f9a1f243e287c10f7a1ee43da87b10f5a1ea43d287a10f3a1e643ca87910f1a1e243c287810efa1de43ba87710eda1da43b287610eba1d643aa87510e9a1d243a287410e7a1ce))))) else (if page < 66 then (if page < 61 then (if page < 59 then (if page < 58 then 0x449e8939126a24c44968929124a248448e8919122a24444868909120a240447e88f911ea23c447688e911ca238446e88d911aa234446688c9118a230445e88b9116a22c445688a91142227444c8895112222344448885110221f443c887510e221b4434886510c2217442c885510a221344248845108220f else 0x45208a3d147228d45188a2d145228945108a1d143228545088a0d1412281450089fd13f227d44f889ed13d227944f089dd13b227544e889cd138a27044de89b9136a26c44d689a9134a26844ce8999132a26444c68989130a26044be897912ea25c44b6896912ca25844ae895912aa25444a68949128a250) else (if page < 60 then 0x45a08b3d16722cd45988b2d16522c945908b1d16322c545888b0d16122c145808afd15f22bd45788aed15d22b945708add15b22b545688acd15922b145608abd15722ad45588aad15522a945508a9d15322a545488a8d15122a145408a7d14f229d45388a6d14d229945308a5d14b229545288a4d1492291 else 0x46228c41187a30e461a8c31185a30a46128c21183a306460a8c11181a30246028c0117fa2fe45fa8bf117da2fa45f28be117ba2f645ea8bd1179a2f245e28bc1177a2ed45d88bad17522e945d08b9d17322e545c88b8d17122e145c08b7d16f22dd45b88b6d16d22d945b08b5d16b22d545a88b4d16922d1)) else (if page < 63 then (if page < 62 then 0x46aa8d511a9a35246a28d411a7a34e469a8d2d1a5234946908d1d1a3234546888d0d1a1234146808cfd19f233d46788ced19d233946708cdd19b233546688ccd199233146608cbd197232d46568ca51942327464c8c95192232346448c8518fa31e463a8c7118da31a46328c6118ba316462a8c51189a312 else 0x472c8e551ca239347248e451c8238f471c8e351c6238b47148e251c42387470c8e151c2238347048e051c0237f46fc8df51be237b46f48de51bc237746ec8dd51ba237346e48dc51b8236f46dc8db51b6236b46d48da51b4236746cc8d951b2236346c48d851b0235f46bc8d751ae235b46b48d651aba356) else (if page < 64 then 0x47ae8f591eaa3d447a68f491e8a3d0479e8f391e6a3cc47968f291e4a3c8478e8f191e2a3c447868f091e0a3c0477e8ef91dea3bc47768ee91dca3b8476e8ed91daa3b447668ec91d8a3b0475e8eb91d6a3ac47568ea91d4a3a8474e8e991d2a3a447468e891d0a3a0473e8e791cea39b47348e651cc2397 else (if page < 65 then 0x4830905d20b24154828904d20924114820903d207240d4818902d20524094810901d20324054808900d201240148008ffd1ff23fd47f88fe91fca3f847ee8fd91faa3f447e68fc91f8a3f047de8fb91f6a3ec47d68fa91f4a3e847ce8f991f2a3e447c68f891f0a3e047be8f791eea3dc47b68f691eca3d8 else 0x48b6916922c245748ac915522a245348a49141227a44e489a9131225a44a48929121223a446488a91112212441488090fd21f243d487890ed21d2439487090dd21b2435486890cd2192431486090bd217242d485890ad21524294850909d21324254848908d21124214840907d20f241d4838906d20d2419)))) else (if page < 71 then (if page < 68 then (if page < 67 then 0x4936926924ca498492e925924aa49449269249248a490491e9239246a48c49169229244a488490e9219242a48449069209240a48048fe91f923ea47c48f691e923ca47848ee91d923aa47448e691c9238a47048de91b9236a46c48d691a9234a46848ce9199232a46448c69189230a46048be917922ea45c else 0x49ba937126da4da49b2936126ba4d649aa9351269a4d249a29341267a4ce499a9331265a4ca49929321263a4c6498a9311261a4c24982930125fa4be497a92f125da4ba497292dd25b24b5496892c9258a4b0495e92b9256a4ac495692a9254a4a8494e9299252a4a449469289250a4a0493e927924ea49c) else (if page < 69 then 0x4a3a947128da51a4a32946128ba5164a2a9451289a5124a229441287a50e4a1a9431285a50a4a129421283a5064a0a9411281a5024a02940127fa4fe49fa93f127da4fa49f293e127ba4f649ea93d1279a4f249e293c1277a4ee49da93b1275a4ea49d293a1273a4e649ca9391271a4e249c2938126fa4de else (if page < 70 then 0x4abe95792ae255b4ab495612aba5564aaa95512a9a5524aa295412a7a54e4a9a95312a5a54a4a9295212a3a5464a8a95112a1a5424a82950129fa53e4a7a94f129da53a4a7294e129ba5364a6a94d1299a5324a6294c1297a52e4a5a94b1295a52a4a5294a1293a5264a4a9491291a5224a42948128fa51e else 0x4b3e96792cea59c4b3696692cca5984b2e96592caa5944b2696492c8a5904b1e96392c6a58c4b1696292c4a5884b0e96192c2a5844b0696092c0a5804afe95f92bea57c4af695e92bca5784aee95d92baa5744ae695c92b8a5704ade95b92b6a56c4ad695a92b4a5684ace95992b2a5644ac695892b0a560))) else (if page < 73 then (if page < 72 then 0x4bc0977d2ef25dd4bb8976d2ed25d94bb0975d2eb25d54ba8974d2e925d14ba0973d2e725cd4b98972d2e525c94b90971d2e325c54b8897092e0a5c04b7e96f92dea5bc4b7696e92dca5b84b6e96d92daa5b44b6696c92d8a5b04b5e96b92d6a5ac4b5696a92d4a5a84b4e96992d2a5a44b4696892d0a5a0 else 0x4c40987d30f261d4c38986d30d26194c30985d30b26154c28984d30926114c20983d307260d4c18982d30526094c10981d30326054c08980d30126014c0097fd2ff25fd4bf897ed2fd25f94bf097dd2fb25f54be897cd2f925f14be097bd2f725ed4bd897ad2f525e94bd0979d2f325e54bc8978d2f125e1) else (if page < 74 then 0x55f6a3c1393a7ef5546ac595d0a94c564aaddd5cba6b451deb29137a29d35342a945641a844594ea241571a9664f16ad054a0acb258b2b4895ee2d465508af6d6612884530ab1e1679ac0c5786b1953afad554c6a98cd31926314c6098bd317262d4c5898ad31526294c50989d31326254c48988d3112621 else (if page < 75 then 0x5004b0c1687aaa257cca6353662aed4e76a801668a8ce5774adb9523ac3b5124ad6944faae959269ec563e2891536eae9d3c2a9d6567eac6d61cacc05a66ab855fc2c2156dea7853de28145740b3e54c8a8ac537a9dc156927d75694a7614ecabb34d48b0c96392c4f588aad453f52d1a5a5eabe164b2aff else 0x5458a86d5342a5c54c0a8254082b585396a7b9617ac7650a4aa1554bab704d64b0ad4bda854)))))))
  (v >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := outDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet) i)
noncomputable def outRhs (i : Nat) : Nat :=
  let r := outRef i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r)
  else if r<9884 then prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet) (r-5054)) else get4 s27 (r-9884)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg1 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg2 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg3 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg4 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg5 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg6 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg7 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg8 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg9 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg10 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg11 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg12 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg13 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg14 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg15 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg16 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg17 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg18 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg19 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg20 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg21 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg22 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg23 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg24 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg25 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg26 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg27 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg28 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg29 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg30 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg31 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg32 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg33 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg34 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg35 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg36 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg37 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg38 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg39 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg40 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg41 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg42 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg43 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg44 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg45 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg46 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg47 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg48 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg49 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg50 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg51 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg52 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg53 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg54 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg55 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg56 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg57 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg58 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg59 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg60 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg61 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg62 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg63 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg65 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg66 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg67 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg68 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg69 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg70 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg71 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg72 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg73 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg74 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg75 : ∀ i : Fin 20, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outEq (i : Nat) (hi : i<4820) : wantedMask i=outRhs i := by
  by_cases he0_38 : i<2432
  · by_cases he0_19 : i<1216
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
      · by_cases he9_14 : i<896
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
            · by_cases he12_13 : i<832
              · have h := outPg12 ⟨i-768,by omega⟩
                rw [show 768+(i-768)=i by omega] at h
                exact h
              · have h := outPg13 ⟨i-832,by omega⟩
                rw [show 832+(i-832)=i by omega] at h
                exact h
        · by_cases he14_16 : i<1024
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
    · by_cases he19_28 : i<1792
      · by_cases he19_23 : i<1472
        · by_cases he19_21 : i<1344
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
            · have h := outPg22 ⟨i-1408,by omega⟩
              rw [show 1408+(i-1408)=i by omega] at h
              exact h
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
      · by_cases he28_33 : i<2112
        · by_cases he28_30 : i<1920
          · by_cases he28_29 : i<1856
            · have h := outPg28 ⟨i-1792,by omega⟩
              rw [show 1792+(i-1792)=i by omega] at h
              exact h
            · have h := outPg29 ⟨i-1856,by omega⟩
              rw [show 1856+(i-1856)=i by omega] at h
              exact h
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
        · by_cases he33_35 : i<2240
          · by_cases he33_34 : i<2176
            · have h := outPg33 ⟨i-2112,by omega⟩
              rw [show 2112+(i-2112)=i by omega] at h
              exact h
            · have h := outPg34 ⟨i-2176,by omega⟩
              rw [show 2176+(i-2176)=i by omega] at h
              exact h
          · by_cases he35_36 : i<2304
            · have h := outPg35 ⟨i-2240,by omega⟩
              rw [show 2240+(i-2240)=i by omega] at h
              exact h
            · by_cases he36_37 : i<2368
              · have h := outPg36 ⟨i-2304,by omega⟩
                rw [show 2304+(i-2304)=i by omega] at h
                exact h
              · have h := outPg37 ⟨i-2368,by omega⟩
                rw [show 2368+(i-2368)=i by omega] at h
                exact h
  · by_cases he38_57 : i<3648
    · by_cases he38_47 : i<3008
      · by_cases he38_42 : i<2688
        · by_cases he38_40 : i<2560
          · by_cases he38_39 : i<2496
            · have h := outPg38 ⟨i-2432,by omega⟩
              rw [show 2432+(i-2432)=i by omega] at h
              exact h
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
        · by_cases he42_44 : i<2816
          · by_cases he42_43 : i<2752
            · have h := outPg42 ⟨i-2688,by omega⟩
              rw [show 2688+(i-2688)=i by omega] at h
              exact h
            · have h := outPg43 ⟨i-2752,by omega⟩
              rw [show 2752+(i-2752)=i by omega] at h
              exact h
          · by_cases he44_45 : i<2880
            · have h := outPg44 ⟨i-2816,by omega⟩
              rw [show 2816+(i-2816)=i by omega] at h
              exact h
            · by_cases he45_46 : i<2944
              · have h := outPg45 ⟨i-2880,by omega⟩
                rw [show 2880+(i-2880)=i by omega] at h
                exact h
              · have h := outPg46 ⟨i-2944,by omega⟩
                rw [show 2944+(i-2944)=i by omega] at h
                exact h
      · by_cases he47_52 : i<3328
        · by_cases he47_49 : i<3136
          · by_cases he47_48 : i<3072
            · have h := outPg47 ⟨i-3008,by omega⟩
              rw [show 3008+(i-3008)=i by omega] at h
              exact h
            · have h := outPg48 ⟨i-3072,by omega⟩
              rw [show 3072+(i-3072)=i by omega] at h
              exact h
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
        · by_cases he52_54 : i<3456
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
    · by_cases he57_66 : i<4224
      · by_cases he57_61 : i<3904
        · by_cases he57_59 : i<3776
          · by_cases he57_58 : i<3712
            · have h := outPg57 ⟨i-3648,by omega⟩
              rw [show 3648+(i-3648)=i by omega] at h
              exact h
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
            · by_cases he64_65 : i<4160
              · have h := outPg64 ⟨i-4096,by omega⟩
                rw [show 4096+(i-4096)=i by omega] at h
                exact h
              · have h := outPg65 ⟨i-4160,by omega⟩
                rw [show 4160+(i-4160)=i by omega] at h
                exact h
      · by_cases he66_71 : i<4544
        · by_cases he66_68 : i<4352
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
        · by_cases he71_73 : i<4672
          · by_cases he71_72 : i<4608
            · have h := outPg71 ⟨i-4544,by omega⟩
              rw [show 4544+(i-4544)=i by omega] at h
              exact h
            · have h := outPg72 ⟨i-4608,by omega⟩
              rw [show 4608+(i-4608)=i by omega] at h
              exact h
          · by_cases he73_74 : i<4736
            · have h := outPg73 ⟨i-4672,by omega⟩
              rw [show 4672+(i-4672)=i by omega] at h
              exact h
            · by_cases he74_75 : i<4800
              · have h := outPg74 ⟨i-4736,by omega⟩
                rw [show 4736+(i-4736)=i by omega] at h
                exact h
              · have h := outPg75 ⟨i-4800,by omega⟩
                rw [show 4800+(i-4800)=i by omega] at h
                exact h

end CollectiveLeaf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1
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
