import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
  let v : Nat := (if page < 18 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x428109042010404040e603740db03680d903600d703540d403480d103400ce03200c603100b202c40af02b80ad02b00a702940a2028409f026809502500930248091024008a0224087021806f0190060017405a015c04c0120045010c03f00f803d00f003b006c01a00640180058014 else 0x7a81e507901e307881e007541c9071c1c607141c206fc1be06ec1ba06e019a066419706581940648191063818d063018b061017205b816b05a4164058415f057815c0568157053414b050c14004f813a04e013504c413004bc12e04b412c049c1260494124047411c046810d043010b) else (if page < 3 then 0xb4c2d20b442d00b3c2ce0af82b60ad42b40acc2ac0aac2aa0aa42a70a882a10a8029f0a7829d0a602970a582950a5029309f0272098025f096c2590960252094024e08e023308c823008a4227088421c086c211083820408081ff07f01fb07e41f607d41f307c81f007b81ed07b01eb else 0x11604561150452113c44c1128445110c44010f843910d843410bc42b103040b102840910203fc0fec3fa0fe43f80fdc3f60fd43f40fc43f00f7c3de0f643d60f543d00f2c3c80f043c00efc3b80ec43aa0ea438a0e243880e1c3860d083400cf833d0cdc3060b842db0b5c2d60b542d4)) else (if page < 6 then (if page < 5 then 0x14e053714bc52d14b052a14a0520147451b145c515144850f143850d143050b14285091420507141850213b84ed13b04ea13a44e8139c4e4138c4e113704cb12f44bc12ec4b812d84b512d04b312c84b012b4494120c47e11f447c11ec47911e047511cc472119845d117045b1168459 else 0x18b862918a06271898625183460017f45fa17e45f717d05f317c85f117b85ec17a85e717785d117285c817085bb16d85b516d05b316c85b116b85ad16ac5aa16a45a8169859316445901614581160057815dc57615b456c15ac552154054f1534546150053f14f853d14f053b14e8539) else (if page < 7 then 0x1c147011c006fa1bc06ef1bb86ed1b906dd1b486cd1b306cb1b146be1aec6b91adc6b41ac46a71a986a41a8869f1a686981a586951a506931a486891a186851a1068319f067419bc6671990662197865c196c659195c65519506531948651193464c1928649192063318c863118c062f else (if page < 8 then 0x1f1c7c61f147c41f0c7be1ef07bb1ee07b31ec47ae1eb47ac1e9879e1e587951e507901e287891e107831e087811e0077f1df877d1de47771dd87741da07611d8075f1d787581d5474c1d0c7341ca87281c9c7261c947241c8471f1c7871d1c6c7181c587151c507131c4870a1c24708 else 0x21bc861214084f2128848211c846211483720d883520d082b20a882920a0827209882520908232088821208081f207481b2058815204480d203080b20288071ff87fd1fe87f91fdc7f31fc87f11fc07ef1fb87ed1fb07eb1fa87e61f887d91f607d71f587d51f507d31f307cb1f287c8)))) else (if page < 13 then (if page < 11 then (if page < 10 then 0x25c096f25b896d25b096b25a8966257495c2568959255c9552544950253c94e253493d24e092f24b892d24b092b24a891d23ec8fa23e08f123bc8ee23908e323788db23588d523388cb22f88bd22ec8ab22a489a22648942248891223c88c22248882214884220c88121cc87221c4870 else 0x28eca3828d0a3328c8a3128c0a2f28b8a2b28a8a2928a0a122844a10283ca0e2834a0c2828a0727d49ed27b09e427889e127809df27749dc276c9d9275c9d427409ce27349c227049be26f49bc26e49b626c89b026ac9aa26949a0267c99e267499c266c99a2654994264c97c25cc972) else (if page < 12 then 0x2afcabe2af4abc2adcab52accab12abcaab2a8caa12a7ca9b2a64a932a44a8f2a38a8d2a30a8b2a28a892a20a872a18a852a10a8029fca7e29f4a7629d4a7329c8a7129c0a6f29b0a6b29a8a69299ca662990a632988a612980a5f2978a5c296ca5a2944a4e292ca46290ca4128fca3d else 0x2dd4b6d2dacb672d94b632d78b5c2d64b572d4cb4b2d1cb452cfcb3a2ce4b382cd8b352cc4b302cbcb2d2cb0b2a2ca0b252c8cb162c50b122c44b102c3cb0d2c30b0b2c28b072c18b052c00aff2bf8af92be0af72bd4af42bccaf22bbcaed2ba4ae72b8cae12b74acf2b34ac62b14ac4)) else (if page < 15 then (if page < 14 then 0x3298ca4327cc9d326cc973254c91323cc8d3204c7f31f4c7b31e4c513114c433104c3f30f4c3930c4c2f30b0c2a3098c1c3068c173054c09301cc05300cc012ffcbfb2fccbf12fb4beb2fa4be72f94be12f64bd72f54bd32f44bcf2f34bcb2f1cbbf2ef0bba2e74b812dfcb7d2decb79 else 0x3740dc33704dbe36f0db936dcdb436c8dae36b0da9369cda23644d7d35f0d7a35e4d7835d0d7335c0d6f35b4d683598d5a3560d55354cd503514d443500d3f34f8d3934d8d3434c0d2e34a8d283490d163450d0e3434d093414d0133f8cf933dccea339ccdc3368cd73354cbf32b8cac) else (if page < 16 then 0x3c7cf1c3c68f173c58f153c40f0d3c30f083c1cf043c0cefa3bbceea3b74edb3b60ed63b4cecb3b24ec73b14ec13ad4eb33ac4ead3aa4ea53a84e9d3a24e853a0ce7f39f4e7939dce7139b4e6b395ce4338f4e3638c0e2c38a8e1c3858e123840e0c37d8df4378cde1377cdd83754dd3 else (if page < 17 then 0x4000ffe3fe4ff73fb0fea3f94fe33f88fdb3f4cfd13f10fc13ee8fb73ed8fb33ebcfae3eb0f993e4cf863e10f823dfcf7e3df4f7b3de8f783dd8f733dc4f653d88f5f3d74f5c3d64f583d5cf543d4cf4e3d34f4b3d28f493d10f433d00f3f3cf4f3b3ce0f363cacf293c98f253c90f21 else 0x442110643f90fd43c90f043990e443710db43690d943490cf43350cb43190c5430d0c142f50bc42e90b842d50b342bd0ad42a90a942990a542890a0425d096424d092421d086421508141fd07e41f507a41c906a41a105f417505a40c903040b1024408501f407101a403500a4025001))))) else (if page < 27 then (if page < 22 then (if page < 20 then (if page < 19 then 0x473d1c747151c346e51b846dd1b546bd1a946a11a746991a5468119b4665197465918d462d189462118045f917c45e917545b916c45ad16a458115e457515c4569158454514f453914d452d1494515143450513f44ed13644cd13144bd12d449912544911234485119445d116443510b else 0x4a852a04a692984a592944a4928d4a1d2854a1128149fd27c49dd27549d127049b926a498d262498525f49752584949250493924c490d242490524048e923948e12374891223488921f48752194851211483d20d482120148011fe47f11f647c11ee47b11e147811df47751d8474d1d1) else (if page < 21 then 0x4dc93714da93674d953644d8935c4d593544d253484d1933f4ced3394cc132c4ca93294c8931f4c793164c513094c213074c192ff4bed2fa4be52f84bd92ef4ba52e84b9d2e64b752d94b612d74b552d34b2d2c84b192c44b092c14b012b94ad92b44ac92b14ac12ae4a9d2a44a8d2a2 else 0x51e147751d947551d147351b546b51a94695185460517d45e513544c512d44a5115444510944150ed43a50e543850b5428508941250194055011403500940150013ff4ff53fc4fed3fa4fe53f84fdd3f04ed53b14ebd3ab4ea13a44e7539c4e5d3934e4538a4e1d3824dfd37d4dd1373)) else (if page < 24 then (if page < 23 then 0x5455510543550b542950553e54f353814df53794dd53554d4534d4d253254c853114c252e14b752d94b552cd4b252c54b052bd4ae52b54ac52ad4aa52a14a752994a552914a3528149f52714995259494524d491524148e523548b5229488521d4855211483520948051f547b51e9479 else 0x597165b595164f590d642590163358c561b58415fb57895c756f15bb56ad5a6567d59955f557a55b95685591560557d55e557155b55615555551551553d54c5525546550553c54ed53954d553454c552e54b552c54a15265495524548d522548151f547951d547151a5465518545d516) else (if page < 25 then 0x5ecd7b25ebd7a35e1d7865e157815dc576f5db176a5d997645d857605d7575c5d5d7515d297495d2173a5cc97315ca17185c056f85bc56dd5aed6ba5ae56b85acd6ab5a9d6a65a9569c5a4d68f5a3168b5a216875a196835a0167f59e567559d167059b166b59a1664598d661598165f else (if page < 26 then 0x6555952654194b652194464f992f64a9921647991d6451913644990c642990664098f863dd8f663d18ee63ad8d663298c163018b162b18ab6279899623d88e6231888621d88361e987661c984c6121835608d81e6065818601d8015ff17ee5f897e15f797d55f497d05f297c55ed57b4 else 0x6c15af86bc9af16bb9ae96b99ae36b79add6b49acc6b25ac86b19ac26af5abc6aedab56ac5aaa6a99aa46a8da876a05a7d69f1a7869a5a5d6951a4d6925a3d68e9a3068b1a2b68a9a266895a226885a1567f99f767c99eb67759db66fd9bd66f1990660597765b5967658995e656d958)))) else (if page < 32 then (if page < 29 then (if page < 28 then 0x6f61bd36f49bcd6f15bc46f09bc16efdbbe6ef5bbc6ee1bb76ed1bb26eb5bab6e75b9c6e6db9a6e65b976e4db8e6e19b7e6df5b646d89b606d79b566d41b4c6d25b486d1db456d0db416cfdb3e6cf5b3c6cedb3a6cd9b356cc9b306cbdb2e6cb5b2c6cadb266c91b236c61b166c55b13 else 0x7351cce732dcc872d5cab72a9c9f7261c967251c8c7205c7e71e9c7371c9c7071b1c6a719dc61715dc56714dc527141c4b7105c4070e9c3970d1c2a70a1c277095c247089c21707dc1e7075c19705dc14704dc0f7039c0b7029c09701dc067015c037001bff6ff5bfa6fddbe76f85bdc) else (if page < 30 then 0x7959e4e7935e4a7921e4578d9e3578bde2d7885e137841e097815dff77f9def779dde67795de4777dddd7739dcb7711dc37701dbe76d9db2768dd9c7621d847609d7f75b1d677595d64756dd5a752dd4574d1d2f74b1d297499d247475d177455d0e73edcf973e1cf773b5cec7365cd7 else (if page < 31 then 0x81f207781da04e813204580aa01b806a00d80120017fe9fe37f49fd17efdfb87e55f947e2df897dc9f6f7d99f637d81f5e7d75f5b7d59f537d3df467ca1f267c51f0e7c2df047c09ef47bc9eea7ba1ee17b7deda7a61e977a41e8f7a2de8a7a05e7a79d1e6e79a9e657991e5f7969e58 else 0x8a3628a8a1e2838a0628089fe27e89f627c89a62688996264898625d894624e891224388ee21f886220c881a20187fa1f787b61ec87aa1e987a21c7870e1c287021bd86f21bb868219c866e197864a18b861a17f85ea17785ce165858a14884e612c845610c8426108830a0b582be09f))) else (if page < 34 then (if page < 33 then 0x8c5e3168c563128c3a30b8c2a2ff8bf62fb8bda2f38bc62f08bba2ec8bae2e78b9a2e08b7e2de8b762dc8b6e2d98b5a2d38b4a2d18b3a2cd8b322cb8b262c88b0a2c08afe2be8af62bc8aee2b98ade2b68ad62b48ace2b28ac62b08abe2ae8ab62ac8a962a48a8229d8a6e2998a5a295 else 0x8fca3f08fb63ec8fae3ea8fa63e68f963e48f8e3e18f823dd8f723db8f6a3d88f5a3d58f3e3cc8f2a3c68e8e3a28e7e39b8e6a3968e4e3928e4238d8e263858e063808df237b8de23778dda3738dba36b8daa3698da23648d8234f8d223448cfe3328cba3218c8231f8c7631c8c6a318) else (if page < 35 then 0x91d647491c246c91aa463917e45e9172459915a454914e452913644b91264479112443910a44190fe43e90f643890da43390ba42c90ae42a90a6428909e4229086420907e41e907641b906a413904240c902e40a9022406901240290064008ffe3fd8ff23fb8fe63f88fde3f68fd23f3 else (if page < 36 then 0x93364cb932a4c993224c7931a4c593124c3930a4c193024bf92fa4bc92ee4ba92e24b792da4b492ca4b192be4ae92b64ac92aa4a9929e4a4928e4a292864a0927e49e927649a9266497925a4959252493924648f923648c922e48a92224869216484920a48091fe47d91f247b91ea478 else 0x2542944a4f593764dc936e4da93664d8935e4d693564d4934e4d193424ce))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def rhs (i : Nat) : Nat :=
  let r := refAt i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r) else prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet) (r-5054))

noncomputable def seedValue (i : Nat) : Nat := rhs (if i<2321 then i else 0)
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
theorem inPg0 : ∀ i : Fin 64, refAt (0+i.val)<9539 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg1 : ∀ i : Fin 64, refAt (64+i.val)<9539 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg2 : ∀ i : Fin 64, refAt (128+i.val)<9539 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg3 : ∀ i : Fin 64, refAt (192+i.val)<9539 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg4 : ∀ i : Fin 64, refAt (256+i.val)<9539 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg5 : ∀ i : Fin 64, refAt (320+i.val)<9539 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg6 : ∀ i : Fin 64, refAt (384+i.val)<9539 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg7 : ∀ i : Fin 64, refAt (448+i.val)<9539 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg8 : ∀ i : Fin 64, refAt (512+i.val)<9539 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg9 : ∀ i : Fin 64, refAt (576+i.val)<9539 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg10 : ∀ i : Fin 64, refAt (640+i.val)<9539 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg11 : ∀ i : Fin 64, refAt (704+i.val)<9539 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg12 : ∀ i : Fin 64, refAt (768+i.val)<9539 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg13 : ∀ i : Fin 64, refAt (832+i.val)<9539 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg14 : ∀ i : Fin 64, refAt (896+i.val)<9539 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg15 : ∀ i : Fin 64, refAt (960+i.val)<9539 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg16 : ∀ i : Fin 64, refAt (1024+i.val)<9539 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg17 : ∀ i : Fin 64, refAt (1088+i.val)<9539 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg18 : ∀ i : Fin 64, refAt (1152+i.val)<9539 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg19 : ∀ i : Fin 64, refAt (1216+i.val)<9539 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg20 : ∀ i : Fin 64, refAt (1280+i.val)<9539 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg21 : ∀ i : Fin 64, refAt (1344+i.val)<9539 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg22 : ∀ i : Fin 64, refAt (1408+i.val)<9539 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg23 : ∀ i : Fin 64, refAt (1472+i.val)<9539 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg24 : ∀ i : Fin 64, refAt (1536+i.val)<9539 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg25 : ∀ i : Fin 64, refAt (1600+i.val)<9539 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg26 : ∀ i : Fin 64, refAt (1664+i.val)<9539 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg27 : ∀ i : Fin 64, refAt (1728+i.val)<9539 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg28 : ∀ i : Fin 64, refAt (1792+i.val)<9539 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg29 : ∀ i : Fin 64, refAt (1856+i.val)<9539 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg30 : ∀ i : Fin 64, refAt (1920+i.val)<9539 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg31 : ∀ i : Fin 64, refAt (1984+i.val)<9539 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg32 : ∀ i : Fin 64, refAt (2048+i.val)<9539 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg33 : ∀ i : Fin 64, refAt (2112+i.val)<9539 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg34 : ∀ i : Fin 64, refAt (2176+i.val)<9539 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg35 : ∀ i : Fin 64, refAt (2240+i.val)<9539 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg36 : ∀ i : Fin 17, refAt (2304+i.val)<9539 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inEq (i : Nat) (hi : i<2321) : refAt i<9539 := by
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
    · by_cases he27_32 : i<2048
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
          · by_cases he35_36 : i<2304
            · have h := inPg35 ⟨i-2240,by omega⟩
              rw [show 2240+(i-2240)=i by omega] at h
              exact h
            · have h := inPg36 ⟨i-2304,by omega⟩
              rw [show 2304+(i-2304)=i by omega] at h
              exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedOk (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 4485, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet) j))) (i : Nat) (iok : i<2321) : Sat f (rhs i) := by
  have e := inEq i iok
  unfold rhs
  split
  · exact hr _ (by assumption)
  · exact hi _ (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem seedInit (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 4485, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet) j))) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  split
  · exact seedOk f hr hi _ (by assumption)
  · exact seedOk f hr hi 0 (by decide)

def p0 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 130393611782521113 33428299617861642 194998861787366242 104078256902053310) (.w4 204988187215337042 270433348264987510 45389229508073166 206111428275538146)) (.seq (.w4 326305783215888050 43841069840540726 323628949299471402 326590612710689722) (.w4 280426160982893639 269446377545467194 96758923958225754 206111436865734350))) (.seq (.seq (.w4 267896985411848546 204427118300174726 77479129329737507 100980893864108742) (.w4 45530976263931134 150633856530842890 277607558400378802 15138838567131606)) (.seq (.w4 103940547174532042 205414617217573306 44826262370847054 45249544291294042) (.w4 201331348691813634 46094179762113422 157421119379539226 313252720472561030)))) (.seq (.seq (.seq (.w4 77482994626533845 61860613919541866 88877959470717178 149394817718358070) (.w4 103940890916101922 96759422041527770 60167039398249742 44826262370847054)) (.seq (.w4 45249544291294042 43981794707309826 101411271300416734 7116514144095162) (.w4 213853192875089414 201331348871128118 326732011578264462 268175286238520386))) (.seq (.seq (.w4 46094179762119662 204428217857148186 146834343862669690 147708488940986014) (.w4 9922072565059726 103802425415632974 317717768583580378 24279796063740986)) (.seq (.w4 358370111193394 267057559651552142 326591312501744674 43841069840540726) (.seq (.w4 105629496008320042 270436960246506290 98308088708667086 46094179620947214) (.w4 80012412717958426 32164806110807302 204428217914949634 110524054687125882)))))) (.seq (.seq (.seq (.seq (.w4 204993671888045374 92114071297918470 86906767048378994 246367989237875998) (.w4 45107745924385654 193870694320772834 51446082683708463 201050406491724670)) (.seq (.w4 113930482254554158 114071022150157518 11611192934992902 105629770886220614) (.w4 46382913351525170 44826262370846150 229896080987982154 45249544291294042))) (.seq (.seq (.w4 157421119357388034 142612206449923462 283381463440228894 103516874618116990) (.w4 2332049362723838 114072491017965918 204985472520488146 205694112211342714)) (.seq (.w4 270436960447302538 45530478308431566 44826262370845962 246362367125555530) (.w4 45107745924385654 71350172325602 157421119379545542 145919536352531846)))) (.seq (.seq (.seq (.w4 30475810276580797 30050578382266238 156010991353799666 103940912436549314) (.w4 323635528985286110 86906784228772386 32164806111593758 204428217914949634)) (.seq (.w4 156052631096332666 102396403641289797 105629740894854414 62286249535677234) (.w4 325743206820283662 193870694344497086 57636589628266162 24985248678092638))) (.seq (.seq (.w4 268879553754762078 153056560815872358 75090165266844830 103801360413559666) (.w4 205975569855873930 105626657035589330 324758023136551730 45389229508069070)) (.seq (.w4 44826262339257638 45249544291294042 71350147548418 213853772807740870) (.seq (.w4 201331353165698874 45952196630746590 157421119379543778 102395182554256774) (.w4 51443033210037234 317014416084244414 193870694320773510 9888379586552874))))))) (.seq (.seq (.seq (.seq (.seq (.w4 30047782435094594 33428299577622538 195001503192253282 201046678454607294) (.w4 204988603668432310 205553366133181302 317014415990134486 205414617335663426)) (.seq (.w4 229902871288677266 325742833262466738 104081515651638318 102387452903103934) (.w4 108298414566474634 325882106143379106 103940912436549314 323635528985286110))) (.seq (.seq (.w4 86906784228772386 32164806111593758 204428217914949634 325922779541213562) (.w4 311953303801891909 43279953942878142 325458910114028990 204994096796869322)) (.seq (.w4 324761630952459194 268175286238511206 193870694320773510 103519218700887082) (.w4 67490379696774566 112386024842134210 14003786069903414 193731438509359458)))) (.seq (.seq (.seq (.w4 205414617225959114 45952196613703510 80012412717963654 204427491857728774) (.w4 109989493393789306 200771086402295490 224550057889571714 65657425002437774)) (.seq (.w4 77906895061321534 260015720490010778 88596836705836938 11473573587913718) (.w4 103237203423068490 105629496000717242 78611798184895282 45389229506627078))) (.seq (.seq (.w4 44968438634054950 45952196604658938 206111445455931722 229902871288676754) (.w4 325742833262466738 269836799979228082 112382271047671438 102388526682278966)) (.seq (.w4 205130801480668866 205414617335666378 157421119379547150 113895170345604486) (.seq (.w4 291259039051358678 198096774495667794 196827633187232618 44967171655271942) (.w4 43427455862768890 280988664258035938 260015604309894174 88321417753069606)))))) (.seq (.seq (.seq (.seq (.w4 45531530575415658 317014416085288202 33425164238783154 194992814466466374) (.w4 249741832234142606 32168392394998666 103942484394579670 193592599293002586)) (.seq (.w4 229900590964476850 205271865386799482 2325644279256450 277185629460562202) (.w4 204986129853782534 91270204851687802 283094860176492170 45530048699632450))) (.seq (.seq (.w4 317437812913964298 261708512883838958 26108704895866562 270427326580859946) (.w4 222723387038439118 283240382403909082 96766933960296910 105629775032550670)) (.seq (.w4 352584612782898 213853789865837494 30611376759966590 205553378867618798) (.w4 71290111466638 325880869250080198 193870694344496506 26147900675659442)))) (.seq (.seq (.seq (.w4 113647993694003817 283240377944836406 249741832234142158 103237203357008778) (.w4 205694112211342714 323635528985283466 96766934072630790 45389229494044938)) (.seq (.w4 32159437363025634 204428217914949634 105351950916325754 26151933537754254) (.w4 283800630729843697 105629740829706882 157421119379546930 145987114441708934))) (.seq (.seq (.w4 114216458294207486 284085773750441602 317014415989479106 324758023136551918) (.w4 45389229506627306 193870694320772834 234436059043800106 213856757701222769)) (.seq (.w4 26113957601025094 324761428892128734 86906784228772586 103238466091681054) (.seq (.w4 206111428275538146 268175286238511962 193870694320773510 26149837818235826) (.w4 202739986464448389 264476250 0 0))))))))
def a0 : List (Nat × Nat) := [(1992,12857061558877337160381372363293618455847020739368664370110498),(2314,4178683982735233909992471812186146),(2315,41874860551207585230240302182682927138),(1827,280426735096357151104624142878162672689180),(781,129187475946197870698821886730744373754798856805476675489110442010),(185,280426735096384395456968832704729856622620),(2017,15130340147074436100309941479032068953184614181252647135767961177462636588)]
noncomputable def s1 := ReplayFast.carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s0,ReplayFast.get4 s0 0) p0).1 a0 = true := by
  simp only [s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : ReplayFast.Good4 f s0) : ReplayFast.Good4 f s1 := ReplayFast.splice4 h ok0

def p1 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 283658643575086649 324191929108598386 108297568457925226 204992000866586274) (.w4 323635528985286110 62286249425575430 45389229501516478 206111454046128550)) (.seq (.w4 229902871288676454 325742833262466738 114181137858235314 65235182472602274) (.w4 20625715267438386 639844917510834 29346942450860042 267057559651681082))) (.seq (.seq (.w4 7116806209735838 325880869309317442 323635528985286338 96766934072630790) (.w4 3595095974937870 229902871288677266 325742833262466738 75085574098297903)) (.seq (.w4 102387130655379414 11620723592995518 114072508314091586 323629078128957122) (.w4 78611798074793478 3595095974937870 204428217914949634 43849668505047418)))) (.seq (.seq (.seq (.w4 317021137557718242 104217181756099755 235386573966351806 213852978200775550) (.w4 114211759834990526 101542452193856678 205834849615550146 78611763622126010)) (.seq (.w4 206111436865735358 229902871288677414 325742833262466738 43559594864085914) (.w4 114069974432687150 316593336332035086 102387130655510582 2332049361544190))) (.seq (.seq (.w4 201331353251810478 105629496008316862 324758023136551918 63685614045562110) (.w4 98307620299672254 246362375715752358 3590182532221154 268175286238511962)) (.seq (.w4 317012521853589894 205557046837053750 45531118259473290 157421119357388042) (.seq (.w4 101264104038798726 1627939988409510 254674176879038518 193449933470376306) (.w4 205414617335663546 3591290681762830 43846743701520386 104500117282292950)))))) (.seq (.seq (.seq (.seq (.w4 325740088823194670 206111436865734974 103236864172693170 11332671822335146) (.w4 246510671510470986 248478171140132474 204988187012179006 45952196630746590)) (.seq (.w4 268175286211909346 193870694320773510 110557519921319599 94652337039023878) (.w4 104081899029072226 313361950041382334 114071211368582830 32168457094497494))) (.seq (.seq (.w4 246369157426249830 196965265502706054 324761630952459194 45389229508070078) (.w4 80010664479754662 204427491857728774 75900875910091130 284785174625327134)) (.seq (.w4 297310072606492010 156996587564500814 105484068265198350 105632755878138234) (.w4 203023703324304178 46939021310105230 238307672602379862 152067309427556994)))) (.seq (.seq (.seq (.w4 146305997339693322 224267457654098782 285212008655035126 103238908724715630) (.w4 44826262345419498 100563143994185302 46942594746746454 206111436865734026)) (.seq (.w4 82407715896104626 48772070435887903 157277224937396562 43278102786281838) (.w4 217657516057107230 103937785552635478 270436960447302586 49893838663653070))) (.seq (.seq (.w4 46374387582437490 44826262370847054 45952196613703306 193870694320772834) (.w4 100564969355417330 253933068604344614 260866574973605386 11338565608867022)) (.seq (.w4 49901316194503494 45389229508069922 193870694320772834 224834165850282743) (.seq (.w4 10776354479344122 31885285329272842 7115444402062226 30617037440487106) (.w4 205553361756030158 317014415990134486 205414617335663426 45531362845460874))))))) (.seq (.seq (.seq (.seq (.seq (.w4 157421119357388042 82407874855638406 268183318024887030 25411321294857230) (.w4 228630783703322890 30048426670621538 105626657035589330 205412280823912774)) (.seq (.w4 9922003676470743 228636199630340922 156996724940416034 227642889592184278) (.w4 103092480366813362 260863989422430574 105630939152586266 270436960246506290))) (.seq (.seq (.w4 45531577820059342 157421119357388042 268183317984777606 65514711771683615) (.w4 51863510618806218 157283783505156434 104498923027104982 196965286882777886)) (.seq (.w4 49901350554241978 83810559484955370 44826262370847154 193870694320772834) (.w4 263255671943010034 244293279549688618 11338565546353173 45389229717916486)))) (.seq (.seq (.seq (.w4 193870694320772834 294213014369376643 103661559007871882 88601325092018542) (.w4 103940912436548990 72557122433518114 73401611902721542 216675037835237394)) (.seq (.w4 206111436865735358 203019743416620722 244257944966335410 323626788930919878) (.w4 267472419311617475 146301302808846518 193731060496928438 73257004648699590))) (.seq (.seq (.w4 205414617101834566 216808340850811886 96763635641682874 204427491857990926) (.w4 105348205704843642 268182738221995666 76633058345853966 201193879930079358)) (.seq (.w4 229720349213920042 216671979768448214 317014416120810418 98308088452686862) (.seq (.w4 204427491857990926 203301497600151930 228037370746969402 212591816711021086) (.w4 73114566219733298 132931035315767770 11620611769050110 114916950424617026)))))) (.seq (.seq (.seq (.seq (.w4 103232268439586002 317014416076770186 324758023136551918 45389229501515498) (.w4 94085568680756842 204427491857466622 203160760111796602 244258095346030230)) (.seq (.w4 18648406771275407 114634088271645758 43699456424484990 108024008881015282) (.w4 301111363281947762 270427438220255854 66782723568899790 203442234949698814))) (.seq (.seq (.w4 229058661176515358 292102927176639470 231163195269258486 45531577762780814) (.w4 157421119357388042 317014416195786118 40181584980843974 268880189157741906)) (.seq (.w4 153474246296937066 89580302558235830 228636199783173014 30048426670621538) (.w4 103940912436549342 205412280823909306 320534106371888726 156999216014625266)))) (.seq (.seq (.seq (.w4 3589787566017730 275218367128338434 292107647236769858 105629685038913962) (.w4 205414617335669554 45531577602614286 157421119357388042 268183317984777606)) (.seq (.w4 42433333254658846 275212998174646442 231872015222901634 205694112211339734) (.w4 310121611943545738 72552415284632350 105629680599111698 45531530462307122))) (.seq (.seq (.w4 157421119357388042 193874143291577998 30618588022642382 2332061153338350) (.w4 193874143095754814 76497818308286158 114496894129610862 216808340705059438)) (.seq (.w4 317014416082537394 91271214290904046 204427491857990926 203019966788866426) (.seq (.w4 244258095346030226 294494489319478927 292631917703273366 73396835984941942) (.w4 114915597467850770 74382045627223222 231170239041571698 272080118))))))))
def a1 : List (Nat × Nat) := [(2140,62265435742876077767532575),(1905,510093259611234591109806628898),(912,62669527955147323926150479252761564696033366997283108335278136006464860859522544009027608),(368,381663847935604816844800952748181758544641817717063806),(1735,507604382989802659338047266850),(1443,507604382989663046650087153698),(813,18943791092402696632816848327300726795),(2075,519507337902119002899291603981709155076464123659401016615105177965087350179227239382004097028)]
noncomputable def s2 := ReplayFast.carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s1,ReplayFast.get4 s1 0) p1).1 a1 = true := by
  simp only [s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : ReplayFast.Good4 f s1) : ReplayFast.Good4 f s2 := ReplayFast.splice4 h ok1

def p2 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 203155902363803757 201190435283606302 96760023528709434 204427491857990926) (.w4 323635528985284986 324758023065247238 311247331631734215 97890441684129718)) (.seq (.w4 83530617843550598 91130300448572670 83568800175033206 95668831064105785) (.w4 80438636526765585 100281497222449182 309984001370557694 267193774787863450))) (.seq (.seq (.w4 106749455795299326 43280580940597918 103939439167475154 323628949292256186) (.w4 324758023065247238 124066179991934486 116990587523112390 196261526340969346)) (.seq (.w4 57077810315761106 28929797240358198 10626661771051914 27522358747922434) (.w4 205553361838080074 7110337782683350 67346621828006758 9922304410189978)))) (.seq (.seq (.seq (.w4 209212278839905090 270146580697159478 211129881789354 205553361667686718) (.w4 115588907672082134 249457355077650010 74522761393802646 100418133120977778)) (.seq (.w4 79166372710385530 209212652553439794 100560030144206946 82692360454735770) (.w4 204987839080240662 268038234053746574 317014416083714918 65797479673697822))) (.seq (.seq (.w4 117023438738884298 262265690432544734 124064900091414830 268185194881157446) (.w4 193874143290529474 25130657945327310 325464480829082954 15279004705686418)) (.seq (.w4 103092501697855562 246367289348527922 123077710304970974 68472591568538270) (.seq (.w4 311249985933872382 86485370665372398 297731537490347522 103233471063203102) (.w4 105629495914205562 270436960246506290 196549813316556166 199360731964708374)))))) (.seq (.seq (.seq (.seq (.w4 268179070152542678 283662722733151938 157418031158725158 31322248439502214) (.w4 240172095435514762 65233915396949514 2322523194592586 124062645325597658)) (.seq (.w4 317014415990134466 205412280823915502 124103464602772494 274515937927039229) (.w4 51727398749144422 246367289187574414 94367494646728138 45249552861038786))) (.seq (.seq (.w4 69736823534847230 239888481352222758 54396703599429122 11479135578688726) (.w4 193446828197478722 303785040628879738 196405236118915906 295942009375102494)) (.seq (.w4 119699289016442345 204987276438871662 26669833691403650 205412280823906526) (.seq (.w4 69737549564386927 123083298213004666 313924474799201946 78885559162836730) (.w4 46656004295690474 54396703591826718 46937694044102622 157418031274858162))))) (.seq (.seq (.seq (.w4 196542997295076742 48381580559455766 270014803521635217 120826786625166826) (.w4 270433339554858810 32132912906704262 269450161654136834 274127711629417990)) (.seq (.w4 45538428078722473 9924078231683830 101410631298516858 94406046384197078) (.w4 229615615371183793 115617592631167130 10347819613882298 205271882640857506))) (.seq (.seq (.w4 118468901211281102 98167290830462225 103091024207220138 13722465617906982) (.w4 15411826569707530 267057559651681082 209068418824078178 201049886778922802)) (.seq (.w4 196686638181324466 193874142995746262 73256983275050702 94405926189469002) (.seq (.w4 325456461912933273 205271539038229926 94367198325539931 39198566839819886) (.w4 295904372505644286 43843526562221518 324755540434163394 268185160633617338))))))) (.seq (.seq (.seq (.seq (.seq (.w4 45249286756141691 97320739940797866 8658523101397230 1760260134085642) (.w4 196686637996776954 270427300811443666 209071915022095750 117024417812781154)) (.seq (.w4 43562055952042070 78611732495570626 45530473764947658 261879362432468230) (.w4 67384328421574521 57915342694458321 97884304024995558 67346055807044326))) (.seq (.seq (.w4 302237512206458130 120825425228401994 196971385830574714 7113327166297554) (.w4 313921236461886982 104082075129943858 124624521368896602 124483650743378138)) (.seq (.w4 124061425468507358 323635528985289742 311243924481875398 63825849061149422) (.w4 2607330833930158 208931181725289254 313916164021885026 103943665364176126)))) (.seq (.seq (.seq (.w4 270436960246500282 198942350618596742 124342908960183838 124061425393665250) (.w4 124666414561829682 81559919347304701 240170184106640662 193446828181882174)) (.seq (.w4 267298220683499218 117032784610263930 11620736357960002 124486111743246402) (.w4 204987937900528862 270436960447302538 124103464608798086 91276011660839445))) (.seq (.seq (.w4 266455049862317450 284784625045801826 79026425446334634 33709044380532754) (.w4 91837793196639158 250867298399622566 79589495913909134 2604483316614414)) (.seq (.w4 69744859560349050 125469478809707098 43421331345575138 193731391259346126) (.seq (.w4 103939439262504646 317014416076775866 205412280823909186 100565119675343886) (.w4 11332466747050278 238306079257592134 123219388463383170 68752472890089686)))))) (.seq (.seq (.seq (.seq (.w4 54256717897729678 284647714191772074 196968031417341618 206679085654152654) (.w4 98025306706775338 72411609066047470 218779571826657942 33425164238782958)) (.seq (.w4 22591543190952634 43699443369707454 261001488346058062 64670862382664922) (.w4 193731408436332366 193874143284369098 196545892122564302 101545884111803862))) (.seq (.seq (.w4 238376446928027974 18229179100371361 103091861635538614 215683832341529526) (.w4 46235046097656506 51728682846718442 52286405802663834 198230880620709134)) (.seq (.w4 116180130512834034 204990390346652922 196966919065376130 193874143284366266) (.seq (.w4 198938429424604878 124062610938336718 76219226232392518 22555629788529974) (.w4 115763793385292306 198238568731314298 233696242282207006 54257087089154878))))) (.seq (.seq (.seq (.w4 45531212518589834 196968353658377818 206679085654021578 76386704253193002) (.w4 230883373887589665 321658671500697842 46796750546607202 45249518475741382)) (.seq (.w4 46944282540444210 194992810171367942 115516205781289870 118575094208076193) (.w4 50039309123520522 78744005609457154 296713420862589110 77620485167713138))) (.seq (.seq (.w4 69739035665303706 352400026701018 205268803076162486 44404024155936130) (.w4 194999136688996362 204984604979694478 270430307438892418 105063049951909254)) (.seq (.w4 104082719287838843 45532226322760114 198235334501795906 115203076787865534) (.seq (.w4 204423531967876430 196968379343509186 205412280823909306 92502045358754086) (.w4 2073493178250 0 0 0))))))))
def a2 : List (Nat × Nat) := [(1905,61963425657917851367448610),(679,5530933300753352536346722186483090196622344265),(2039,124528694396152139048239249),(1904,2576148299311863772520273747877899),(1919,86744633851899294863589405),(486,1361811423358668165767935426633),(1947,155187536628962886282490024485139670867982),(278,282282369070283622116426506269),(881,62267243604869441720492066),(884,745941488475207314270025774267336420851824),(541,343038690609807356430889268176089048694817),(160,7040620500808415569627791066280824848704071919282709805483555532426264590),(1693,23020936855291406182216465048123311589477799174158),(569,190088385868444136339708802248623802251584253037125646),(542,2127900034056375678832606494885529238407094615528216804010061804979337697025732759367017956573198),(482,1242968877614219811332850106559)]
noncomputable def s3 := ReplayFast.carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s2,ReplayFast.get4 s2 0) p2).1 a2 = true := by
  simp only [s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : ReplayFast.Good4 f s2) : ReplayFast.Good4 f s3 := ReplayFast.splice4 h ok2

def p3 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 72417793680940749 233697427843782430 98306516490853182 86766184187497122) (.w4 284647714191772058 199360731966805470 67943537300543218 102953241590571249)) (.seq (.w4 54115976114412642 91130326218377418 105624818714353230 18654392775052174) (.w4 255656856815209778 91833627144553878 123500962218319438 193874143087493542))) (.seq (.seq (.w4 46936302500910798 194992810171367942 123538242617543566 123500816122056021) (.w4 76352159851420346 205271538979641010 324761428892131770 101545883938790854)) (.seq (.w4 76219226232389954 61821272928230006 212023725702061186 91411406281055194) (.w4 62418852128819434 54255699815761166 73122945693976078 204423647891098454)))) (.seq (.seq (.seq (.w4 196971385820746106 198942350722534330 11473204235410886 80192457561285614) (.w4 204429167140867453 198232550244453162 54261360589868398 82407797536654730)) (.seq (.w4 14997597448930614 255652789462044006 79025635379979190 324049447843857922) (.w4 272963049547041330 82408068117372422 324085998038746422 256814436326378869))) (.seq (.seq (.w4 234125142205861081 78885314371192990 47927756998640926 46938467262335062) (.w4 46241355522672411 324050195142610234 120967575758118018 52285766042978074)) (.seq (.w4 76352520574141738 157421119387404518 196971385736992134 324754849199098810) (.seq (.w4 124068280228320714 323626204523465542 120935961513887862 227187937696483118) (.w4 80151951793654218 45530366601923070 100416277469530330 157421119209151094)))))) (.seq (.seq (.seq (.seq (.w4 105629496100326282 193874143083569970 100565119792518862 11332466747050278) (.w4 238376446928027974 87330439945331345 252420169388983750 95774860902335750)) (.seq (.w4 86485585380051490 284647714191772054 206679085654415026 117166692863772966) (.w4 15273159531471507 79027658200778906 79167983333345346 272963049547700210))) (.seq (.seq (.w4 117447562478816142 117728242657855986 238342525084044486 101542443603921014) (.w4 323635528985289146 324758023065247238 76248320406920646 73532017542025)) (.seq (.w4 27517995326186074 205694112071353190 268185194993355658 323625934000950726) (.seq (.w4 238380389587164678 45530924733110269 196968353658372738 22626676024874442) (.w4 33707601271784353 104083548290614114 30047906999239298 261001488345007322))))) (.seq (.seq (.seq (.w4 193727160678942534 103940912436549322 76213136207848242 323625934232421974) (.w4 238345205215075846 31877060470282871 267899759789933502 124483698137303950)) (.seq (.w4 204430644418254338 205694112222221698 317014416076770186 124062610938340334) (.w4 22633461943305526 123218817125916121 46376144249103286 54255674031413746))) (.seq (.seq (.w4 86352334046430602 284647714338964750 303788133005203122 270436960250435038) (.w4 199360731972834694 57072837618505458 43702801945797646 76956405839504178)) (.seq (.w4 33707601271784353 193733328372958050 103940912436549322 76920310987923023) (.seq (.w4 125046175633443726 324761630952456834 237882230179569094 1760264429044186) (.w4 2604113857682938 125048834075594026 65796762289506534 76954490443603462))))))) (.seq (.seq (.seq (.seq (.seq (.w4 124454398680704025 76387786552052186 120401138185479193 51547539323161874) (.w4 93386631458687798 48769205714356834 273812267760687734 311384426985750730)) (.seq (.w4 157418031155054810 193874143087501754 100562929239529166 95774646158559526) (.w4 204429888449874666 86343821396477222 324752443793806938 8939998089250010))) (.seq (.seq (.w4 30477815956439050 76219024386237430 196965901159437978 199219998779315586) (.w4 211706698253409734 82404507707447058 116716065992542474 115055716669784210)) (.seq (.w4 1769141274643722 27092123284310627 120122961828056386 273812057129028194) (.w4 57219291705838066 8936974398064762 28780827106148658 103794827771183930)))) (.seq (.seq (.seq (.w4 30048774767970670 196824549478434010 324754849199098810 203577466319214110) (.w4 199360916645549810 98308058420813254 196965901232047374 270436960154490546)) (.seq (.w4 268564914021799302 31314393979093762 183597239904441458 181767678323921642) (.w4 179938121038238466 178390043024626466 176701236112462662 175434620190660262))) (.seq (.seq (.w4 203863627197125502 173464376956359586 172197791099458514 171071938436207614) (.w4 170086836146345014 168679508506121322 167553647252935822 166146298138006694)) (.seq (.w4 164598211534460098 163190862419399898 162205717179602174 161362761127368118) (.seq (.w4 161074100529857098 492591947256902 29063187046797778 183454522413482814) (.w4 325456788442652070 158823237050241454 1764323349561346 120267981489774074)))))) (.seq (.seq (.seq (.seq (.w4 320535687965250850 190913136953595178 268040381436595702 191336204059476170) (.w4 158547057823123830 203722327052325266 303785040594932102 186271973749101582)) (.seq (.w4 164314112474024890 199219917166814222 189790763147269162 205549616613102782) (.w4 61293961486076022 83815413020689678 102251929321276670 270427554475081802))) (.seq (.seq (.w4 206679214511297926 205271538972167622 268846389056968226 121812056439456502) (.w4 270427301074246782 10318971578815878 10382484315373714 92396272151365505)) (.seq (.w4 57213321636679066 10769271976567858 29062293493186806 260998602264092130) (.seq (.w4 43286662543117790 125048834004681558 303787776344918390 270430178693942202) (.w4 196686633794737542 45530976293164574 79166935481786266 203579124293110186))))) (.seq (.seq (.seq (.w4 193731163643385586 268175973588997834 231973167159518222 82404541978056174) (.w4 121360849784867094 217379000169727182 199219985801612170 352115681233290)) (.seq (.w4 119135170810153570 30476866990312690 270428001151945606 256676074105542022) (.w4 63122264673820565 121388375116161982 245241131694496894 105485481521914774))) (.seq (.seq (.w4 105632755793732658 196686633697878834 76211864741418526 91270758781224330) (.w4 87333850229572878 76919181417317630 196965901159437978 22594450893378946)) (.seq (.w4 85226425778904518 49196486068839475 63122694299256782 75090650641014478) (.seq (.w4 47929079898507782 120964788257235958 76915638292516322 79166235254916750) (.w4 2423 0 0 0))))))))
def a3 : List (Nat × Nat) := [(569,7121240430409767845934),(541,41874840162329999084693176255500271649),(1939,282282369070369211949957513247),(160,41874840162333627005859168160219471906),(546,2810156622414455306964926893358439775456215071),(366,123318403422882320981606548),(1693,3122480041901520462978196397208171737826713628),(664,47190758225688995795033384373853569035),(73,708118326935395293554400239630),(605,6371959654549323304708233659271843262240392786069402438307773967301901882711267988066746054454730897988763196489574169516970983844732944)]
noncomputable def s4 := ReplayFast.carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s3,ReplayFast.get4 s3 0) p3).1 a3 = true := by
  simp only [s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : ReplayFast.Good4 f s3) : ReplayFast.Good4 f s4 := ReplayFast.splice4 h ok3

def p4 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 81841849555159413 86767060356761362 203578166408317354 103237186413729370) (.w4 193870694321558914 317014416076775866 199360732083987438 82404868378664390)) (.seq (.w4 85252422984469958 39203720624016653 76210039366028174 76252718678090546) (.w4 107174876673547561 82262395571347982 11473367428565950 105626656938590538))) (.seq (.seq (.w4 118996692682965635 226949007627980158 73115833475995694 309977992540525902) (.w4 107456905619776510 193874143087501754 45531363071694542 43278111446998938)) (.seq (.w4 29203043883228586 30057338659478950 196968422302360370 199219998779315586) (.w4 124062606695013830 53412211230153011 197671826270658254 260442519939260002)))) (.seq (.seq (.seq (.w4 54257392170504570 61293673747122166 206679145681323286 91270771690251158) (.w4 204427212907939086 249043904409274495 245807848378668546 76493945275226158)) (.seq (.w4 103233458328373746 196261522133819834 54260304160691666 87330611648333586) (.w4 43279416968809034 22589284158212998 91274405229561086 76215588649501966))) (.seq (.seq (.w4 206679214615241742 205271538972167622 323634038718797346 214134371421817419) (.w4 61863736319475858 234681499331398874 102389583010797566 324195459767012686)) (.seq (.w4 106893934432419906 70512631679562 323908259558916914 43699907150159274) (.seq (.w4 105632755889018590 196264696196832774 203579867320489426 78603787960653186) (.w4 44966316925584902 199360959602297238 196970801567042082 268179070145730226)))))) (.seq (.seq (.seq (.seq (.w4 92720495169315854 31886028371067793 121389921288258318 234686408377830274) (.w4 73115833475990846 82261133112577370 22591195233455082 86344104900887806)) (.seq (.w4 204429888594969870 196965286978197202 270436960447302586 199364563083662726) (.w4 76213136150568390 72411617520943747 106611793534585494 65660714860618254))) (.seq (.seq (.w4 105770224898870110 25271434110929754 215683347037359062 352399932983882) (.w4 205268803076162486 270427163431212418 54081209401546118 320536224736414394)) (.seq (.w4 75090031212595230 106189263476164402 107174876655065394 89299269989106682) (.w4 107315562615474634 101542452193856478 317014415990134466 196545892122567662)))) (.seq (.seq (.seq (.w4 36242229091835334 104081323347083274 36280999837237890 241442323174196745) (.w4 309977988245555230 125048533318444030 36248233437102934 194992810171367534)) (.seq (.w4 193444367183579382 323635529078084994 324758023065247238 76213136207844898) (.w4 117726980174807683 205412280823909358 106186651947009031 205412280823914762))) (.seq (.seq (.w4 267050271065309438 30055784154596194 199217701069464370 116434973484326342) (.w4 323907400618681242 268181552746405382 323629640775572906 82263795988866039)) (.seq (.w4 117164030221389283 36249788235189214 104084059252525602 30048774715153998) (.seq (.w4 317014416076773042 324758023065247238 76210039575485894 267305561001233862) (.w4 2331954938971002 310124940567710698 317014364424700546 205412280823915502))))))) (.seq (.seq (.seq (.seq (.seq (.w4 51547432024219078 83810976118415966 79171913375352262 78604208761275646) (.w4 201326366594632106 196968121655435162 206679085653890506 69738129223256358)) (.seq (.w4 267480777220331995 77479554405828642 79165578155335582 33427956046561290) (.w4 194999325837295842 232853350695378366 117728234116024254 205271886861505918))) (.seq (.seq (.w4 101411034872226234 82408068117372422 65795125953104710 323626200327064022) (.w4 204424988152243138 322189878399540678 51587348526472054 105067933339162118)) (.seq (.w4 101964321092207846 94511174382715830 84099336086948750 92256367863858642) (.w4 45811441962125758 91411784015218890 229193733618207282 65797479688899510)))) (.seq (.seq (.seq (.w4 11329717961559238 205271538884873030 196968121747966858 196268304084044730) (.w4 199360654655034834 324754080404671410 215721623832174022 249739010248868121)) (.seq (.w4 32159080907079698 116319536488186714 15411594915160242 193447236234182730) (.w4 103940912436548990 239430574437239618 157418031129500122 46374525072643462))) (.seq (.seq (.w4 206679145680930046 91275796912477730 204427212907939086 259984432522791206) (.w4 67485693779708034 196686633715697582 27373598260758399 239466337712408446)) (.seq (.w4 220613119073651918 268042790875373742 30611728742809802 323628949143620470) (.seq (.w4 105348278719290886 203583359243324202 96758546001368450 105626188776937918) (.w4 86343821391242034 87048552530904718 268181368074737242 91275796912475030)))))) (.seq (.seq (.seq (.seq (.w4 204427212907939086 324753762348108070 59890657164889542 25545355341399714) (.w4 31319711131571718 184301374023472266 180782850912883810 177545785598219258)) (.seq (.w4 175997896562250894 174872022424032422 174168360778536130 172761020226409690) (.w4 171635326476817634 170644249887309850 29211711268519950 267054982741955274))) (.seq (.seq (.w4 168120861993407162 167548244057457898 1767458654978050 303785019085626462) (.w4 181627413292061710 179091522860291782 61292698945525458 103940706166708258)) (.seq (.w4 182609556230444574 231867410888991326 86343821426100694 87048552530904718) (.w4 196824472059713114 206679214334351062 189508794255218050 190916220664485146)))) (.seq (.seq (.seq (.w4 191620492222862650 166145696872862994 163190119390712410 161360463320388110) (.w4 159812307997233634 105632450757333426 246930277821653810 196970801567042082)) (.seq (.w4 158545631859116326 203722327052325266 7112184668426630 76219179005185298) (.w4 323632093028623374 196546171173543430 321480530272918982 317014415921448994))) (.seq (.seq (.w4 124068280231076878 245060074013919702 85788937545648934 1339486572841234) (.w4 90986797001278718 33428316908751390 39203720825995490 80715674978031014)) (.seq (.w4 205271538816846734 270436960246500234 199219985894544774 268177610085828902) (.seq (.w4 65801358033882566 105061880483914766 103653171136890094 94511174362006454) (.w4 92256368082094990 91130309038507278 30224296993036658 0))))))))
def a4 : List (Nat × Nat) := [(1612,2854823457162383670207910559453425901132480624),(257,370269421484983856844281016722885733269535),(888,10060709065789255908412558641832048),(541,623983743225345460112938573858),(1532,4158295105149088223253856669417505),(214,2136244751063630316233168610647451931239372160901828940003402991226581626031474337970039841619999)]
noncomputable def s5 := ReplayFast.carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s4,ReplayFast.get4 s4 0) p4).1 a4 = true := by
  simp only [s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : ReplayFast.Good4 f s4) : ReplayFast.Good4 f s5 := ReplayFast.splice4 h ok4

def p5 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 204423209815835481 196971385831363970 324761630952459194 105345796297397794) (.w4 122477721786321014 103090375635306106 120966965774582050 25128395781865763)) (.seq (.w4 193731060697727742 1759435691464390 267513049676717574 122512818989236509) (.w4 78040683261660378 101403621727870686 62842001088351451 197386451495755598))) (.seq (.seq (.w4 73255299596624634 123223430162615630 124906967011888346 30611728964328958) (.w4 303785040691402786 198935534609435578 193874142995748382 49893838419203790)) (.seq (.w4 95774358429305534 44967042986345742 39198566822775190 76219179005185282) (.w4 323632436700849166 199358438461478366 195139787289501126 294633934225474010)))) (.seq (.seq (.seq (.w4 26669807753829882 80153656893440074 205271538849351494 117165155218686154) (.w4 118612786996780550 101401439841747225 120965333977962643 8937086090287250)) (.seq (.w4 294634818782953778 7110900328235722 71715257341906178 196686878681662734) (.w4 59610930324411858 47923406443447670 47085402253629550 120966987322951714))) (.seq (.seq (.w4 124914027940220202 71707620817175846 86344349702227338 104084059397621006) (.w4 215681122284143706 204424270666998722 317014416076775866 205412280823915502)) (.seq (.w4 199360654655169550 76213136150568390 97045853617559539 54537432490509582) (.seq (.w4 73404360778910166 11620306849302890 323631865470192454 268181282165695502) (.w4 215682526727441862 106468067000361571 4714905864571838 2612689837588582)))))) (.seq (.seq (.seq (.seq (.w4 30188193673969730 56938044384151606 91271321660496318 45531715235284486) (.w4 196968353658381166 270436960447302586 196545892011414918 105348094040675798)) (.seq (.w4 88596759616493554 324753994284337982 76215253492507250 27514480811285958) (.w4 218076017690214474 205553387522950962 205412280823909186 106193601216285995))) (.seq (.seq (.w4 100282940427406118 85786661228714018 44967279034304786 90848829809427718) (.w4 10766458664979754 30470686464606218 267899760015769826 310259604959726058)) (.seq (.w4 193449916263368742 105626657035195778 270436960246506290 198942350618596742) (.w4 215683415937324574 88598035009970786 19076583766591606 79295837048042)))) (.seq (.seq (.seq (.w4 27523166300998922 116601080271275218 205553387526229266 292564322603965958) (.w4 36249672183782829 103934714856934382 118612786996780550 121526892090303369)) (.seq (.w4 231873939265364202 193874143290532658 215688385267177166 88598035009970786) (.w4 9895736836556918 355410701255422 30470686393310110 39198455208673506))) (.seq (.seq (.w4 89305416296502694 284648886877883278 87751303681870214 79166209484327322) (.w4 91833987933209862 204425013892024862 103939439262504322 270436960246502878)) (.seq (.w4 199219985894544774 309699425278827974 106577275985267158 294493316814938730) (.seq (.w4 30189550609432590 100278666921706726 59041474509605010 234686756409646046) (.w4 91269633514218370 86345105833395718 284647714422588686 303786672727594674))))))) (.seq (.seq (.seq (.seq (.seq (.w4 196268102023714270 196686633788708306 105348317443200546 88596759616493554) (.w4 124063907852127158 76211589848828734 270436960154493966 881966356829574)) (.seq (.w4 1346014926670674 45810063279069902 96898003429430674 241021124460355150) (.w4 77197688566385278 193731056344039498 193874143290529482 124068280231073486))) (.seq (.seq (.w4 124907224885693362 324754080173066602 119134355061639315 193874143290532074) (.w4 215683987167975118 241021634487100002 91269642072820406 77200441768086046)) (.seq (.w4 204423789622272626 317014416076772730 82264276976477198 124906846722657734) (.w4 104078536136362131 45531521948131298 125048039480034566 317014416076773042)))) (.seq (.seq (.seq (.w4 309696629442028526 241051945035041238 105943376624291053 263398449592732617) (.w4 105061881570721794 201327612096617438 2606875533970318 105629496100329178)) (.seq (.w4 193874143290532658 206681185895651022 82270513220094898 89582630487132630) (.w4 241015304713604574 80997588046089695 284648886910913422 45531216784591110))) (.seq (.seq (.w4 217794044306195718 77201867610723730 193449916261009878 323635528985286110) (.w4 76213136207848462 33251588775679986 9927943616136338 30610642113072014)) (.seq (.w4 300271396537705326 204424292144062814 105629496008578434 199360731875975986) (.seq (.w4 73256575058906566 2331619935325518 205412280823909342 268177640051516398) (.w4 267298001859840118 117173745436918650 77197774392723574 317014364554601058)))))) (.seq (.seq (.seq (.seq (.w4 205412280823915502 269586431200566726 37513672440088586 34136045759956486) (.w4 284647782911247334 205130801480668850 196968396534388426 14856027928860194)) (.seq (.w4 309734296183315974 26672423463486105 102951682607744710 54256984025143794) (.w4 17768824187587418 295763579162919290 68329629040053554 23434181281777282))) (.seq (.seq (.w4 33425164244419078 104077835886335398 18929645310255714 205271538900737514) (.w4 205412280823910778 206679004049511882 204431030976841662 86204117880507226)) (.seq (.w4 73122945840776718 46093933713655610 306317434817157062 237076045466535726) (.seq (.w4 123639294527611094 68611117113476542 46092908323080190 54396703599559958) (.w4 7957717741804934 196405163104473466 116040187497747926 193874143002952218))))) (.seq (.seq (.seq (.w4 33425164238788302 121395534878938534 205271865506205018 50176619010397570) (.w4 125752487110967962 270433322614722030 272362468270347654 212023403553950334)) (.seq (.w4 45530984902500250 69737089830421790 105766810285187970 7954943104715750) (.w4 196545892003550898 219333351211235 28079317247664790 45529649109080630))) (.seq (.seq (.w4 193590653937850010 205553366143800706 199360654655166170 270427537244755698) (.w4 17775313977546118 295763394479325562 68188891551698154 196405154380318334)) (.seq (.w4 52181544208635350 52145934617617349 194992810171367942 236090312919550462) (.seq (.w4 204424755939180966 196966919065376130 69741732822717906 270427163426884806) (.w4 247312543962830214 51583173845781078 97884518996580358 86738318))))))))
def a5 : List (Nat × Nat) := [(72,2636106362822265063381513441502526535172617150610075238414),(1900,212357300765533563989613021526179633684509),(1572,708130114404925948502384787467),(214,702373048345011353075140432484237773471755),(752,234140191369394241648397952138846658592782),(1532,61963425513801563779964962),(2200,12656071669280316064713533186257405487244239712595172644986914),(166,5172492349403311111277367589478464),(356,348491517068373032489407176972855793557568),(56,7068085932075351242105974745378804148950663354471553008052272438800744464),(1677,12806838600796601909812304216480384722968028680704850686918684),(370,57676873600882921739686811731058446092984088137706543213591004166402852749336),(661,560252786279975013014938782129069950223666752821892048077956108411360007445498749337285410832)]
noncomputable def s6 := ReplayFast.carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s5,ReplayFast.get4 s5 0) p5).1 a5 = true := by
  simp only [s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : ReplayFast.Good4 f s5) : ReplayFast.Good4 f s6 := ReplayFast.splice4 h ok5

def p6 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 44967017041300053 78322811051115798 65093452816910526 82407810321549346) (.w4 295768362744252350 58759978263321086 45811424748308246 322366280224934066)) (.seq (.w4 116602982684493910 82403927675045322 117589755780730054 11329717859852910) (.w4 157421119260000586 105629496100328838 196545892122567662 206681185893160398))) (.seq (.seq (.w4 43559594864086470 53947107741603826 264946437236132578 123641046832842762) (.w4 30472842659307086 196268304039748194 125758409921467858 317017774598325470)) (.seq (.w4 309737938188180934 46656004473685353 23434451880838422 157418031144575930) (.w4 46691403464775046 272961748184014745 314768740799546762 46658147727773050)))) (.seq (.seq (.seq (.w4 46937693983148854 303788107148626214 324761630755591646 43984294363205062) (.w4 215681530237750774 68574585190294322 69174139889452318 103656907751230018)) (.seq (.w4 114498105163449090 196686633700236182 212585862768590914 214133718526531074) (.w4 62278737386996990 284647714191772054 73116215622047198 54402200322016574))) (.seq (.seq (.w4 272962263579690262 75092901210037410 47218851237922594 2332062127032350) (.w4 125471308429462506 323629078128957106 324758023065247238 268181368065299914)) (.seq (.w4 43559594864086470 7996316719847410 283378641532554421 45819791413282542) (.seq (.w4 240169964890562874 2332062127163870 323629078029470702 196264696196832774) (.w4 43845811629397458 310124730205668566 322079982005586750 124068280347853026)))))) (.seq (.seq (.seq (.seq (.w4 30479563131033266 46692902413999594 324192298407234885 193874142991549742) (.w4 44968566404388558 278177410408979682 196965235290474562 310121057990812654)) (.seq (.w4 300554817319799146 43847911781243562 7955454400993266 69174538228176562) (.w4 173319022315113026 175294776054190926 176419701004636986 177827041529762578))) (.seq (.seq (.w4 179656598815052534 181345405727085266 183315696206156462 184723032436576906) (.w4 185848880805122658 186693267081204278 187537657652515346 161501535840178678)) (.seq (.w4 161923400260982002 160795825468936850 34129302642427990 106617694927129142) (.w4 180641447634209738 196967799522792922 205412280823911810 196686633786479166)))) (.seq (.seq (.seq (.w4 189227813193847850 199360444213695758 159989604290204862 1063745313773909) (.w4 119556605886791682 159948226684723818 158404885867729338 179096389031498822)) (.seq (.w4 198094073166895574 83811272460143394 53419383973283110 61292548494533506) (.w4 87047792324446910 201331189804894614 193590701013540762 205694112222221698))) (.seq (.seq (.w4 157843310302531978 196968121561846138 193874143290526530 196686638081185486) (.w4 310116397960730146 322079982005586750 105630814652277774 317017774598593990)) (.seq (.w4 46660715837197766 279437102875313455 100277322349617770 53419383793978194) (.seq (.w4 72130958810352054 3872155764983314 71766829761798 96900726497411082) (.w4 195000433769120686 80715644751776254 240177695824481166 7954255878235074))))))) (.seq (.seq (.seq (.seq (.seq (.w4 205271538979113790 193874143290526650 196545892122564302 43843513886119382) (.w4 310124730205668578 48915011091726563 100562851893939062 277605990740302507)) (.seq (.w4 1759435680719030 193874143025627566 69316938083964622 277607837573253290) (.w4 63128092942339298 64670338405566982 303791770693864826 46693250243565298))) (.seq (.seq (.w4 325455461176384933 78763287708346 26672573963636130 123645483757800846) (.w4 303790250445184998 7111080900892190 2605630033693482 6544986851417727)) (.seq (.w4 294496014029622690 232428775919258222 72693264345271694 196827654751455238) (.w4 2607472683587038 19220417877347554 69598435461366530 28929702594447278)))) (.seq (.seq (.seq (.w4 32158840662327302 294496941742555430 118855190571452494 57213330433705990) (.w4 2604715143274110 196830648248634230 104075589651729902 5137224597210938)) (.seq (.w4 116041806759527150 123647085770115974 90292365465296590 274652912979347542) (.w4 82403223325706042 199223825498442682 43562090240216558 205412280823906506))) (.seq (.seq (.w4 95773804344969402 204429888449874666 83810589588129046 86343821435669050) (.w4 201327633603298958 7955256573758350 310124730205668574 124066403328140270)) (.seq (.w4 267299513635640866 2331954938971002 103938223712701418 205412280823915502) (.seq (.w4 317017774598593990 276447201028285038 496212619887150 294637477394587338) (.w4 245658052689731282 278032962117639226 199360732064455086 1762394739378470)))))) (.seq (.seq (.seq (.seq (.w4 34135109611494918 324473988152100654 324509056551947614 102950252531223953) (.w4 324472025415622354 196686629420598218 6372046875984986 6544450088665214)) (.seq (.w4 70720590160533350 2610358990211126 205694125106334554 319090617151064946) (.w4 225393005528552938 57213334625125714 61860613752424618 73255849155174322))) (.seq (.seq (.w4 217372725204421086 61294098957797226 49894392492001558 45529949783001274) (.w4 39198566900373506 103940873700052466 101404583916413370 205412280823915502)) (.seq (.w4 199360731966809102 43559594864090566 7961132347758578 125647178819636494) (.seq (.w4 260155427012020913 116885647391792866 30472842659307086 196965669289663030) (.w4 196549813426654138 43843513886119382 7961132347758578 91973977047010574))))) (.seq (.seq (.seq (.w4 118012024035543066 24285564225265290 492591959441930 325463591549338426) (.w4 26678741262467986 44975134501834054 201326366594631670 35114473755451290)) (.seq (.w4 7108439565601678 204424322132282606 270436960335501002 196268338339845510) (.w4 268181368065430994 215681543197366002 116499044720124722 93245859615803549))) (.seq (.seq (.w4 96760023368539910 75085423684421818 63832983139688047 78744035674235094) (.w4 100981276123530686 67598205800089390 314900287070078894 196686633710590582)) (.seq (.w4 57218813923659018 52285765841521862 4996393692759310 272961387406360594) (.seq (.w4 104078067818763686 47923406234133450 204424786094917422 193870694321558914) (.w4 33745036389589434 0 0 0))))))))
def a6 : List (Nat × Nat) := [(661,862823206970730133210393326240709971628159438628863635366752744374288),(2203,61963425513793315831824417),(2200,105324797138844879022808866364871422473365277143475127884039323692),(56,61963425707457447268524066),(1706,184317704367719960152247359123444872074024055459730732739629490240),(1972,1739613312191250070564425103639925469279920153),(835,76169890530437677229613090),(892,628935503382626593900495183906),(827,5172522056337070465991882859470882),(2101,811566410650675827905302112507343832998122272807378176272863040624219291352825902),(239,17431765403337346851874104394418409787575507411186240643299579404082210543638173928667506390002294812)]
noncomputable def s7 := ReplayFast.carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s6,ReplayFast.get4 s6 0) p6).1 a6 = true := by
  simp only [s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : ReplayFast.Good4 f s6) : ReplayFast.Good4 f s7 := ReplayFast.splice4 h ok6

def p7 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 196268338179941357 268181286460790226 43981803108898546 7961132347758578) (.w4 33745646199966990 267760332238291417 34129302658548462 120686002002001970)) (.seq (.w4 205412280823909690 75086205317975395 51686649038832978 118152821653570850) (.w4 494327129250410 294642403722071246 1760260148101834 249458003527142758))) (.seq (.seq (.w4 61292548710925766 45531212504696822 39198566900373082 204424755952943306) (.w4 193874143290529246 196545892122564302 268181368065430990 215681543197366002)) (.seq (.w4 117586414475354930 220051774342401522 45538084451059406 206679012721631378) (.w4 272926762425453022 104077836064852866 59048109219744038 49196357205951782)))) (.seq (.seq (.seq (.w4 49893383136544970 47923406234126522 45531212526455642 120691083023549894) (.w4 125609237062419770 103237186242283814 196971385820746106 196549813426654138)) (.seq (.w4 268181368065431062 215681538902398706 125646981463221042 2331937490148781) (.w4 103938227990627334 117768362066648582 323634936183589825 268181552746405382))) (.seq (.seq (.w4 125608451311603142 119134355061640131 205412280823914730 125611801205738950) (.w4 215681530485735650 119179142980115910 16256071145947617 282112007433855158)) (.seq (.w4 107456214151267030 196258481230381486 267299388838450646 2331954938971002) (.seq (.w4 205412280823909258 324614081650926475 107175310410976094 29062302091116782) (.w4 1760260157415606 119144052894796758 71707122849220458 284647714191772054)))))) (.seq (.seq (.seq (.seq (.w4 105905176919739278 270433094871878894 196549813316556166 124066403330364886) (.w4 125611801206785250 215681530485735650 116505130701364678 235533354458090173)) (.seq (.w4 267331673123785978 103940873821818038 43567716716053726 117589725674539486) (.w4 43988649280611342 297589490289547250 270430917140483526 297634479968032134))) (.seq (.seq (.w4 281969930954278493 64248899037890146 272963522170750563 45537264151235198) (.w4 297592977577674338 303785040638709002 324754849002231262 117730497495371206)) (.seq (.w4 43567716613819890 317021069047437298 281267114361588974 273530354768612294) (.seq (.w4 352262497305266 267050275387015182 294493196560966690 102245864779743990) (.w4 106609122029672138 205412280823907418 296465810639064023 311523802778766294))))) (.seq (.seq (.seq (.w4 201333929994029462 320110593492328346 88877959536247898 117590004888833262) (.w4 43981794692235490 124066403345564894 196545973607667234 103940873892863430)) (.seq (.w4 317014416076775866 138952997390977858 82403231844475510 138841777957703542) (.w4 157565292910548674 193872159016686922 129136565095538119 101411034872223426))) (.seq (.seq (.w4 205416275070226814 11337551883474310 43284741915124718 261042767459323806) (.w4 221881998508106513 65802556428589886 317014416076774650 98307457092487354)) (.seq (.w4 94084426199532814 68611323058783486 157561908236191006 204427470643336522) (.seq (.w4 11613941788774778 323626200467702086 325035744252466926 140533419692296307) (.w4 502228994328870 267053603986801358 275920138867772306 310405625257331046))))))) (.seq (.seq (.seq (.seq (.seq (.w4 196822810051287274 45531577568134538 191759636291978506 193870694320772814) (.w4 254952730312673574 76075649880493658 105629496120121070 191759636291986226)) (.seq (.w4 157421119356740622 268175638490453382 229306473505030466 29203842730492426) (.w4 267053608348090906 84662019796963138 224412696467803006 129553035018307878))) (.seq (.seq (.w4 43841057045680042 196827633334559766 81840505483761118 157561908235666702) (.w4 204427470643336522 11332466812064122 46944955994448878 138841777957701926)) (.seq (.w4 45389229492344514 205412216294282978 128886271425451698 284088243160027017) (.w4 325321608680249138 129135405230791122 103237203542612826 101411034872223194)))) (.seq (.seq (.seq (.w4 53131354694689774 80010647299361514 45812605859726598 191759636291978514) (.w4 193870694320772814 303791779372010418 73401345698210563 221065924581198186)) (.seq (.w4 43560823263399525 254953899683422014 243127170157316450 221032174893471906) (.w4 105345942370195182 196968121747973142 96760118063467450 45531062171011422))) (.seq (.seq (.w4 191759636291978506 157421119356740622 325078290016572806 43280113002155053) (.w4 303790151754646750 191759636201937058 324755085307614926 109324082703439554)) (.seq (.w4 109571554322882417 224412696277355554 109145261809410686 196968121747969730) (.seq (.w4 45531530568207290 191759636291978506 157421119356740622 271457306953454982) (.w4 204988431765283337 323626209110336306 306640085901314902 315924782730650385)))))) (.seq (.seq (.seq (.seq (.w4 254949913713910133 216393528607056418 268184640839682342 49901114134173150) (.w4 206111436865735402 205416275070226814 101548014312429234 325043105644478794)) (.seq (.w4 129417124117716514 128854793669380390 271422165564071366 317014416176251202) (.w4 45531062211650542 191759636291978506 157421119356740622 310963763930043782))) (.seq (.seq (.w4 140246245068705674 317020463398195050 205416275070226814 37788459381527942) (.w4 138986419752076094 224412696239344510 196830648281403254 91277935710639582)) (.seq (.w4 44968047785870606 45107745924383994 324757606419601122 193870694320772814) (.seq (.w4 129275163594231671 157561908376833630 157421119356736842 17209108439963014) (.w4 103090770747398274 264516124524088102 289147774807515118 140675084655199438))))) (.seq (.seq (.seq (.w4 221875809578065318 196827641865640170 194719989651805662 45531075186201970) (.w4 191759636291978506 157421119356740622 139262259623302534 57217095960601622)) (.seq (.w4 198517578207397238 140956555562650098 140527715750446926 103235240659854098) (.w4 91269784059579322 46374387582438122 157561908235142398 204427470643336522))) (.seq (.seq (.w4 82404868366733690 229300847099187062 493141718533142 100419344253780798) (.w4 287605129941552962 221881474481981950 43562558482225386 325035744190989534)) (.seq (.w4 317014416076772826 45531075186201970 191759636291978506 157421119356740622) (.seq (.w4 242283740813563270 226242794878861854 323072428796870726 267194397412888470) (.w4 140246240774259918 140288731074333726 0 0))))))))
def a7 : List (Nat × Nat) := [(856,139198350447820160184443407860134689632647162418683933),(187,1064705510444248806485648351278),(369,862823206970687243539869966634854195854494036144383570720802106065020),(763,1054473675588911966693518253094362041143636166455020699660),(2274,220526902485405371329146068964243941859345),(408,410085670243335937698484274196666197686485207352868896),(2307,7563894716039223124002),(1854,5152356033650437190934941697581129),(915,5131957243174396362815527935303708),(2240,5131959722983483847346164754620444),(1570,5665015442522340632039017689645008325998420106),(1928,7563894716039223124001),(989,623984349275026566026414006345),(919,348483541659803783855715309340115452846108),(2309,76169890530454720800890953),(996,4205699162804005952912243409385875159246071598576607016635563202539602497052313308861955014131743)]
noncomputable def s8 := ReplayFast.carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s7,ReplayFast.get4 s7 0) p7).1 a7 = true := by
  simp only [s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : ReplayFast.Good4 f s7) : ReplayFast.Good4 f s8 := ReplayFast.splice4 h ok7

def p8 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 204991167749230441 317014416176253814 45530048810650434 44826262370845962) (.w4 83669813406402786 157561908235928854 204427470643336522 325041512381616506)) (.seq (.w4 245100982690549651 91270758798526922 204427491857990926 230149133082759546) (.w4 138284235375968530 264524512563365974 103802051900541438 30048774496000130))) (.seq (.seq (.w4 36381381651932134 492591960228362 103520572412986170 205271882595113122) (.w4 196824549489841874 101411034872223198 193027360303293422 45389229508069922)) (.seq (.w4 80010630118967502 157561908235404550 204427470643336522 325041512381616506) (.w4 323383843933066990 231165140907792749 141093620641373430 317014416194472998)))) (.seq (.seq (.seq (.w4 45389229508069922 324757606419601122 193870694320772814 323383843933070358) (.w4 137430172415105941 97468860456436542 90004529428106110 109568444893304994)) (.seq (.w4 323345717419249578 196831296822513526 323635528985286110 206111436865735402) (.w4 205416275070226814 271418162757310130 14145412529038359 205834862417347062))) (.seq (.seq (.w4 140285982245721450 140245476530261801 140111563469557534 104358172806942522) (.w4 317156214476052682 310969339679803694 323635528985284490 94084396134894114)) (.seq (.w4 138847451531248894 103238466331809474 206111428275538146 205416275070226814) (.seq (.w4 139300845563745970 25544595055646689 137714778547879946 97750571613490986) (.w4 208932951405042502 201328136119454338 194716214460618686 45531577607722354)))))) (.seq (.seq (.seq (.seq (.w4 45952196630742282 103238466262993842 206111428275538146 204427470519472510) (.w4 204988436199969146 266909902960629731 17698316857180662 136587169176033117)) (.seq (.w4 202455062573416950 103092501654604694 94511539395829914 140108454087956050) (.w4 315326592571213014 303785019164397418 193168102200511418 45531577575609710))) (.seq (.seq (.w4 45107745924384010 324757606419601122 193870694320772814 18933432683963414) (.w4 225541679907151154 494829638189538 136305148773730150 47086416057010858)) (.seq (.w4 80574791293537058 243133015627074430 139122939490801826 193168089203807706) (.w4 91270745918868158 79306959857584178 45249544236893438 191759636291978498)))) (.seq (.seq (.seq (.w4 193870694320772814 23823753097186226 352666213876402 140808744139033454) (.w4 88320923885701802 243127170160991310 196968121674045602 206535479124366710)) (.seq (.w4 96759508088720990 157421170747311374 193872158892822910 239466336574478002) (.w4 208225415512655450 246925248401187350 140534342905956822 323629004952115622))) (.seq (.seq (.w4 45389229501515146 206111419685340454 204427470519472510 82404868366733690) (.w4 324761673900559950 129452575896964026 85359857467727677 243127170157316450)) (.seq (.w4 196968121674045602 51868380068285362 307025026526812582 53130976733498294) (.seq (.w4 81423382357805802 206111436865735358 307060253839790458 24278438878315157) (.w4 138559199054725326 267057323490739002 243127170160986574 260860892687964322))))))) (.seq (.seq (.seq (.seq (.seq (.w4 221037595053720790 196830648445505102 101411034872223198 193168145034978286) (.w4 45389229492341438 324757606419601122 193870694320772814 14259294946659250)) (.seq (.w4 19500287822069766 26955431772750530 202736567571913998 73403269830483166) (.w4 62282233619876202 105343395203320510 136172533103397334 45249544424594150))) (.seq (.seq (.w4 44826262370845954 323069040091143038 45812606031825782 191759636291978514) (.w4 193870694320772814 1909689804625602 197814173411148330 285316128159241734)) (.seq (.w4 258893475523665030 129136380236600838 140111563570748638 140393201657906386) (.w4 88600384555522334 317014416076776414 45531530330973166 44968498768971018)))) (.seq (.seq (.seq (.w4 45670713061082362 303786105814328342 45249544291294042 191759636291978498) (.w4 193870694320772814 315328598582430750 492703847195615 267057911839002426)) (.seq (.w4 201328136128894770 98311146613839806 46094179620947214 103238466262992154) (.w4 206111428275538146 204427470519472510 3560638664348026 2470489084986550))) (.seq (.seq (.w4 75087665675698382 231730637838289778 226241828400863458 229900822826388094) (.w4 323067175905202070 103237203457805342 317014416176256382 53130590441376578)) (.seq (.w4 80010647299361514 157561908235404550 204427470643336522 105350293058949498) (.seq (.w4 136273311452701718 298160394522139346 21185233281948566 4715365438128738) (.w4 74567078445470 104782201911181326 96197004633244466 103515001895460262)))))) (.seq (.seq (.seq (.seq (.w4 108867295774841598 192886738781015922 45531362859357558 44826262357083402) (.w4 206111428275538146 204427470519472510 139157406574907770 227931009059068269)) (.seq (.w4 109429953594722774 207238521267522482 283242096169523510 80574791293541602) (.w4 224412696424942462 96763034234328442 45389229465995614 193870694320772834))) (.seq (.seq (.w4 220894477090130866 216807430171990442 203020031134734298 315326579774918554) (.w4 98313418763340722 45389229506628130 324757606419601122 317014416194734914)) (.seq (.w4 193870694321690290 257061048234385850 270996285180939118 201333934463978386) (.w4 54257495252604862 86906784228772386 124207123495978270 156294897282651826)))) (.seq (.seq (.seq (.w4 233457983414145354 153193574289572513 236906254807799234 235246738411293498) (.w4 323628120351906274 270430277366251942 45107746041173410 45670713061082598)) (.seq (.w4 135469219331769934 206111436865734194 204568302529220042 193870694321297074) (.w4 29910742036089718 145734723893403158 233419259880219662 193731056279815758))) (.seq (.seq (.w4 91269783822341530 44968292599006478 157421119357388026 82685282451527046) (.w4 303786578336225158 317017448255918410 27517363724917227 233414058793829550)) (.seq (.w4 42292867266191678 28217898649846782 38774365600415750 310962523702763582) (.seq (.w4 195842153029898570 124210104304211394 233451532477601474 270998338175307429) (.w4 211838562673646 34411456251625474 194859305421446190 272155827730060678))))))))
def a8 : List (Nat × Nat) := [(1898,23386713756993184812879101157208630878385659052105),(996,3529555252136744084825820058951715),(125,139197619027898822500068273780872437450094682560577565),(2181,348491518001368829644650599684847839617097),(2266,2920949262574717050079210629210129),(1409,11115386933307445391646474471055404),(998,348491185471263377775513999069663005376585),(2252,923326991704006729),(2299,52176377471488382876719962257183055914),(2307,1925013465169931068879109752384321206292128643118956650526),(1658,5213203252185522735499477896667209),(1933,11374927307932584800607292411497850076827293506102880360422890272635346989)]
noncomputable def s9 := ReplayFast.carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s8,ReplayFast.get4 s8 0) p8).1 a8 = true := by
  simp only [s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : ReplayFast.Good4 f s8) : ReplayFast.Good4 f s9 := ReplayFast.splice4 h ok8

def p9 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 204988921633644085 42433084210775018 15278356187251850 153192981588411090) (.w4 307724504964468390 195982924940251182 193871836843546054 154320389146482382)) (.seq (.w4 324724867001819578 28217898649854270 35262486841327618 55806548325372042) (.w4 204427491857990926 204987942278730106 150520502717817871 102950235106510558))) (.seq (.seq (.w4 24137628178782322 42574398045224974 153193222103696554 47078676359617902) (.w4 213856925312815150 99996118180894906 196824549396513770 104644307811636670)) (.seq (.w4 62282607283478022 156292036738353338 148977754724699066 45530280563647014) (.w4 157421119357388042 124210104304211334 78152787507615426 131943382018885662)))) (.seq (.seq (.seq (.w4 316452690102651778 30758406364660622 352790796239770 39337319848804366) (.w4 243408507890500686 148978927349991514 205129023470372430 103940916731647698)) (.seq (.w4 154321849470621146 45530280510693818 45670713061082378 157421119281108706) (.w4 317017448285803910 275888958568991674 211290575803713894 7108155866677298))) (.seq (.seq (.w4 42262872352686402 238064052215153846 57077506309948174 280283383328083622) (.w4 270433365455864786 154324924666942882 30613622986187194 50461482940145347)) (.seq (.w4 11476146222075442 213859493666687334 283383559341278966 315746786608094074) (.seq (.w4 196968121587926614 62277715176393630 44968438630516230 47077624104682746) (.w4 69884617747269434 103937691117882138 105630608467102618 45389229489721690)))))) (.seq (.seq (.seq (.seq (.w4 157421119281108706 204993422620169606 282675919544230706 290975596865851530) (.w4 145735106042855746 30613455356632770 154321849386601398 45531633425392058)) (.seq (.w4 204424992336708874 204988921531273594 233416313548907314 316878200024964654) (.w4 69917628921617006 246510359039121341 69880610701122942 32447230261137062))) (.seq (.seq (.w4 492591980151854 38774378521624578 100000451641942078 105630608467102530) (.w4 154321849471014366 48204245529600442 86906784228772586 45249544237942046)) (.seq (.w4 204424992336708866 204988921531273594 775371737113394 323626672687350954) (.w4 211886269643297026 41448193204067887 1763120836712438 253682464623231826)))) (.seq (.seq (.seq (.w4 284789504123801254 14856100819968462 195982924870260442 45253371192483334) (.w4 44968292629939458 317998088103724282 55806548325372042 90572354284101502)) (.seq (.w4 317155114788260298 82686467813088650 91277532029063498 124207123495453966) (.w4 157421119460677314 256889397641024902 222301681185523362 271838906240800886))) (.seq (.seq (.w4 88181715247765114 155728038839393674 62279532088855414 57775524301047178) (.w4 307588904045577470 45389229468487434 193870694320772834 204987942381097250)) (.seq (.w4 206820535145571122 104644329406406198 307586327169009158 206111436865734194) (.seq (.w4 211886205183006386 154322446416421710 317018315914551738 287320175173673782) (.w4 38773902014350022 42291621693293230 15270835716949178 145735655857918210))))))) (.seq (.seq (.seq (.seq (.seq (.w4 211889967460590606 307583514116034698 196123670947499786 154324924667862534) (.w4 45530280510693818 204424992336708874 204988921531273594 131915890960966450)) (.seq (.w4 27522882995683650 223280959569862298 65797299347199878 104641473095737990) (.w4 48204112610529570 206111436865735202 204430876440858058 275672650020491642))) (.seq (.seq (.w4 42011280627401905 148971471123061358 131946070661997334 205548152059010846) (.w4 270433064799114970 303786578237920674 206111436865734150 204430876440858058)) (.seq (.w4 104500679808323962 53243600421718966 213857272981559186 77478360572954358) (.w4 57078687355313534 104644333582225062 48204245544797930 57774283052877070)))) (.seq (.seq (.seq (.w4 124207123494929662 47082606318917298 204988861356902202 148979258008576783) (.w4 11338247683113726 316030477584376590 154321849388041062 204424992336716218)) (.seq (.w4 204988921531273594 317160341796627250 232571677287619050 153194390578989122) (.w4 270993175620291458 54257495252473534 83669821996600042 80016780512789782))) (.seq (.seq (.w4 124207123495191814 193870694226532018 204988178518708570 35959577243583987) (.w4 40885500940189710 46937694025587155 232574950856265382 204988921531925458)) (.seq (.w4 212586246123587059 102950248031129858 270998372777659282 211117008159830) (.seq (.w4 29914410739499930 315745991852360002 316032496225030190 196971793756528282) (.w4 303786578229138874 45389229489719018 206111419685340778 193870694320770506)))))) (.seq (.seq (.seq (.seq (.w4 233422799042056538 155735520792451563 156296104062682318 204987942381097250) (.w4 27937706989691698 7389424856269502 236373286778897146 271979330291437222)) (.seq (.w4 293516443755678190 82686313295453034 155735520656689622 194859305590265282) (.w4 78611158077085390 206111436865735202 204430876440858058 293550339720941946))) (.seq (.seq (.w4 37654547603595689 39336134438224862 275675836897100882 290414841680038053) (.w4 151790056330698394 42013286362972922 312649406270735538 195982929162996662)) (.seq (.w4 272013595592692002 271981662412022605 154328042685534346 45389229468485818) (.seq (.w4 204427457571657442 249710703366312314 30329918951465762 38915107383869450) (.w4 291230727742100858 200770722528954302 271985124113191050 46937694054713382))))) (.seq (.seq (.seq (.w4 104644329226837982 53131354694682810 44967171612542222 204424992336708858) (.w4 236371826656350586 325356144469019402 69174449131686057 26955861281018114)) (.seq (.w4 290977903263679246 290414841918587202 194150584292680502 45389229489721634) (.w4 157421119281108706 236372745696908678 317020463424675990 248058195494278850))) (.seq (.seq (.w4 73402372014807810 196827616172246614 90425457668982970 83669821996600042) (.w4 80016780512789782 157418031125955846 243302950306911622 318285013436276341)) (.seq (.w4 96759293202079362 45389229508069898 45107745924389722 157418031274333922) (.seq (.w4 90462037953025414 103377605810127661 1765637699470014 194153268809635506) (.w4 193871836843546010 303226187086403278 26706990 0))))))))
def a9 : List (Nat × Nat) := [(1960,124527440017555128812019857),(1499,2596457943597154633187299109871627),(496,7464832944942846984560605972209709),(1652,943349000210829956264472682541),(1658,76169927617607000126136393),(2085,510093259611230095207767482441),(1958,933445479822705892925645594671),(1932,609828042536260982345975527076051756253231),(1679,344399987103176295990134737857872749207616),(2253,933445479822633826534440902687),(2311,510093259611230095208774115401),(1728,289611075931013089916131652097238545419478762647437385),(642,2843689418781993601162671326224702209464090697),(2032,4243079932164608073742),(203,716014582471918213352379468106353441366060)]
noncomputable def s10 := ReplayFast.carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s9,ReplayFast.get4 s9 0) p9).1 a9 = true := by
  simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : ReplayFast.Good4 f s9) : ReplayFast.Good4 f s10 := ReplayFast.splice4 h ok9

def p10 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 24417969294607149 26678483578585746 148979030316880130 195982890518779602) (.w4 204987942195631558 270427300867935154 28681531937723810 75090972940772181)) (.seq (.w4 98875509543469870 236372745901774726 104644333672270746 45531577800528162) (.w4 45952196630742282 45107745924389722 317017448255919842 193870694226532018))) (.seq (.seq (.w4 323208088646293994 151787492327334883 171915877887574410 166286563178648170) (.w4 170086346520072818 168538272801690266 167412420138177210 18655124033966790)) (.seq (.w4 170231855653257638 172338296658137846 204004308849726258 176842029433557870) (.w4 180219832236184506 183879110015652894 186131000027059322 187960638916727994)))) (.seq (.seq (.seq (.w4 189931023884948714 209493577717716254 183457146659345546 202457235892408458) (.w4 220611714776766070 179096457811660754 266073204924031022 156150251309959470)) (.seq (.w4 43559195431735626 180642843590203082 196967799522792922 104644303514965378) (.w4 303786578212625926 57774124139219490 46093324921931006 80016780647662874))) (.seq (.seq (.w4 204427491857728774 166004955086261110 163049377607258710 161360463320257034) (.w4 124208957553840610 158967861591873218 157701176950329754 193870694277387934)) (.seq (.w4 317017139055630030 163088521884408298 204987942387781961 210479092419306119) (.seq (.w4 47078676464470654 15278747143316434 148973391196918018 62282607283478022) (.w4 45389229473597626 135461200530966122 310962669760876198 204427492013056846)))))) (.seq (.seq (.seq (.seq (.w4 154322446470812026 318252493020662686 322642983649222642 211889778490151254) (.w4 233422081689981466 98307787833023322 45107754482730246 124207123495453978)) (.seq (.w4 103237203518886178 196971385820746106 144861184461966238 30614408835176302) (.w4 89302053323350158 103940908227168714 82408068118289926 224408384234789026))) (.seq (.seq (.w4 44972750916094878 45389229492339962 157421119280846562 154601451759015302) (.w4 40991789864788410 238058704981001362 195701759139185618 263539284824004034)) (.seq (.w4 212396908414086 195696617906831362 102811954504078782 93699189152849219) (.w4 252132475287045025 49050156554985046 100562916354105266 285522092227888874)))) (.seq (.seq (.seq (.w4 15270835684704913 263530949234852522 285489119922553894 144890681136846394) (.w4 202451789817651350 131240892693550710 300974744641936358 196123670945269070)) (.seq (.w4 82408068118289926 233419895636564202 81418825482832798 206111436865734934) (.w4 193870694320770498 65377277211641038 225643553590157754 27514756917562182))) (.seq (.seq (.w4 154462612641615986 225717017771705190 41026264459188217 37506542794376370) (.w4 105488728446665766 101545244182880027 36946715327661830 208087263608643354)) (.seq (.w4 280283361705924466 104222271445603954 307448767889739798 194153646767277366) (.seq (.w4 196968886045969194 196824570982107378 71707693836212714 45530589750954334) (.w4 204424983746774282 43279996927807866 30612398873448746 317020463395704570))))))) (.seq (.seq (.seq (.seq (.seq (.w4 47085926319949635 211044743768638222 30612398851817794 105484068413181690) (.w4 194859305504413394 45535700762957518 204424983746774282 303786586817106298)) (.seq (.w4 42433212994790194 272546485059781770 25966979292659914 299564165755371570) (.w4 194153268888150146 270433064798983578 87893136502101410 289149690358599978))) (.seq (.seq (.w4 222861929804663590 221878824551778814 45389229492737502 204990068253595362) (.w4 123926206897260838 233419131046532786 204816548502249914 104220763940782798)) (.seq (.w4 307448768089886742 221875165276738958 81419211921495518 157421170747311374) (.w4 224410647578613126 196824570963496386 24004084880545163 32162937758096178)))) (.seq (.seq (.seq (.w4 131238620792823958 154466997805585802 87896499366993474 148129112118858026) (.w4 90008425009586202 196968886157644078 206111436865734934 82408055232467322)) (.seq (.w4 204424983763814642 303788992001543070 70632064787250 11329584976962586) (.w4 144893249413775410 223570642171792222 103099038607678426 105624823139340582))) (.seq (.seq (.w4 222860877395467842 95211657771815026 202314862096615802 194575502749536554) (.w4 206538532847689222 80578223096793382 233419131046533354 91270758803769694)) (.seq (.w4 44968047785870606 45107745924383994 303791543144224482 202351240346932914) (.seq (.w4 27517209282285681 11339046792403262 154468471008985958 88315988810995086) (.w4 46939957606946978 45531062309953730 157418662636094730 233415639238120838)))))) (.seq (.seq (.seq (.seq (.w4 105492422219077298 37367098113297159 101120351412224658 252276601710383218) (.w4 85504894073244162 196123670945930174 221878919078419974 81841424386561502)) (.seq (.w4 144895250982570338 45531062396323130 157418662636094730 204423716636923270) (.w4 152491819791194359 290975596865851506 224832254402298178 224408384149588742))) (.seq (.seq (.w4 221875345566012890 295057576830768606 45389229492344438 193870694245799650) (.w4 204428325116119966 236899408742523322 71229886112062 70164825784648782)) (.seq (.w4 87471413566185278 287601577985644734 154749692536490494 194575502749534982) (.w4 80578480769670662 53131084139793086 84520281411488022 221875345667463402)))) (.seq (.seq (.seq (.w4 144890676755633630 81422811303839034 123925648518743310 82404992920785274) (.w4 303791543219198442 142075007946885895 10628405750333446 194852382223569190)) (.seq (.w4 325634587190037954 90009696259475893 14857741572442490 225535941953519818) (.w4 102954053383166206 105633211053573990 47080695046802182 84515556942742838))) (.seq (.seq (.w4 202313354568604414 87893046201485362 80573601595459934 206116900228367626) (.w4 303786672726281666 104644260567913946 193875564804775430 73859120294467278)) (.seq (.w4 297451372671733321 196968886062883126 196824570982107378 206111436865734922) (.seq (.w4 299178632335398578 240593917027750149 105484180129652386 38636487674923250) (.w4 65797466686300206 195701759139319474 249712494263866814 92509814))))))))
def a10 : List (Nat × Nat) := [(1658,7600981885362119647305),(2085,5111484170553453127236536733392941),(1872,40378097561801490039752198680504862546123543134300),(665,152334099125939478508273848),(1990,330777375226277806405650011590695833977844065221984314),(524,7564029850419544727625),(2125,34397932686040150674775816813928497180),(1437,12700601812032437411125519988306981080186940453071383495848710840504393759),(2096,45310743617255137059909789640237239466036803739676),(705,57198425797405821120675989354839948059692979186221843844024186289253635919653731154780188)]
noncomputable def s11 := ReplayFast.carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s10,ReplayFast.get4 s10 0) p10).1 a10 = true := by
  simp only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : ReplayFast.Good4 f s10) : ReplayFast.Good4 f s11 := ReplayFast.splice4 h ok10

def p11 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 237216199958798529 71294340105294 42996593330421778 194153273093850298) (.w4 202317759949013862 38780417484065666 633320873329570 36100280340643846)) (.seq (.w4 215964860625126390 193449933456737454 194575502749799806 30613622977795518) (.w4 84660941628410631 82407702908314146 224408384234789026 45531062304836510))) (.seq (.seq (.w4 157421119357388042 42298204838008198 301953464555470850 99291399815110850) (.w4 73822716353512294 221878657112935350 196971789464574442 91270745918866950)) (.seq (.w4 204427491857990926 135715253353910650 88174761881306186 205834854091392846) (.w4 221875165277918650 45531362952678302 157421119357388042 47788302677546374)))) (.seq (.seq (.seq (.w4 101545128090603278 32722653796964546 70388071727786 273243081368470670) (.w4 195982924711002962 73823081328614918 196831051976218858 45389229468490218)) (.seq (.w4 193870694320772834 156861008311918787 25411454287448990 292804351091082382) (.w4 297451711862735954 87893754968610234 204427491857990926 135568417011995002))) (.seq (.seq (.w4 295059174572499522 233422798885159762 45389229462980658 193870694320772834) (.w4 42154062513865743 27514181154440370 30611372503401362 204993280776536386)) (.seq (.w4 103940912436549322 317017173444728218 41033315494890422 32302915037364962) (.seq (.w4 103794810637328914 56796916202802438 103940538692732238 100560128920589754) (.w4 196542155415951086 317015000194422222 215961678068097531 121111847922762642)))))) (.seq (.seq (.seq (.seq (.w4 57078494301588354 317014364544107830 105485000450050858 42125128388250434) (.w4 35959718996149238 32159355755367794 117305042583756878 124773122861900370)) (.seq (.w4 205271882420129258 317017173444728218 42257546594687466 238063867531560118) (.w4 315467188309656554 205556286583676578 224409144329311962 233419131244317598))) (.seq (.seq (.w4 206111436865734150 315504180984616626 37507264348881581 253820517686379258) (.w4 254808407507537534 56790185976732886 195986579823854926 205412310888682950)) (.seq (.w4 80578223096793138 196831051976218858 45530280513706474 157421119357388042) (.seq (.w4 307445116308788614 306071367601561962 306037596463631989 206111436865734026) (.w4 306074769264809650 315467132730412821 233422798948606458 259142528711198770))))) (.seq (.seq (.seq (.w4 104360015361416266 37648276951343906 41307717700616210 204984944484359766) (.w4 221875165278049722 104645170992584158 81845972865196850 204427491857990926)) (.seq (.w4 301003216081064314 273243132907816077 104357665830410062 259738810931810318) (.w4 56790186031389630 73822793566586190 80578223096794038 196831051976218858))) (.seq (.seq (.w4 55804911702841834 204427491857990926 309165990405673338 40890646311011505) (.w4 133779321385714666 200062448062628562 65093787959762286 300976552867857722)) (.seq (.w4 195982924866978642 221873765034428466 104645170992584158 62283461983806258) (.seq (.w4 45389229492341186 193870694320772834 42433084245254918 153619540728423094) (.w4 308574869818511430 135883503201356158 270433021960856146 36523631129859490))))))) (.seq (.seq (.seq (.seq (.seq (.w4 224408384234789026 233419131244317598 45530280513701258 157421119357388042) (.w4 42433642596898182 35262005965685798 105489029103420174 275922488225210963)) (.seq (.w4 255341078970041654 130535994031671810 280288142202179210 280314826685350866) (.w4 103660884869582453 32728735495687058 42995317725529134 27515255058269378))) (.seq (.seq (.w4 105489029103424890 57078398490740978 43004517666197490 71100002440570) (.w4 26951686725239442 217655213837844702 280282760404999842 196123670946317510)) (.seq (.w4 205412280753528326 300127075898198310 280317085921120362 47929835953917965) (.w4 104645093869160238 60870893465605598 149819744371279186 42154062718506862)))) (.seq (.seq (.seq (.w4 27515001459770546 316457122441792370 315464014343897410 54256245315537162) (.w4 221874035561530762 205553340374915306 195842226036478330 194859305505068482)) (.seq (.w4 233419393122640690 315499379162810418 306316837861262721 238060607729370662) (.w4 493313536230050 204844662027649026 260719961731039950 196123670956807890))) (.seq (.seq (.w4 205412280753528326 47786371106543050 306351378006738510 104358795654274969) (.w4 253821458303094194 37648985436526426 70383828140714 40885501009921838)) (.seq (.w4 29915673467751794 204422252240899334 270433064798983646 36527646913533346) (.seq (.w4 47784202147927506 315466677236472298 84909238989169458 284651390849846146) (.w4 45530228973570418 308568461536462086 204424799156505938 196968121561847162)))))) (.seq (.seq (.seq (.seq (.w4 199216167694705458 306463368380785414 121108188645229906 205553340470859630) (.w4 317017139154455434 82404868377482630 101404579506756074 42433642588504934)) (.seq (.w4 35261980256437138 223846671145042702 62419565284236450 54396695001892110) (.w4 204422943702976542 205130801480668538 233419071002973898 47077624108484658))) (.seq (.seq (.w4 257946306482474322 281835507090655221 26954924954296118 117305042560025358) (.w4 306459542397197474 196684464930227046 105483862360135122 233422799034586802)) (.seq (.w4 312230255077591090 204427212740303010 275916616992596743 34417413456205502) (.seq (.w4 196828225971495274 249889037870630406 206111436865734934 221875397204316538) (.w4 211886527342381982 317018315792385038 24700281796075883 25403342155619926))))) (.seq (.seq (.seq (.w4 244956267929996114 306037742232996306 195701415476928874 194859305590265282) (.w4 95211369809909454 249882092965271786 206111436865734934 211883035531088250)) (.seq (.w4 317014386035196942 249921718340621790 23152564561969833 7811744523556542) (.w4 275923570562108306 14850264072918466 32300509863649643 1760011055333614))) (.seq (.seq (.w4 132363953549673298 103940912436552042 205412280753528326 273382577595130219) (.w4 153334457808126870 132371083199316818 156861115593199674 205694112321835162)) (.seq (.w4 95211163763936138 81419319271164414 45389229492739146 80578128547485410) (.seq (.w4 224408530263677090 233419131046532786 249889085022738310 127156670778483051) (.w4 149958613742588106 36136092001443898 0 0))))))))
def a11 : List (Nat × Nat) := [(2125,34064753503866580568999307554002116636),(2196,21270224108098088336664793536495198239),(1883,560851806527856105921835919285885197565998),(1991,5464006556851244118849015467325598127618375724),(259,623983743225485080499493544009),(2241,347122412192120030001935602391934730575902),(1775,5111674824503210749501741952737310),(2138,5111674824503210749501742959566921),(256,51230000470001214278970353465346074813324602582204887701911451592300748345704553361129486)]
noncomputable def s12 := ReplayFast.carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s11,ReplayFast.get4 s11 0) p11).1 a11 = true := by
  simp only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : ReplayFast.Good4 f s11) : ReplayFast.Good4 f s12 := ReplayFast.splice4 h ok11

def p12 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 74386830000459449 917853872131722 10484975131369790 37647280282993442) (.w4 204421655176872998 195701759139321554 193871836843546046 25268845460920014)) (.seq (.w4 194576675275473626 265083041859339218 25264949791884290 40749754300302162) (.w4 194575502590679506 85359745738806714 42433083990972294 15277286740263974))) (.seq (.seq (.w4 144610949715657462 205556484355988506 270433069094213338 80574726978082210) (.w4 54260308370200810 206111436865734922 265120160153409202 32299960099865261)) (.seq (.w4 101971549488087798 244956267901161098 265083034391877850 196123670946321786) (.w4 73823081328614918 224408384234789026 233419131244317598 45389229492341186)))) (.seq (.seq (.seq (.w4 193870694320772834 265088274303327599 221878657112937850 196971789464574442) (.w4 45389229492341186 193870694320772834 231584716193570159 205834853883643582)) (.seq (.w4 301993931894101434 141934343281770893 65093908255150282 301956694615593126) (.w4 230460748886510370 25403904856104734 299420250123471762 41025375153620054))) (.seq (.seq (.w4 492591972941854 32581718544285702 29907680525616022 36107255344595146) (.w4 205694112211474142 195701415447172826 205412310888682946 84373780025378538)) (.seq (.w4 244674582611823042 95211657572715242 81847626337814906 157421170747311374) (.seq (.w4 221878657112937862 211886527342381982 233415639435904014 23961660405652414) (.w4 238198905598313654 153618148970398454 205834849776376858 194859305590265282)))))) (.seq (.seq (.seq (.seq (.w4 14603973476947334 28217898906353689 157134584753356802 286053633108285878) (.w4 14570382353039410 205834854004752806 194859305590003130 211882893807916422)) (.seq (.w4 23151323299348895 101971549505651606 7109912580657422 265081758912682802) (.w4 36103737769398342 287600122146005354 81419134628600906 90003013275683266))) (.seq (.seq (.w4 45390298942868114 204427492024719522 196968121611654522 104644307811636634) (.w4 205412280753528326 211882541646678310 273214276353197070 212358253445590)) (.seq (.w4 195982924907742102 25270730838540759 204845611442050674 232570106151379346) (.w4 54537432670995410 57078494063824346 103654072963499318 194575588648354262)))) (.seq (.seq (.seq (.w4 125332735780263370 211882541728468246 317018818452194318 240593899665917435) (.w4 85084498581854878 45530228978419974 320532410805585158 204425009416964594)) (.seq (.w4 82407810422084986 78006350346262046 61857890868987970 104219251919358718) (.w4 39055896666120234 32439997508682894 11330280727970710 44975448026057990))) (.seq (.seq (.w4 86344349702227462 204429888594969870 195982924870263226 117871471358446494) (.w4 233414239178662826 53835750816154938 321833704439620402 358331305369641)) (.seq (.w4 62418852084778718 54398202535418454 276621764879516314 117873657587238486) (.seq (.w4 65092525248291754 276656970740075858 273242819375203469 11330280516819966) (.w4 314200207549730054 65100908882233810 117869289434318138 249885408613442474))))))) (.seq (.seq (.seq (.seq (.seq (.w4 195982924720838534 36558815528035122 43283235453865741 249917818417382622) (.w4 135883374600722309 105626678551581034 25262858086292415 218783471637561914)) (.seq (.w4 41597065557508122 1478304139772938 24699444239467306 15270255878800054) (.w4 100420761440293126 287605881710780050 43283235232090622 205271882426942294))) (.seq (.seq (.w4 195982924868035002 205412310888682950 81845697880722218 249880795744242410) (.w4 157421170897394766 104645093706503558 233415377181677022 218817848643756850)) (.seq (.w4 236193302949593381 132793055269029702 917854059168282 237044346553172402) (.w4 48766950745244194 57217019730396986 917853857189438 1478304131260734)))) (.seq (.seq (.seq (.w4 24558706750980906 152207832048534198 103092493138461106 264524512560877730) (.w4 85360033586946074 218781212429981574 49893937237007294 221874035756565774)) (.seq (.w4 157421119357393130 196123670948550106 317017139154455454 206535333106881926) (.w4 105625737938405670 27937659731411982 25968920645009674 309414948014981322))) (.seq (.seq (.w4 195982924783883778 125328071378928470 915281172800091 299419618757117054) (.w4 11048045345964646 774058359980074 24700161498742802 122652959495094970)) (.seq (.w4 123356874660971170 102951695473510478 321663331556985638 57075693923539442) (.seq (.w4 193590653782000950 196123670947373498 205412280753528326 125332722789059370) (.w4 95352621595592526 31880805747984450 774788508620634 93520325161320450)))))) (.seq (.seq (.seq (.seq (.w4 46939042606022858 46796750420123546 44967017001846982 90989571550152906) (.w4 309419655373457970 321236051029462294 125192453491591538 43700328044627150)) (.seq (.w4 36524601804918250 103940912436549298 317017139154458078 73823936036935046) (.w4 225117285709677583 218814189223349170 104643002236079857 214414085543335807))) (.seq (.seq (.w4 43142819819094778 774144248579042 210332921546866702 299144208222986178) (.w4 270433021847475906 73819881587807650 211742126153599922 100278155623863674)) (.seq (.w4 45389229492345810 82407715896104674 80578223096792078 196824570963499242) (.w4 299182390482508266 135742383664727113 259034230095679194 194575859232479486)))) (.seq (.seq (.seq (.w4 80575427048838586 127125219879356770 54962604149245346 102952618820835910) (.w4 8799024477045930 214140712584370 312649475260481538 147847817687670426)) (.seq (.w4 222865588927400854 130957691108919678 194575502749535986 105344524919838142) (.w4 211882983889635570 71659577313651 253824043865801466 85085022365354498))) (.seq (.seq (.w4 299140213903658714 250586158278973454 84373827299384346 206111436865735358) (.w4 157417339672926498 193446372913124742 224411936195943166 36527384837428914)) (.seq (.w4 301856402781308978 70457082189993 210332921546211342 133773579270561730) (.seq (.w4 270433021857964342 226379318964983202 87893136490957154 100278155780884018) (.w4 82404284304005134 224408384234789026 45389229506631130 299178632335398626))))))))
def a12 : List (Nat × Nat) := [(117,5111484170553453055178942695448607),(1775,23021327197286198282992158105620957008792841363486),(142,708131020951716706334498037774),(259,9298082340143398395977),(1554,691532531474089124053601566113555853213726),(1503,281787865050858359199998986763555163291678),(2125,7013026999508750017612029229050230558768884182071239035007945332259921950)]
noncomputable def s13 := ReplayFast.carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s12,ReplayFast.get4 s12 0) p12).1 a12 = true := by
  simp only [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : ReplayFast.Good4 f s12) : ReplayFast.Good4 f s13 := ReplayFast.splice4 h ok12

def p13 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 243127226195445809 233419362974761998 209883909831858054 312649148572697778) (.w4 254809635843411954 85504894183608378 211889417796264198 226379464983779010)) (.seq (.w4 81423098870434086 157421170747311374 80574791391450502 221875345667463402) (.w4 196971789464574442 306992776535807666 221878656996025322 212980082931209694))) (.seq (.seq (.w4 254808407524836090 146156339150657726 254952417734889230 30895102270704298) (.w4 195842470944900310 194859305590265282 243127226109204174 84375077135784226)) (.seq (.w4 45389229492344706 193449594208458466 196828225865320802 204427212849482190) (.w4 73817927463409542 226421108902926826 149674664636391501 225534859519790778)))) (.seq (.seq (.seq (.w4 195701759139323074 317154625175754174 194150580166525798 24700281797517623) (.w4 7811753111525370 211640464370243010 240168659223121437 102956617418218054)) (.seq (.w4 96057912186175494 99433842555159446 290271415484359458 102247759024688778) (.w4 207942308462134982 299146119364810522 194575502841553718 206679270336044550))) (.seq (.seq (.w4 84374067788187834 46374872920820162 46093324921931006 193450139758429466) (.w4 216668423569475938 221875165171358674 196828225865323998 206111436865735358)) (.seq (.w4 243127226097406330 297455147740763826 104645445864195086 250625190938092338) (.seq (.w4 207940727819928593 84237887216091838 26951686700472154 146159921216560958) (.w4 96061116378057582 101409007647655126 297455147923080038 53130886728456066)))))) (.seq (.seq (.seq (.seq (.w4 88314163455002974 243125396335823202 204427492024719522 157421145115399874) (.w4 194575502742066650 104644307811636670 193875564804775430 73823936037983950)) (.seq (.w4 42264156485127090 316454833224221878 308850108362066802 99578225177630598) (.w4 157418031200143182 74241195416720774 226414571932813962 70457082189993))) (.seq (.seq (.w4 210332921546211342 297455590208774082 284650986996698450 79447826237294826) (.w4 44967025583785970 55522646457648390 196827633136371246 194859305588823518)) (.seq (.w4 206535333106881926 196686633786477490 204422316680088838 321239783297189198) (.w4 233420849004743958 34698333234766642 213006706201919974 119979454023139342)))) (.seq (.seq (.seq (.w4 100276897141300550 121111542961340850 74241312371183026 88604005182933874) (.w4 43559195507492686 321239783290506170 193447274824009294 195982929162999170)) (.seq (.w4 194859305505068486 206535333106881926 196405163019798822 36531207370118686) (.w4 317017431177758770 284368781018766362 78603268120840178 64671090027595958))) (.seq (.seq (.w4 122656417035913134 27374281176320778 317160810123430770 196971385837519718) (.w4 321233663014016398 73817927486344454 253126047411280362 124765791537629367)) (.seq (.w4 47078676530764147 282255748344384850 123362647163997018 281976291781680699) (.seq (.w4 90285025372996922 121106582311864406 311523845721235002 71707620817176778) (.w4 62278737382934290 201326366594632106 193870694226534298 206676070501389790))))))) (.seq (.seq (.seq (.seq (.seq (.w4 117310698944006438 87084338324775874 289708899512290697 103656328007456630) (.w4 96337806761200338 119980081107107890 311529330406000626 103940908045895746)) (.seq (.w4 196686637996512654 194859305414230338 98871304838911366 237179655145589374) (.w4 281686102367077282 286049651716063930 195985566116544946 194859305414235590))) (.seq (.seq (.w4 281725032045417862 253823228010764657 37648277010064162 24558706750981130) (.w4 194575833466995382 205412280753528326 121106071264364838 87612078003625531)) (.seq (.w4 47078925613996942 121106582520794450 90003425656905542 98870742082062974) (.w4 82407737507252406 73817927486344454 253126047411280362 27937706845381546)))) (.seq (.seq (.seq (.w4 27521435516207422 231868196896448342 124770249594708014 103659622063703695) (.w4 33012078591942294 211129881264162 27514481778557246 241161462428667250)) (.seq (.w4 284648886877882858 86485667014052230 91269642072294670 88596050743331354) (.w4 43421322762717006 193450143846171862 196965286978197202 101407439962969838))) (.seq (.seq (.w4 117314499813638466 233415377181680578 194859305643349682 78467418443424562) (.w4 78040447046551847 274791288307649114 96337806732369578 44967008434457114)) (.seq (.w4 72559682223802354 105629487410513986 204990888659949939 57213325062543050) (.seq (.w4 93242329171558970 322788887981525070 105485146351667946 78013604570400570) (.w4 62137991315789722 98167385319736574 93065661086632658 122653333242447450)))))) (.seq (.seq (.seq (.seq (.w4 45530349248383054 230036767010661334 36380978100898694 492600553701950) (.w4 24560128445188130 26670460677194422 196970728524423106 100562920649332122)) (.seq (.w4 7107589089727946 270433322614721798 105629753695999394 229194764413504438) (.w4 321235973690558974 73817927259457830 253126047503817194 105061177190686551))) (.seq (.seq (.w4 34693137366850202 205834853994796410 195842187379938714 115863484929608634) (.w4 93247096585389658 96201570247314826 105344408863312618 98554272808635654)) (.seq (.w4 254808197008656786 254843153746168758 282074858067402965 115905832251885594) (.seq (.w4 58619210515547738 125188841350301134 8377043841647842 9219510267224254) (.w4 774457781191650 24559445485223954 14994961361863350 105351280867475506))))) (.seq (.seq (.seq (.w4 11335370212316618 194859305516859594 105485971086579078 121106900155042430) (.w4 87612078003619063 119980145718140054 282252728760599798 88315520788008370)) (.seq (.w4 82404455944489598 253126202138888374 233419431665533966 317017130595587762) (.w4 255515024061143531 56374755099745398 61292879200060934 32975581073049058))) (.seq (.seq (.w4 320678061655524122 233422799032615250 323628992185403363 14847914543219370) (.w4 131950786414846422 102253763432482786 54260570447224326 157421170747311374)) (.seq (.w4 113795530165917062 104644849012381378 155700724034511666 54257495260078570) (.seq (.w4 45530448026208018 45952196630742282 193870694320772834 150527786968719851) (.w4 204850069376926038 211125598093430 223702841218630710 276005842))))))))
def a13 : List (Nat × Nat) := [(1503,5152192591712007851320754473000971),(393,309814782552489176644189962621836529465994127396290589),(1608,1094415467957205800493981622426),(1634,2243800979222314610733220161026052615240020228863848218638),(1810,42540468498607291334759155954225635473),(1658,923326993784381513),(1821,50059040563893071836485943336445647967205236752442),(504,4158295100011559250694112784031758),(2299,2609467614963179296906896680450487578704551983),(2170,175118407285010564608585528854230443626274913791115337),(2105,11374819462797071985309737681078615215046822792172820812287593075185901576)]
noncomputable def s14 := ReplayFast.carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s13,ReplayFast.get4 s13 0) p13).1 a13 = true := by
  simp only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : ReplayFast.Good4 f s13) : ReplayFast.Good4 f s14 := ReplayFast.splice4 h ok13

def p14 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 56367947785118185 270433356866326182 113787915236480418 145735956461197802) (.w4 63692984311422766 209212652361417998 46094179762116186 157421119357388058)) (.seq (.w4 317017448237700486 32300509893664999 29907508931796566 280846105727664466) (.w4 45530521138173370 113795530165912842 208931186149758658 46094179762116186))) (.seq (.seq (.w4 157421119357388058 296367640615523718 204844558948304013 145734719519785678) (.w4 131943115754119658 153201408379914210 323630400765763814 54257495165310910)) (.seq (.w4 206111436865734418 154324572445677234 233419380163158458 256918171858477874) (.w4 88455742863252198 145738421666645822 304774897536532506 4012167358652734)))) (.seq (.seq (.seq (.w4 492604858105898 26811198076551870 52567172177789362 71011488303876922) (.w4 196965235490495662 194859305590265282 55804812930127566 94084774091883790)) (.seq (.w4 303786578088363262 232154005599751330 206111428275538146 201049745044739874) (.w4 204990390355698670 103240622303023482 142503628439721835 19923938918862894))) (.seq (.seq (.w4 6688932927052654 5560382808072290 492591999422794 242569584543072262) (.w4 32159501814530970 29908883321326374 104646416580936018 55804357656119018)) (.seq (.w4 45812605859988750 226242635840423186 45107745924389318 201049745044739810) (.seq (.w4 193870694320776174 210899672593140598 303786578172776794 887013047342786) (.w4 493450941505854 25262836595491510 145736755219464238 56374012222053722)))))) (.seq (.seq (.seq (.seq (.w4 104644307811636698 45253371192483334 45389229474514178 204568302529222370) (.w4 193870694320772690 153196890050595702 258755468378216130 153192960208601426)) (.seq (.w4 323632290620316398 193871836843544922 113795530165917390 204993826329532906) (.w4 4293345981277167 131946148013087902 204425877146770410 105351280864594622))) (.seq (.seq (.w4 113792175896202074 317017139119986370 271984505733291127 45389229489718850) (.w4 193870694320772834 23966994665640226 320671073743078582 26816927663063250)) (.seq (.w4 258331483254882738 195986223316933894 205412310888682950 157421170747311374) (.w4 233419380163155334 317014386027730450 66224707639940786 196824278974011406)))) (.seq (.seq (.seq (.w4 45531530339751390 73397179403273482 15833690326930954 204703804271559842) (.w4 38069931038677946 13581899946460074 70375187349514 3729674441527250)) (.seq (.w4 222576438825648230 283523283135302438 100276064154751234 52715949939298350) (.w4 103234974292976170 205271534673925854 103940916731647698 270433069094213006))) (.seq (.seq (.w4 63685369381983650 233416596975453530 155728318134422450 208932624885160866) (.w4 86911410053650222 154321849332598046 45389229501522362 193870694320772834)) (.seq (.w4 258999931763234498 84240249629641482 212724728778130526 280846105470115938) (.seq (.w4 205553387516134882 63689638484973270 303786578125195966 84516076666555554) (.w4 882511817281674 1062323932302162 145733671399260962 100425984290914406))))))) (.seq (.seq (.seq (.seq (.seq (.w4 95072848719970514 155733798324608186 256357881331915682 201331361755633458) (.w4 104644333495064510 63689982167031302 45389229501515098 206111454046128550)) (.seq (.w4 154324572445677234 135466955851243962 209251337280496434 261701482287140909) (.w4 283234940680732686 103090676316963474 271983264485413194 196823097846335850))) (.seq (.seq (.w4 270430277365601730 45107746041173410 96758679027386090 45812605859988750) (.w4 105346719657559314 204568302529219022 157421136535688786 150491860618122630)) (.seq (.w4 290421391533348710 492750897217730 4014920395980822 94929164623347834) (.w4 225820062503216026 308851504383069862 196824498002140334 53131354741609890)))) (.seq (.seq (.seq (.w4 83669821996598834 303786578089149718 88316908066376866 80016346889266158) (.w4 208508879020033286 204427586492241590 317017108984436418 99579526754438006)) (.seq (.w4 234787555916318274 71229886112062 155726634311155814 101122949843978278) (.w4 235250780024672302 205971034589437814 270430277366257362 45107746041173410))) (.seq (.seq (.w4 45530233266046698 45670713061082378 208509493264324322 157421119352673974) (.w4 135462119708235142 197815212714858178 251184271091899362 290414970557243185)) (.seq (.w4 493575530808194 251150800369819746 60875881026752558 205550239284136586) (.seq (.w4 62279532002219734 53131354710935314 105348300055840014 193870694317627678) (.w4 135462119802473334 148977797699928402 204987624553517346 247880819779639786)))))) (.seq (.seq (.seq (.seq (.w4 64247868443003658 145733692882486970 100425984290914426 226662400278471242) (.w4 148972918712897190 226242597273935410 209212411883230902 194857063530832878)) (.seq (.w4 55804035556247274 44967390655874318 45107745924383994 193870694320772834) (.w4 233416597201293602 323667294760275722 286052971666547165 283801820401176622))) (.seq (.seq (.w4 104644848980139202 206111436865735358 88600165383739058 218325096717160794) (.w4 145736768151028438 233135676188724098 265222694022749466 104644329295386334)) (.seq (.w4 45253371192483334 54256700558214402 55805199468661438 87329374650828046) (.w4 45812605859464446 88598958543275282 201049745044740382 193870694321297074)))) (.seq (.seq (.seq (.w4 18373476290759542 74661982890688526 15270835924042386 19078504717032726) (.w4 308854948787720146 226242597273802534 258329726704752310 195982959141788934)) (.seq (.w4 194859305505068486 45389229468489422 154320023970581106 80012412717960354) (.w4 204427491857728774 156293114905170298 145704552725811542 261990692309639106))) (.seq (.seq (.w4 284224033102042622 232152631187020770 283660434502523166 198796248585144358) (.w4 43559577788944714 103240824084301006 62283461897950686 45531362859354298)) (.seq (.w4 45952196630742282 206111428275538146 154324572445677234 204993826329534906) (.seq (.w4 280701124762575855 47226818529531838 69883389386623874 37648268247892842) (.w4 258077732225221630 0 0 0))))))))
def a14 : List (Nat × Nat) := [(521,135409026934813389413933213),(1784,46405498358957160716541911912836043022076587819146),(2299,510093259611234598256632209438),(1833,89025978621204507845079662955632779761482418179010883523090918492756812457889930365995139374709505042094988091543852619240030225)]
noncomputable def s15 := ReplayFast.carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s14,ReplayFast.get4 s14 0) p14).1 a14 = true := by
  simp only [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : ReplayFast.Good4 f s14) : ReplayFast.Good4 f s15 := ReplayFast.splice4 h ok14

def p15 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 492592041237669 39337320131395586 155730800696820814 75227410990959358) (.w4 211889993436175110 196827637505926126 54257495250376078 45531577569576282)) (.seq (.w4 45952196630742282 154320049741171018 233419380163158458 80012412717966130) (.w4 204427491857728774 290943707962872186 323664257951662862 248473030011453553))) (.seq (.seq (.w4 311807073134642054 205694112100326182 98308329107819402 46094179620947214) (.w4 246370244196631834 45107745924385654 323632320726897018 233419380163150154)) (.seq (.w4 99017478781248306 248480898451706186 774178629288026 23152062034280462) (.w4 153192994459681526 205979190682657438 91274246417880786 303786578088887566)))) (.seq (.seq (.seq (.w4 193871836843540546 204987624281413326 311845465997515242 495705801693237) (.w4 31739449718020014 205972533314527310 270430255899678418 11617111474640290)) (.seq (.w4 103793947252269903 102388483658813486 211882580282646310 208934317102277454) (.w4 205553387626763866 104644333495719638 63689982167031302 46094179670230734))) (.seq (.seq (.w4 246370244196631834 45107745924385654 317017448246214986 48206723762167662) (.w4 204427491857990926 311846213207134586 248473236169883761 251993494554746942)) (.seq (.w4 104647142376808010 246362358535359210 206111428275538146 204427337387415334) (.seq (.w4 103236864172693186 242283934080538502 248480898374111562 774178629288026) (.w4 23152062034280462 153192994459681526 205553387729003342 44968498897819074)))))) (.seq (.seq (.seq (.seq (.w4 246370244196631802 206111428275538146 205412310888677442 233416597044527434) (.w4 311810041002530594 193870694321297074 153167277351183154 223710778428301058)) (.seq (.w4 774917362360638 243827808101269506 131950043385495598 154320599512319970) (.w4 194859305409782202 113786613861389702 101409999981975234 279335853261395634))) (.seq (.seq (.w4 69180140095343209 153195962360470418 27374264241819866 30619283857542002) (.w4 104644247683009462 44968498796497598 45952196613702906 11618361412489506)) (.seq (.w4 232153391419428002 208363228089223394 157421119352673974 279298315298477446) (.w4 317017448182514958 211882580317215175 148979154932275654 311810041002533710)))) (.seq (.seq (.seq (.w4 45389229508070262 193870694320772834 317017448423166242 41166451147509514) (.w4 15276771344187694 155733703966916830 27515499716481370 251468692538327910)) (.seq (.w4 289048436494371545 248475160544219465 24417969265770586 7811396632511122) (.w4 251433989289218306 205975840598333234 196123670948550354 98307920992603038))) (.seq (.seq (.w4 46094179620947214 246370244196631834 45107745924385654 2326972669171426) (.w4 205412280753528326 204987624396751178 311807129119431146 31877258240890815)) (.seq (.w4 10485868478660890 4292495542517782 19076584727314538 155730796330684370) (.seq (.w4 27515499716478162 193590318857126758 194150537211090642 101407616262803746) (.w4 193871836843540546 293617934820251342 145736390297458306 248479476845056330))))))) (.seq (.seq (.seq (.seq (.seq (.w4 24417969265779402 153192994459681426 211890002041572210 226241871424458706) (.w4 195983478924842678 98307036236682694 44968498757436686 246370244196631802)) (.seq (.w4 45107745924385654 2326972669171426 205412280753528326 204987624396751178) (.w4 311807129119431146 284087349889111999 277190341147299886 213996026300405246))) (.seq (.seq (.w4 208369515962507150 283662650725832282 156293733345330994 204422522579125458) (.w4 63685614101272030 45389229501516478 86906767048378994 154320058331367050)) (.seq (.w4 246370647970750906 45107745924385654 156327388744192378 279443996384632141) (.w4 156295446961789790 311807129023352970 135462927068110702 204988861327154010)))) (.seq (.seq (.seq (.w4 104644333681838966 205416038849912326 45531577562503658 45952196630742282) (.w4 206111428275538146 48243690597848754 84516866880508201 84378049409917250)) (.seq (.w4 157421170747311374 80578223096796550 85505147662044298 317014386018949354) (.w4 24106005431129562 25262492998500358 131247090382348758 104644307811633122))) (.seq (.seq (.w4 233416571392034138 270436354703688114 205412280867296674 290553839664532643) (.w4 131240793836421778 243126590508173658 194149875700535594 45531152498496962)) (.seq (.w4 221877454505051402 224408534450247134 48208596370921138 261424594193678770) (.seq (.w4 270436354779057290 205412280867296674 37367098130336931 154460469599339690) (.w4 195839434149399714 261424594193683906 194856969162787978 883083152269754)))))) (.seq (.seq (.seq (.seq (.w4 71229886112062 258755658431135846 154743774238543506 154323309592906914) (.w4 112945951374772606 205412310888686010 45389229495097834 221878566856234722)) (.seq (.w4 204428050236511710 48208596568705950 273107768488923427 99720527156677690) (.w4 252140064558219598 211623806567506 41448442304069650 1760011280385174))) (.seq (.seq (.w4 292807013948525394 195701415633291754 205412310888682946 91270943478716906) (.w4 157421170747311374 224408839392925062 104639793825125850 41347875827819314)) (.seq (.w4 293511410013379729 108441737362082994 103659196934850914 95498037402476866) (.w4 84374312772244878 157421170747311374 80578223096796550 104644561241180542)))) (.seq (.seq (.seq (.w4 41343108413989682 72833765564811429 218642923136158830 262695367602932574) (.w4 18367447238904594 24699444239466978 100276231421887158 56374746731449418)) (.seq (.w4 91270660120319426 270430517715340122 88174547054302626 221880130171242986) (.w4 45389229492737502 85503940639921890 196824570963499242 223140582742334763))) (.seq (.seq (.w4 7389630842864278 114779438411227074 194578848518575482 112520088126690754) (.w4 205412310888678550 233416614326504230 45531075189872802 193870694322341130)) (.seq (.w4 104644561241180542 262723177596920626 99579360312236341 262689737024670050) (.seq (.w4 193447167481940426 45389229506632170 221878566856234722 204428050236511710) (.w4 48208596568705950 110699425638423851 231572178 0))))))))
def a15 : List (Nat × Nat) := [(2299,316951037695018141102853324831),(2053,46588219532436835366664635017477936219797255700606),(342,7600981885362186756169),(1096,4158369386690560743110836058710046),(293,279063612293779587651180170391698903785488),(1866,2286089107756744015789913120109165178318610448),(1766,4594251632316113400000784330334570430178099216)]
noncomputable def s16 := ReplayFast.carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s15,ReplayFast.get4 s15 0) p15).1 a15 = true := by
  simp only [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : ReplayFast.Good4 f s15) : ReplayFast.Good4 f s16 := ReplayFast.splice4 h ok15

def p16 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 312649054305065881 492583379207214 42574398084415494 26818508120987470) (.w4 108720970432184754 195982890518779602 205412310888682950 45389229467048426)) (.seq (.w4 224411841646630626 317014386018944346 262724925609022938 8242280860155929) (.w4 3588808126824478 204425177112182830 261426153376650638 32969065719993734))) (.seq (.seq (.w4 320677172597293850 233422799032615250 87471460756529847 312652369881276546) (.w4 250731912287557122 84378062140933602 206111436865735106 193873868186259834)) (.seq (.w4 224408839413634466 104639793825125850 248654196175217458 8242280860155929) (.w4 3588808126824478 133492619692671022 89306872227629494 135602736923482934)))) (.seq (.seq (.seq (.w4 218784012834643646 205414617215473038 87893136400914922 206111436865734934) (.w4 154321776350400890 102814681806347526 221878657112935066 196971789464569178)) (.seq (.w4 52996783886669490 299563731958828618 103794728832794966 42157284002431066) (.w4 70388110917750 19359270916260918 205553387659133930 233419105361663374))) (.seq (.seq (.w4 45389229468485982 196968886115833570 104644561241180402 261423103742907866) (.w4 317017139083156778 299427147587296155 71229886103786 100284761218678886)) (.seq (.w4 307450515911675918 205414617215078026 196824570963499242 82267008506469638) (.seq (.w4 23714273252775759 195986253310001258 194859305421837766 40718028545398150) (.w4 34839119027438462 70375226016910 146438535638352978 3314858001899566)))))) (.seq (.seq (.seq (.seq (.w4 205553013945603806 195701415542068950 105485532991133118 3204503098951970) (.w4 6125158092447121 31462510314463990 24982147710131678 23720857447369582)) (.seq (.w4 41025126064390338 492750882800818 3729665848049670 205979022984544358) (.w4 205130801480668538 195982924868032214 105484403449599430 196968886051347718))) (.seq (.seq (.w4 205412310888677810 262694109270442746 100277068997272098 264664266484818550) (.w4 196828225869908210 206111436865735006 317014386009117050 151055983046366898)) (.seq (.w4 102950230913129458 24004948049068374 3588928359694350 243133483820720598) (.w4 307443626784136546 54260286980429198 206111436865735006 224408534450246010)))) (.seq (.seq (.seq (.w4 82267068552910514 193871836843540914 248619179148383950 310441389398498602) (.w4 227081799515965877 45530448023065978 157421119357388042 31456071086216582)) (.seq (.w4 23157907493951846 42292867266183282 70375187088042 38633623853270110) (.w4 289856392911457982 310400445525460798 89304342319399674 193449963505650122))) (.seq (.seq (.w4 205834854005806466 195982929164047770 205412310888682950 45389229501520362) (.w4 221878566856234722 204428050236511710 48208596568705950 262689741236931418)) (.seq (.w4 318141878290062234 264657665179589374 209914003441525290 45389229495092742) (.seq (.w4 80578128547485410 85505611480240418 317014386018949354 144578991975372250) (.w4 265510572655977002 70388088242294 19359270916260918 45530233388336106))))))) (.seq (.seq (.seq (.seq (.seq (.w4 224410729295447306 196824570963494234 262694500060695386 248622447774995846) (.w4 295198761084950351 89305278834482026 153338181596547530 81419319401846138)) (.seq (.w4 206111436865735202 196968886149779834 104644561241180402 7388745212204506) (.w4 299426872938529202 774917327881274 3588937046097922 258748039450927798))) (.seq (.seq (.w4 205414617224645438 193873868156115434 87435045057926562 89307318904096454) (.w4 87893071968410422 45389229473597718 221878566856234722 204428050236511710)) (.seq (.w4 42433642489681370 35262607104738342 15270835864407822 209918414349995762) (.w4 105490764310316758 195842152985335474 194859305505068482 233419393122640690)))) (.seq (.seq (.seq (.w4 262726415914173786 233422798889618449 312649637163667746 250732608072256338) (.w4 80581354017064418 84378130989779322 45531259969541518 194574381764117770)) (.seq (.w4 221880667145964030 204422673045851038 194856968983878918 11901463092896562) (.w4 231584797929311818 84378049245684034 206111436865735402 154321115030950266))) (.seq (.seq (.w4 196828225878952314 221880667145964030 204427212938087326 352583567508826) (.w4 7389493416624790 99012132437172278 323493193684945658 196123670866365566)) (.seq (.w4 84378392955264518 157421170747311374 95211515845088646 204428050344908962) (.seq (.w4 260259576839736222 69035713223792186 126039721777896066 495680039354482) (.w4 132646261780062642 194156636064782038 87892960399398306 41307228125858058)))))) (.seq (.seq (.seq (.seq (.w4 80580288839490026 323488138580396382 195837617396189774 154321260963109674) (.w4 206111436865735402 211883194444878202 224411936195943722 206679304697616050)) (.seq (.w4 132689941658273114 71011325008220529 98871107202646354 194153646767416298) (.w4 196968886151615930 104644561241180538 41307228317357530 48207299437991814))) (.seq (.seq (.w4 317017139083155946 101683224042966715 13159614458430046 24418686522032130) (.w4 50458480555000470 12034681017142062 194856964830989126 134621392831321530)) (.seq (.w4 23996447262608190 3595873321814898 135883670855295302 281407724232706078) (.w4 87470919607585594 197812585064104486 288445590814268390 41307228197428926)))) (.seq (.seq (.seq (.w4 211882893705284094 205972434645490986 195982890507900626 205412310888682950) (.w4 84375077109570026 61293673751710146 206111436865735402 196968886149779834)) (.seq (.w4 104644561241180402 154355311563318066 222154870580904017 250727269597779802) (.w4 108445594307335670 255932589389455290 108723100710799442 194859305598520458))) (.seq (.seq (.w4 222191768801056134 263538800523153393 149536766284339078 100423677851672558) (.w4 148130778608240610 197812589423565066 299561361253010306 71711675507346074)) (.seq (.w4 45531075088288094 193870694322341130 85500483228080290 317014386018949354) (.seq (.w4 16791723370681818 14989687133765638 223702841215746766 194859305542549550) (.w4 215932671084664198 41589244470952830 103090933945270294 245468014))))))))
def a16 : List (Nat × Nat) := [(2221,4158295100010526210507986912288782),(2260,30907836961874854747785073297019215889),(911,97919373769397872232836341335499797520239214279202666408411996202),(1754,164642454892474985007456194867399212686581570900402234),(1096,507604382989726088796922306590),(1578,2905957294207499153973238022649538650692517668143174500368),(2043,34065260603724985022348008239390900241),(1438,31904960790240242269184679757394436113),(1872,1557158409953923178270687517121936751432686173830680756257)]
noncomputable def s17 := ReplayFast.carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s16,ReplayFast.get4 s16 0) p16).1 a16 = true := by
  simp only [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : ReplayFast.Good4 f s16) : ReplayFast.Good4 f s17 := ReplayFast.splice4 h ok16

def p17 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 101549942851569181 52712174608520634 775260096010118 232436339375544638) (.w4 59322657397610574 103092518861080618 285633143059320774 196824502072182534)) (.seq (.w4 104644307811636702 198092535502018154 285666635152823930 36944864188629665) (.w4 195983234115896350 32862329354425798 31601976577557558 493326416413574))) (.seq (.seq (.w4 205977356800303202 270430255899678418 211886557404272034 154464047211022994) (.w4 215934535093658042 41589244470952830 103090929650302998 101549942657452910)) (.seq (.w4 52712174608520634 102387649373116294 205550243549092750 204675067784402650) (.w4 103091483737000798 31737268075430558 774788508615738 3448177990369282)))) (.seq (.seq (.seq (.w4 192605109181291658 99859293343128898 48070702278054182 205973834805088494) (.w4 303785040639891154 194859305590265282 206679304705611142 211886475698964722)) (.seq (.w4 50740362549627538 147460849512552550 273243150078646265 71122549014550) (.w4 127020082488607394 196123670947365206 314866263441872774 147429225761934130))) (.seq (.seq (.w4 289567530473818994 4011020565807118 43143567381692522 211881991853641882) (.w4 211618447593578 19774667268358606 25262836613978326 149819568351150126)) (.seq (.w4 99854968360870442 264664545807501970 270433008860988890 54256202475312546) (.seq (.w4 44968498800954142 45952196636247290 222162902214183154 104645171100981410) (.w4 81840552478053850 45389229475826014 193870694320772834 154327926963771882)))))) (.seq (.seq (.seq (.seq (.w4 16255186363124283 223703287883826218 13447380503724594 13722586094305898) (.w4 24418690816999430 50739852453937810 12034732556487474 194857321323891526)) (.seq (.w4 130962218134083006 303785873793550418 291679598096059903 126038029554060931) (.w4 243126581765934722 1618938565037758 132367582974640690 289992345948854982))) (.seq (.seq (.w4 130960216566596950 270433008867937938 86908399285376418 45812605860513054) (.w4 80578519435248914 221879430265899390 196824570982110686 84374621844473178)) (.seq (.w4 206111436865734418 233419040901371570 92152580215218994 244110902480670921) (.w4 4433873099234802 101122997102379250 84234056198721702 41736084942822214)))) (.seq (.seq (.seq (.w4 290278815849450250 16819291675761662 22448580758275166 211129860292866) (.w4 291678558437048334 197807143529420702 251294145027706894 48070702137417658)) (.seq (.w4 204988805524293714 205694112222090974 195842153019542410 87893514519778758) (.w4 101269399716956402 222156936665956690 224411936195940642 55803885342493598))) (.seq (.seq (.w4 45530521034230038 157421119357388042 194860323532248454 24382949363753778) (.w4 19780036214195250 289996967211372566 194859305545568554 196968886176126670)) (.seq (.w4 55808420742109418 45530521034230038 157421119357388042 207379357348500870) (.seq (.w4 87896465121937094 206111436865734350 22488730228823730 303228575934388137) (.w4 34833677301908114 211121265246890 38915116009979906 149538149111235662))))))) (.seq (.seq (.seq (.seq (.seq (.w4 258893075995626250 205547786885341154 195701415542068950 233419109656761790) (.w4 206111436865735358 7391808442667386 205412280753528326 196828225868995326)) (.seq (.w4 48209360917170638 204427212938087326 38078744305639395 4292499838010334) (.w4 320674930717556842 192318235526498742 243126706493262674 194575859232346274))) (.seq (.seq (.w4 45389229498374634 196968886115833570 104644561241180402 11901914915345882) (.w4 194858949105884678 24391535003378482 19780036214195250 194859305553694790)) (.seq (.w4 151895503270253958 21048485868274286 239607500350888266 19499364384571850) (.w4 9218986271902558 16959934917836970 70375198884230 23996478351933458)))) (.seq (.seq (.seq (.w4 25128060522791610 205130801480536122 196123666651354826 270427309371624254) (.w4 34733243937002914 19774362325950561 193871836843546458 41735169172018894)) (.seq (.w4 37648268407415586 211121265247198 38633628148630614 102952404139708482) (.w4 205694112052740754 195842187379676890 270427309543200194 279053523721852322))) (.seq (.seq (.w4 21744614118202865 227784898415235074 316454747353714614 22316145506714166) (.w4 37656179460342690 633325152830434 24418703723921422 205412628655447802)) (.seq (.w4 194856990611936978 96758966899643838 211853620204345926 34664216213265326) (.seq (.w4 87475957642370810 241159723012791038 289992345948855270 9086331949483350) (.w4 11900214068847338 194572187111721530 87896830164147718 45952196630743786)))))) (.seq (.seq (.seq (.seq (.w4 206533657920997706 154325435662538482 104645171100981410 81840552478053850) (.w4 45389229475826014 193870694320772834 287641512808356330 218073895730872437)) (.seq (.w4 104216473070273562 225535752961330958 95498213633497238 194575859232347870) (.w4 71712019003284998 221879430073092546 81840552530614506 45389229475826014))) (.seq (.seq (.w4 193870694320772834 317020463332923882 154324667056200902 273213408519460314) (.w4 133496948759397246 247212869448174374 103091019860872938 289568634277790710)) (.seq (.w4 211121298408626 38774365636984834 99720041851323466 82263752943535922) (.w4 204993779085023110 194575859232478922 44971608453879226 224412704873448698)))) (.seq (.seq (.seq (.w4 63686288389899826 157421170747311374 303785985558517126 196826087137937922) (.w4 204427212740303010 317017950776788314 14989686338723822 194859305531932718)) (.seq (.w4 314450265848092038 283378860562128058 194859305701415782 221879430056056526) (.w4 81840552530614506 45389229475826014 193870694320772834 259177355618884074))) (.seq (.seq (.w4 48208596417189342 287606732074192626 236792097637180167 3315077182461270) (.w4 4012167352096602 492591969010526 39337319848804358 19774796118557778)) (.seq (.w4 135607036230041646 98871120088337234 88320146335795982 315467227165822874) (.seq (.w4 259170835939135218 154325435855343354 205553009650636510 194156636064782038) (.w4 195982929164047770 205412310888682950 87893136370113002 154355229827598614))))))))
def a17 : List (Nat × Nat) := [(266,28580998367324123350485670924598255628),(64,10396137263830109807138969106621600425233832453734190285045789),(159,102855887441362238556795709972284536934091470568241781107424043050),(246,796703858065823335222326314922352922409006724778203650943009544217160049282392076),(1681,196021753290993005412304331983503724093457),(1771,381671340473088000013914629747457891191291499435245683),(1096,1843485918194491991280759854600928926231307030612148997842181223071748)]
noncomputable def s18 := ReplayFast.carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s17,ReplayFast.get4 s17 0) p17).1 a17 = true := by
  simp only [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : ReplayFast.Good4 f s17) : ReplayFast.Good4 f s18 := ReplayFast.splice4 h ok17

def p18 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 157421170848761097 80578223096796550 317014386018949354 240560262521624026) (.w4 88321417805765650 114774911641127266 323491583098291414 303787772152712210)) (.seq (.w4 81418090950105578 157421170747311374 80578223096796550 317014386018949354) (.w4 154321879399470554 89581715834440723 43841048468984110 152496720195948842))) (.seq (.seq (.w4 105625944062892194 196824570982107518 4293345976551523 132786183486636938) (.w4 250732977546660738 194150537211090642 84375077276423586 157421170747311374)) (.seq (.w4 85501342113142150 30893208026683626 221875874066405254 196827388369110362) (.w4 250763729603991218 84515557113142121 45531530416036606 193870694322341130)))) (.seq (.seq (.seq (.w4 104645093791439082 245066688382965214 218784077365316390 211881609461963626) (.w4 233422395194549226 45531075085011646 193870694322341130 154321879538014370)) (.seq (.w4 104644561241180542 75542318084334386 131237710042178457 102389587484155914) (.w4 211465556028100722 154464115868639282 303785019014317262 84379247653754266))) (.seq (.seq (.w4 45389229501516054 80010630118967502 157421170747049222 196968886161577350) (.w4 108724419284502770 104644561241180542 288618875454300978 23292163883991721)) (.seq (.w4 9085545914901402 102953477883101522 88315705504631130 288586938120604002) (.seq (.w4 196123670945931706 233419393123556870 45389229495093950 221878566856234722) (.w4 154321879429617118 204428050241096722 48208596568705950 77871823407090538)))))) (.seq (.seq (.seq (.seq (.w4 152210735494399918 17944762278019746 304768751171207170 146582009080123366) (.w4 89307718346414738 249884205982484938 195982890610002806 91270660155053510)) (.seq (.w4 44968047785870606 45107745924383994 80578515094542050 43559573444172010) (.w4 108727687751468242 193871836843540914 323491583082960590 221877359922192394))) (.seq (.seq (.w4 196827388369110362 128319709553170098 88321417805759101 15273932575672674) (.w4 194859305588820826 45531530490353358 193870694322341130 75508800185239794)) (.seq (.w4 288592092052260046 104639793825123258 317017431143683550 289994165794607394) (.w4 211881609630391230 104645093706507242 34665457544664542 132366719571795130)))) (.seq (.seq (.seq (.w4 207379199581425818 283242096118929162 289997014390868430 211881609461960254) (.w4 193445982263124970 233419071000745678 81841531775813394 157421170747311374)) (.seq (.w4 80578223096796550 317014386018949354 154321879399470554 43283242770074642) (.w4 249883557463138986 105626802998546330 233419131231998242 317014385873459362))) (.seq (.seq (.w4 23965268088264158 248472742216795318 154462479498937078 245096906590195950) (.w4 95211657782959078 323634304965347706 195982890507897690 81841531764282822)) (.seq (.w4 157421170747311374 80578223096796550 303785315337046850 224408508749126122) (.seq (.w4 317014386018944346 280144796449347034 154463815235868550 60875846495439226) (.w4 299568555138947230 194575502700645018 45531259768604662 193870694322341130))))))) (.seq (.seq (.seq (.seq (.seq (.w4 224408384234789026 105348016643184306 28227004218777371 307441045553090582) (.w4 193446188423387830 206111436865734922 80578223096795514 204428050240307530)) (.seq (.w4 148134755809692574 2324335491091474 205412280753528326 48209713070149922) (.w4 290942157582050098 95215376974152446 84658313160891222 131241025891540762))) (.seq (.seq (.w4 45389229498370018 196968886115833570 104644561241180402 270427154786620890) (.w4 11617111474640290 233422799134067850 62566615296610594 211460681397640542)) (.seq (.w4 154743378938497482 105624822933295398 233422395220369178 45389229501516054) (.w4 80010630118967502 157421170747049222 196828225982633350 317014385873459362)))) (.seq (.seq (.seq (.w4 154321750695941598 492798386020123 309983455649267738 73428934656030) (.w4 295205749009353554 194575502738790066 270427154817550786 11617111474640290)) (.seq (.w4 101973447857184835 73038092632094 3591552825622730 108727292663369362) (.w4 2324850946155502 11617111475559942 84521728861211086 112950383681542910))) (.seq (.seq (.w4 196828225865322786 48208600665888930 204427491857990926 303788991998792058) (.w4 37788137226871602 152497798381117822 148133579015393302 45531259870847042)) (.seq (.w4 80577016196302090 270427154925033706 11617111474640290 243128720782855306) (.seq (.w4 303790417891363278 317014385873459362 16791813710484958 12455381551349766) (.w4 102390858836676630 239327210745431770 89306945279432570 193446828246763810)))))) (.seq (.seq (.seq (.seq (.w4 270433021850358138 206538532846769570 154497719692889226 144889259297938193) (.w4 152489779646235318 70019986652859218 90009696272714166 154460722906466682)) (.seq (.w4 96056477633155242 88321641001323182 280142688819284322 303785315328393546) (.w4 196123670946321806 233419393123556870 53131084139793086 45389229501516042))) (.seq (.seq (.w4 80010630118967502 157421170747049222 80578223096796550 317014386018949354) (.w4 154321750550451674 239330771282462987 290133731803988698 216102926654309786)) (.seq (.w4 72412497923211266 255089989776114866 41875521152814090 245100776368832838) (.w4 110693146596672270 292807013948923582 194575850539917326 194859305590134206)))) (.seq (.seq (.seq (.w4 81841531736233678 206111436865735202 224408384231903610 88174546957440474) (.w4 312232584018069994 221875135248141490 204427212740298074 108403401662997298)) (.seq (.w4 111115625058869110 26951695037964366 30610753861916542 270430573826480006) (.w4 62283461991798178 157421170747311374 104639793825125766 154324894605058866))) (.seq (.seq (.w4 85366427462371594 309130806050360330 105344469083554262 108438580824016039) (.w4 207942385955575686 194148643042042194 87893136528184730 157421170747311374)) (.seq (.w4 80578223096796550 317014386018949354 11474814777497050 110690947287385255) (.seq (.w4 111120074863741962 71712873609233574 206111436865735106 196968886149779834) (.w4 104644561241180402 41906058367410994 0 0))))))))
def a18 : List (Nat × Nat) := [(1096,7563894733631409168414),(578,7564029850419611836489),(81,4158295105451836245546620934496272),(297,2810172958627152295417222009514040251413422096)]
noncomputable def s19 := ReplayFast.carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s18,ReplayFast.get4 s18 0) p18).1 a18 = true := by
  simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : ReplayFast.Good4 f s18) : ReplayFast.Good4 f s19 := ReplayFast.splice4 h ok18

def p19 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 105344494711542049 29909776441574567 299426271634063386 1477810234786722) (.w4 24558706750980906 26670220068848310 205553005365894798 7816915823171290)) (.seq (.w4 205412280753528326 24700281796075151 25263429300983486 28540510983487914) (.w4 11330301993099341 283377838449825670 111113116890504022 41872836619345550))) (.seq (.seq (.w4 205412310888677702 45531259748030954 193870694322341130 224408384234789026) (.w4 196831051976218290 11507774455350618 85366815351443121 45389229495096718)) (.seq (.w4 221878566856234722 204428050236511710 35643047935806366 35959718951717782) (.w4 323626823018151938 205271882583442278 194572749676156626 150766124431119806)))) (.seq (.seq (.seq (.w4 61858487694722662 34554177997706942 4012085756237878 24701660442329110) (.w4 251292830761026230 276909811170869906 205972434526601650 194575850631402874)) (.seq (.w4 81840750184306114 157421170747311374 196828225869777730 312230797290441214) (.w4 204427212740303010 205412280753528326 3590100908016611 14989313683554966))) (.seq (.seq (.w4 34977829488365626 41874082275852510 195978041397682858 45531259907413446) (.w4 221877454505051402 204428050236511710 81418108223163294 270427154807849290)) (.seq (.w4 205412280867296674 130218639937966370 300123791317338050 90001625951445314) (.seq (.w4 211880398244612474 194575502860032918 45389229498370398 196968886115833570) (.w4 104644561241180402 71002417254962650 317017139154452546 11474814923904390)))))) (.seq (.seq (.seq (.seq (.w4 19780108006556838 103800243737264174 205553387706588282 270433008878950102) (.w4 84374312746161570 206111436865735106 196968886149779834 104644561241180402)) (.seq (.w4 81418108223169330 41874112228032842 4117640030784362 223710963002180518) (.w4 130218519859631822 132364675219134622 71003533999019698 2322522931659830))) (.seq (.seq (.w4 154324924666945030 317017139119980870 56930296430628531 20055498083471298) (.w4 92397307309654522 23300912908536574 101128473207965382 84238626169883474)) (.seq (.w4 33004102844746166 197806859875189418 70392600533802 85360192316710918) (.w4 276907474415714426 102246376149556118 194156636064782034 233419109656761754)))) (.seq (.seq (.seq (.w4 81840470910634334 45389229508069070 196968886115833570 104644561241180402) (.w4 81419731582391770 317017139154452546 11470459827066246 238237422869221666)) (.seq (.w4 211881222899441741 191896795902283979 35545675696117674 35958550716416922) (.w4 70383776891562 38633623853663318 95211202453114946 90146976332188026))) (.seq (.seq (.w4 204988565002191070 205834854005806794 195982929164047770 193871836843546054) (.w4 266596401480537806 21181647073771650 633320849736294 24981615023030954)) (.seq (.w4 141796122685542482 193869014816720606 196123670947370366 35537346517504106) (.seq (.w4 70392399987770 61860781187334266 105485653149158226 147851060158861514) (.w4 283377164325291326 205553366144587458 87892462182143706 88456700510669042))))))) (.seq (.seq (.seq (.seq (.seq (.w4 37932792750346254 205414617036423498 81416987092391330 98311142336958754) (.w4 157421170747311374 48209360995030406 204427212938087326 151225337012462115)) (.seq (.w4 144617151763123838 41870560402676338 11470176178735074 233419393123556870) (.w4 45389229508069826 221878566856234722 204428050236511710 48208596568705950))) (.seq (.seq (.w4 317117096826048802 99437501866509158 194150867862883066 48209713260202910) (.w4 11472590083263298 156854948117389367 221879773628670634 196971789464569178)) (.seq (.w4 11472590033983154 41909296859644234 231584741863002481 90003893694176174) (.w4 248478501768595834 195701759139324910 45389229508072894 83669839176993190)))) (.seq (.seq (.seq (.w4 204427491858253078 206679304694862202 130221401680183626 104366006894271610) (.w4 4012305052671934 32580730702202034 211881222903890834 194572749676156626)) (.seq (.w4 71712873702823358 206111436865735106 194859305409778042 102809089769674118) (.w4 11478959415037618 196968886112946442 196824570963499242 39445721897305434))) (.seq (.seq (.w4 313353196795659034 249323528113820018 85360033388372290 205690753489898422) (.w4 195701424121124570 98307710666479038 46094179620947214 45670713061082394)) (.seq (.w4 206538180625503970 80578223096796914 317014386018949354 11472589984437722) (.seq (.w4 95530279923024202 317156218626187321 211884903689818382 233422798948603278) (.w4 11472590033978714 95495095550935370 301673896780668987 4017054995122522)))))) (.seq (.seq (.seq (.seq (.w4 194150485711331334 45530198911687146 193870694322341130 11611192923588850) (.w4 95491663745589302 196828225878952314 104645093878467070 48208828385141554)) (.seq (.w4 4019743780671155 301675378282797910 205550252195781702 45531259907413390) (.w4 80577016196302090 270427154752407818 11617111474640290 95210188768878646))) (.seq (.seq (.w4 224411936195944506 317014386018944346 132754676504925658 84234550102794934) (.w4 85360192356163390 290130403200409658 194859305588425030 45530198911686350)) (.seq (.w4 193870694322341130 224408384234789026 196831051976218290 11509999199126874) (.w4 102390433399250793 4011355776156218 24567279505571858 61010407802602166)))) (.seq (.seq (.seq (.w4 251287251646613942 276905572010496222 74802045938630878 114353888751585366) (.w4 90011152444628318 43283243822025362 303788141606536414 196123670946321806)) (.seq (.w4 233419393123556870 81840470910634334 45389229508069070 221878566856234722) (.w4 204428050236511710 48208596568705950 105625969792977730 249739644911583558))) (.seq (.seq (.w4 211129883100074 227080051281955646 149819529748881878 88180847852723626) (.w4 30611733155744034 205694112211342714 194856990601055114 206111436865735106)) (.seq (.w4 196968886149779834 196827616113920242 140529287775060298 317014385839246266) (.seq (.w4 233416219037074778 90010025908080930 98307594682304890 157421170747311374) (.w4 221878657112937862 196971789464569178 80610619904300722 0))))))))
def a19 : List (Nat × Nat) := [(202,3772845136712442879237874327437323),(253,628912229826456441225021227039),(269,1806559109911962684603973586114547205468725262),(1074,628912229826388874035531612191),(81,7563894733633489739849),(676,7563894733633288413257),(572,61964348067196725216682057)]
noncomputable def s20 := ReplayFast.carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s19,ReplayFast.get4 s19 0) p19).1 a19 = true := by
  simp only [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : ReplayFast.Good4 f s19) : ReplayFast.Good4 f s20 := ReplayFast.splice4 h ok19

def p20 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 304734306678931781 149819529563144306 89304583121862966 156859174310971850) (.w4 45531362809807614 221877454505051402 114771492811118046 140528841134637278)) (.seq (.w4 233416317756181434 95212005472142682 193875564804775430 4123816214206158) (.w4 156852680475213842 276901474571322002 264519255497314466 237360240264022526))) (.seq (.seq (.w4 11613301801156830 105627773624192190 154321750581379398 81840320713922722) (.w4 204427491857990926 195982963524833658 194859305505068486 233419393122640690)) (.seq (.w4 192180208084358619 215260155278336586 117306163370068846 260725347810740198) (.w4 103940908045895742 205412280753528326 196686633786480074 233416391042862530)))) (.seq (.seq (.seq (.w4 45530280504266006 204990158416977818 299882641936556850 308711376823061841) (.w4 219765168018098258 196545891914678610 107040130696549838 117873902233131498)) (.seq (.w4 317014957111182854 215267584666998234 318140787217766094 219765249622476882) (.w4 48206169669444166 194859305522501494 196545892011414918 107040130696549838))) (.seq (.seq (.w4 117873902233131498 55804070138025434 85641826410988891 299844799028725730) (.w4 55805336903032050 196968353658373390 196405163104471966 107040130696549918)) (.seq (.w4 105348265769507306 299886077910256918 71285477119690737 273244958326464594) (.seq (.w4 90144218903158882 32584424373813262 252134275091202966 117305059535029074) (.w4 193869027752221938 196264408435725730 123925360896579026 124207956776526266)))))) (.seq (.seq (.seq (.seq (.w4 317017199141918402 215541036719645002 82270843824572550 52289970733649370) (.w4 70915356985682 257761785846897922 55530368835060262 53974224838003238)) (.seq (.w4 119988130132461066 121112586656490322 196264373989873030 204987942281090514) (.w4 19390186108554674 88179181333317053 124765787093928226 37509317628725014))) (.seq (.seq (.w4 1618938571982102 219765249578174006 74944179364504478 270430620798356314) (.w4 196264696196830626 124204099979122130 56366959781549762 228769492818693398)) (.seq (.w4 70383798911090 103654124423807902 81565653244643582 54396686411957502) (.w4 103796597092983366 15279726531120466 193449963619418874 195981756647282386)))) (.seq (.seq (.seq (.w4 193871836843546054 80718947676395214 56369128816053706 211881884310506774) (.w4 299850120305640718 107034032010497474 88495819301918170 290982228294962589)) (.seq (.w4 88174014383725278 81983394683750690 44967025576314646 55522646407184810) (.w4 90152151874211154 88457207320479062 103232667891728726 194859305591049098))) (.seq (.seq (.w4 196545892011414918 107040130696549838 204987942290659818 196825142283013398) (.w4 211889190083560718 215267584515089202 122627135099044178 318144752525843170)) (.seq (.w4 82263753011432194 46092672136973786 56083938515682558 320817811409143338) (.seq (.w4 48205336463346050 123366005757118018 205832174034034786 205412280753528326) (.w4 123925352306775498 206680124952748474 317017448323550666 71849281944592715))))))) (.seq (.seq (.seq (.seq (.seq (.w4 100283979577106230 218082197983791966 32580743590386450 290975725802556274) (.w4 205975780309804014 196965286978197202 11620113591634846 299841289874115846)) (.seq (.w4 205412280753528326 196831052096146402 248473089320782698 41026040863720582) (.w4 32300247862673422 292948245439650390 193446798276102998 195982924868031874))) (.seq (.seq (.w4 61292831899454386 284642959687354346 204427212833754570 72412575415604690) (.w4 299841289874115846 205412280753528326 309976588210211810 303791543212117442)) (.seq (.w4 31736593535241047 33003149604102902 493442351169674 4011020565807126) (.w4 243827808100745338 121113209513508910 56931425851476822 54256490248079338)))) (.seq (.seq (.seq (.w4 205553340448048398 196264438415038166 204987942281352658 117306906400588106) (.w4 270436234304751586 107037128579552674 123928818231613930 102149503156032986)) (.seq (.w4 31739415336779801 6828437786272502 28217898632020906 211129855317514) (.w4 4292616019968002 243830861822361706 119982245729993174 88037894116673106))) (.seq (.seq (.w4 71847860090111486 264941068549294062 309976588087920886 205553340278704138) (.w4 196264365400594134 124210104275899858 117305050977081026 270436234304751586)) (.seq (.w4 107037128579552674 310015509281708522 496388701494165 23154978316819726) (.seq (.w4 15270831587795794 7816915823168346 193871836843543986 45530447999211214) (.w4 196968370688827290 42433084162283186 25269820212314214 99018273073758634)))))) (.seq (.seq (.seq (.seq (.w4 32440001839702058 64253825388714582 54261017055135830 196968353658373390) (.w4 124206831578188702 73114566302963394 123356646928092498 195982937582543466)) (.seq (.w4 71005643013426626 194859305686859842 233416390951245190 320501161795593010) (.w4 103796919248166226 248478789797219802 774178602812514 24559445485223954))) (.seq (.seq (.w4 15270831404417718 196123670955494234 2325263272709578 270430848420875234) (.w4 23192769891866018 19918076453391661 4019357300228806 32580734997169294)) (.seq (.w4 124766946891334550 79588709916416526 45812489938470770 62418448369779982) (.w4 283376824794416874 220045809696705906 14992204013439006 309978082648723658)))) (.seq (.seq (.seq (.w4 2322522958793990 195701750549651786 194859305590265282 303785650524984710) (.w4 196825167990950882 291367758788630210 308852225780941362 318843900207505482)) (.seq (.w4 117305059564653906 107036853703875826 71714239371876842 204987942363268366) (.w4 125332735787603422 303785650402825658 196827375681998102 99437901141812071))) (.seq (.seq (.w4 39477074059403998 70392366956702 103653269699362930 121112586922697626) (.w4 115907051991795382 55804589738493514 284642959687355070 194857063625069958)) (.seq (.w4 72552440938173910 117305059651161578 117873902233132274 123925352306775498) (.seq (.w4 317017199131828666 207526850878347754 103659652092201862 119986425022841366) (.w4 308992851731619078 225569696015390986 0 0))))))))
def a20 : List (Nat × Nat) := [(1398,923326993851490377),(1501,11115268074438250318399225498705950),(596,3347341434257239544659795242427436644636737733195371274352),(2234,2981831162169363469773291814789131),(106,16991562357787496297150971555232219658650879377419),(1390,7563894723737683763273),(506,579417902733625155480254488606),(1602,419230719650597173461127329350709886443140628465357047371959119397875208289639577633081233108519427883721629504989295164416533839949948623323140)]
noncomputable def s21 := ReplayFast.carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s20,ReplayFast.get4 s20 0) p20).1 a20 = true := by
  simp only [s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : ReplayFast.Good4 f s20) : ReplayFast.Good4 f s21 := ReplayFast.splice4 h ok20

def p21 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 45248547838302473 71848671838143766 88319682486274030 11898886984894710) (.w4 204427118396378374 205553370427889374 194856990517040854 196686633786480074)) (.seq (.w4 233416391042862530 195699302417370570 71328396821204246 23722133224626497) (.w4 16819192898329170 774603816632690 3729674437984262 1627781885263974))) (.seq (.seq (.w4 194575489853885778 15277995570959810 193871836843543922 80959638649509582) (.w4 13027990914930442 45531066681592270 239893515089151254 74944991080023558)) (.seq (.w4 321102340091873370 101542460882356586 196264438498399922 303785650516596178) (.w4 204987942315559906 196824974682295786 301638210775491378 304775760558228530)))) (.seq (.seq (.seq (.w4 194856977715895558 123362380912856034 84800343541090282 124771005523723315) (.w4 121106896087098278 196262089203450930 303785650516596178 195699302443846626)) (.seq (.w4 84796512249908502 284642959677654802 317017448323550666 889370879530462) (.w4 71229886112062 261420350922621030 196824643988035250 194859305414498794))) (.seq (.seq (.w4 239928501959074610 118719456642534873 212725523364644474 103800222198734926) (.w4 64256089021679362 239890744790811990 88885145016408038 55803786662716290)) (.seq (.w4 45531212495914770 103237186413729370 205694112222353118 196261621003127690) (.seq (.w4 303785650516596178 124207140850437090 117873618766337730 196831051945151922) (.w4 103803553902725482 124763803025081250 117311115593188026 37791711512568742)))))) (.seq (.seq (.seq (.seq (.w4 205412280753528326 123925352306775498 124207956776526266 117873618766337730) (.w4 196831051945151922 211846258699733354 75227995049499806 301680605546479630)) (.seq (.w4 194153268842138886 123925352306775498 124207956776526266 117873618766337730) (.w4 119981296607104434 290734473377023026 278880174628998537 211116978144342))) (.seq (.seq (.w4 115898290205819802 219771013425335174 45248500580419126 63544923960574162) (.w4 48071642917965062 73262734056687698 84796971731717458 205550698844458418)) (.seq (.w4 194859305504413398 196545892011414918 303785650516858318 204987942315559906) (.w4 317017199214398954 231585953099712491 74101180363638786 121111074870599846)))) (.seq (.seq (.seq (.w4 103794831932328786 7115972683832982 301679944127291434 28217898658235490) (.w4 4011020566331406 1625922150269050 196686638079219378 204987942381096386)) (.seq (.w4 194859305409777130 107031214420333958 300407044441801827 117312017430815382) (.w4 323632320638427486 123925360896710322 125332989115965882 39480527042969930))) (.seq (.seq (.w4 317018315905894378 94934309198075354 86767348336106142 281829081798739222) (.w4 196686638081836726 213113587564087774 34833690451714474 70375187350526)) (.seq (.w4 313352127348277370 296050478774291718 123361023584045818 119987915198105270) (.seq (.w4 125328908792169570 205834849709790650 123922551986525594 124207956776526266) (.w4 195740336534918618 43277750576022377 205553361848697686 71315881268950))))))) (.seq (.seq (.seq (.seq (.seq (.w4 4292517047894118 103794840435984363 67730855986140866 17525560427875150) (.w4 103091011274082238 318143541437208706 205266960394421454 102251757625349530)) (.seq (.w4 266769006558380566 14848666441285658 270427116088530610 194153281747097294) (.w4 304767140555194602 260716564505892258 233416390771019014 196262024737525194))) (.seq (.seq (.w4 196825159366546898 22841107735716658 13301017874336614 17809758464443074) (.w4 103092505949831842 260722646188368806 12036635358076402 195842140144861522)) (.seq (.w4 196545892002764226 124210104275899854 102249382507517634 17944281026069014) (.w4 493283458744950 28227003959017586 1055580745171366 270436384629784578)))) (.seq (.seq (.seq (.w4 107036776455149262 317017139119986138 71427266874736755 72559940102069474) (.w4 249738898687199294 71284510778788738 299419034421887090 1056478231200682)) (.seq (.w4 70375187350306 14847914546626682 204424322373329366 205694112211342714) (.w4 196545827579038602 124210104275899862 117873618747987650 194859305519349806))) (.seq (.seq (.w4 196824643978859910 124728722752611122 284642908140936154 79449089158613226) (.w4 44967025583787498 55944854874817798 117308233501574698 101542460784318566)) (.seq (.w4 103940551614469810 198938437894870494 124207956776523214 74948684799612610) (.seq (.w4 317017199147552022 319269457518895546 319299514628771290 8374630059540741) (.w4 7395136990677890 123359988634159358 322509753578359046 240036473003513614)))))) (.seq (.seq (.seq (.seq (.w4 320958918195350046 82263804340668886 302803172310322650 48067923506957802) (.w4 1618603635443794 196968018576215378 205412280753528326 123925352306775498)) (.seq (.w4 124207956776526266 117873618747987650 83914851207419354 91410693091959374) (.w4 45811424744118150 54396686419822682 117308233737249694 103937733980389718))) (.seq (.seq (.w4 117873640307496394 75233978013093087 43278953267536794 196545892001584526) (.w4 4014555433473486 107037115629770170 196830648267250154 211854895894700850)) (.seq (.w4 310264965098177750 204987942278338226 196825202315561914 89304835441664818) (.w4 45531221300419230 124766293896143778 196686633786480094 65270774846393622)))) (.seq (.seq (.seq (.w4 235533354458090173 43981794520012678 30752114112268094 70392395400106) (.w4 320674131759792250 73263331053607586 261429675114695134 205694112221435270)) (.seq (.w4 105629431573711754 124206805629340894 123926481799812802 103240622305780154) (.w4 91833627130629343 89867533075161018 43421322762717474 302799418665665750))) (.seq (.seq (.w4 74944179577884138 117867769012096370 196543095979841202 124210104275899854) (.w4 105633159615419866 9790052717270458 43840644638507914 73540769093330)) (.seq (.w4 4292517047894118 91558529315474266 74388251695843322 30892177391550958) (.seq (.w4 31883086463044486 288304569796862266 14856212677070086 193590318760526358) (.w4 194150537211090642 196686638081185178 196297402475154882 0))))))))
def a21 : List (Nat × Nat) := [(1704,61963425437218927087575069),(429,42041744222391189018513658870702030995),(1390,923326992643530825),(506,675954253919623118959971401758),(218,105785768913152466548760606),(2204,61963831558368708327645257),(837,923326990562959390),(2048,24938310255182633966030868687845159131905362452494),(1394,197121326183354080708331680703507396518981378477649362609834960336742149635892754112808739436461075562507)]
noncomputable def s22 := ReplayFast.carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s21,ReplayFast.get4 s21 0) p21).1 a21 = true := by
  simp only [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : ReplayFast.Good4 f s21) : ReplayFast.Good4 f s22 := ReplayFast.splice4 h ok21

def p22 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 195698701121951177 212031814699842 4292517047894122 28227004227194290) (.w4 243827808097337374 107030909297164354 194859305517390314 317017431151678854)) (.seq (.w4 45249779361355226 95352339242617270 321943818653599426 211882799211022130) (.w4 43841048441720282 104644260482581722 123925438206252494 105629740746219962))) (.seq (.seq (.w4 299427822011225530 3588808101528354 1618835453057810 270430681127259106) (.w4 204427470521439650 317017199048854898 45249286707517643 231865040067562322)) (.seq (.w4 249741183577424074 30611733039353306 205553009650636466 270433008878950102) (.w4 196546171173541282 74104543354623446 125336004182740402 239749006736921999)))) (.seq (.seq (.seq (.w4 45531225412280218 278169838381892886 125332658485135878 17947725653678282) (.w4 33012078831275442 774917327881054 3729674437984262 204421251455320166)) (.seq (.w4 123925360896710110 195701733293629882 193871836843540546 107034456940156622) (.w4 28260174285837786 7811744509788441 286753614038892546 103796081918018442))) (.seq (.seq (.w4 91276320746702094 82263795806833182 30048774582507398 205694112221431006) (.w4 123925356602133386 105629740746219962 270427154836166074 11617111474640290)) (.seq (.w4 119985832125861142 102251792097149730 101402200247535907 300407044441801487) (.seq (.w4 10485782745916054 239887158538207234 310259373226393802 196546141004828138) (.w4 124210104275899862 194859305409779394 117868001023694214 28221528092249058)))))) (.seq (.seq (.seq (.seq (.w4 218325027990086450 247912665689030858 62137368561524598 91130326218377418) (.w4 88738802556405434 125189803577910206 43700328044627150 196968387944844210)) (.seq (.w4 199219917166676894 195698701121949130 193871836843540546 107034456940156622) (.w4 196543598367414762 28221528157785538 237742764113863474 87996938248585982))) (.seq (.seq (.w4 94507626693461270 86632610916670110 57494886840469434 43981601246478902) (.w4 90292133313580506 303219741345129262 10486040279057466 4292495542517782)) (.seq (.w4 313352234722328682 310257637877026226 196543598367411690 2322522918948178) (.w4 195698701040814914 196825159283314122 194854246187997674 193871901311440282)))) (.seq (.seq (.seq (.w4 205553370438637234 197006570109081306 151513194177175225 304204650188574666) (.w4 105490798491410882 113091791185053518 16677785642537234 29203043897771146)) (.seq (.w4 38351852487902398 228917674537320454 35404753303307154 205271886932812274) (.w4 193449933494097282 265185783982658942 308004961903119238 303922608280765506))) (.seq (.seq (.w4 305760442078790638 193731060544773646 205694112222222022 153763757157190538) (.w4 204988406206505402 303964059160745338 72411042163662197 193870694226535042)) (.seq (.w4 284756610069633374 154885946091833270 304633558577644050 16678373804934282) (.seq (.w4 153761987609297142 139408735009448378 131379358251554182 250270779996968314) (.w4 29489230605519750 192186616015821282 267055334924948830 28781720490155326))))))) (.seq (.seq (.seq (.seq (.seq (.w4 11755469503004674 310822752386351954 53135374924715394 46094179670230578) (.w4 270429525793113370 113084305104113530 261147684769695834 45812605913865418)) (.seq (.w4 45530976272712978 206111428275537162 263818338386122418 204990055405523218) (.w4 208931116271641018 99157250776307494 246362358535359210 45107745924385654))) (.seq (.seq (.w4 269414428477428090 314338230577731726 249035756826071346 45531500420993266) (.w4 153759960291411210 204990055366599098 8801957807823783 32299255725235518)) (.seq (.w4 1760011053761426 310823083219558562 303927341374839718 45107745955186254) (.w4 45530280488011962 45670713061082378 153763757185898210 204426006000247226)))) (.seq (.seq (.seq (.w4 196966369370246006 205412280752215746 75232109825008063 324193539750300486) (.w4 261429228617407662 153763675623066410 259313076594875722 303787772143670978)) (.seq (.w4 53130057747470686 83669821996598834 204427491858253078 303960910949716346) (.w4 255795378081309125 183316151519610438 179656908055057470 177967585746031162))) (.seq (.seq (.w4 176278787423670886 175152926170354318 174449273114792626 172901207959081690) (.w4 171775333820863226 170790205761065754 169523607019655990 168257901631050598)) (.seq (.w4 166990396651410294 165583064716350358 164035003882476486 162768413730739190) (.seq (.w4 161783311440745510 161220408731178070 160235289261839490 161924160595891362) (.w4 192464397457232306 33993831052940482 180642280807404766 167271154388107278)))))) (.seq (.seq (.seq (.seq (.w4 188096544576181854 273953529288138254 104076418712019238 103234167071381866) (.w4 158545631989405054 203722327052325266 189226966996816262 266210751182476558)) (.seq (.w4 45531294106846770 44826262361277706 105346814145271522 205131192311548762) (.w4 174028168753648830 193874143002956350 179089912103507662 37373068238850346))) (.seq (.seq (.w4 3598106809800410 138703767903600642 193449688834052114 102388018662971090) (.w4 131103883180712402 206111436865734026 144754423237514930 196971385745248102)) (.seq (.w4 34270073693246842 298299121766179066 89018164424286502 46094179620947214) (.w4 45670713061082394 193870694320772834 268456761215222234 297062424676079966)))) (.seq (.seq (.seq (.w4 312796156933509401 267902865030450034 100284525078582910 152351412807211034) (.w4 304629384009941338 85641495505477930 82547847791059106 238060904112653646)) (.seq (.w4 37366986459914710 8655731359024018 268457212156903526 134760562603269638) (.w4 205412267878976374 228496583223482066 55804911702840798 46374387582438122))) (.seq (.seq (.w4 204427491857466622 174066363885883770 47783832699347337 206398323700734986) (.w4 196969088012847990 45389229468486178 206111419685341390 206538180625503922)) (.seq (.w4 270857046738245355 47788299483945254 305758079884528666 197108914975476622) (.seq (.w4 196969088012850922 55804035533571466 46094179620947214 45670713061082394) (.w4 185046754 0 0 0))))))))
def a22 : List (Nat × Nat) := [(195,708140089444890318245112004622),(191,708140089444944361440640450574),(1399,112710814277705),(2208,37820949166572250217811389320519858855843201622046),(1790,7849923941599987982413275086176329),(1769,2372478216763818356646530605040715666557684652656080314413),(2159,280421252030874542558368475245547998273566),(1236,261365439483301988604419497229368978432030),(1466,1299711132075253470812401792400921478670916416729642508304),(1411,52021692883536426571097390571831228095731890223943899454144793108184289353744)]
noncomputable def s23 := ReplayFast.carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s22,ReplayFast.get4 s22 0) p22).1 a22 = true := by
  simp only [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : ReplayFast.Good4 f s22) : ReplayFast.Good4 f s23 := ReplayFast.splice4 h ok22

def p23 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 193870694320772621 72416349619984114 134200902674489018 27235223273148106) (.w4 135040796300608018 302102349854351814 193449740191862470 49893838544642490)) (.seq (.w4 206111436865735202 303928522567390898 304101626880922450 206394702984978725) (.w4 304067507686679026 174031179516679546 200060510012541766 212450430813542586))) (.seq (.seq (.w4 72411042207439906 228493215897554442 45530280504264198 45952196611343626) (.w4 193870694320772834 102846185306658542 298582589747567829 305761537288506254)) (.seq (.w4 228493215873180042 174031179385211426 47645650708667454 204427491857990926) (.w4 306141239286370682 12035071865720518 196968018669011282 52713101348408134)))) (.seq (.seq (.seq (.w4 252556032282789406 298582589616886006 304207257304367866 228493216058778098) (.w4 55805199465649630 204427491857990926 174031179513794938 66120714526329782)) (.seq (.w4 640304489242021 23714273253196694 25263197387955618 66082150100307794) (.w4 304069354495219066 100840688934094679 12183222394751798 207946551889167834))) (.seq (.seq (.w4 65803879225826594 145173895378307370 302102349615661058 66080414856453582) (.w4 196969088115611002 89018164424279434 46094179620947214 45107745897383194)) (.seq (.w4 193870694320772834 101547408858486510 134475488598067031 105488651079061190) (.seq (.w4 228910420559307207 211855734407186 26811700813562530 193308835227173582) (.w4 196965286966796798 214985135741248079 259878457579735902 201614159467453926)))))) (.seq (.seq (.seq (.seq (.w4 298582589725546078 145173895399801746 261420359238877186 268465978469850626) (.w4 136449399567359494 66079319548174926 103234046810726854 205130801480668538)) (.seq (.w4 228490484369528522 45530280522487262 44967463671235850 45952196604658938) (.w4 193870694320772834 304103838973889370 56790877335265837 196968018570839618))) (.seq (.seq (.w4 104083299245266447 110417890475705934 228493215962435366 45389229468489182) (.w4 193870694320772834 133913874300966415 292388606745315502 48910402598012406)) (.seq (.w4 52853272784472962 262552590090312714 103373426873671966 40893352395480354) (.w4 128566214672188306 73545079267566 270295741827321598 238065714582725106)))) (.seq (.seq (.seq (.w4 198655034396184262 205130801480668538 205834849710708426 49893838574002618) (.w4 89019246749615622 46374546496095502 45952196630742890 44826262357090594)) (.seq (.w4 193870694320772834 303925820982498782 33566408528565074 291819197172220870) (.w4 52714140463112642 223001159613483906 32166524307835770 307863258021699822))) (.seq (.seq (.w4 270435276809641474 205130801480668538 196969088023992010 204427491857990926) (.w4 105485962485895546 296648346696090566 640304489242021 23714273253196694)) (.seq (.w4 25263197387955618 296610156026335058 296645451984475514 52709352826014041) (.seq (.w4 228916330463431038 65802784031971622 104083122937202986 47782110316007454) (.w4 110416752546226674 103940538859196198 84373647018367326 45531500291099170))))))) (.seq (.seq (.seq (.seq (.seq (.w4 45952196630742282 193870694320772834 295586833815505842 134482923103126222) (.w4 16961790196256454 205412276457248134 174031179431351774 304072249206834106)) (.seq (.w4 56373290690183651 3028920460578386 205978657926880018 196969088024122746) (.w4 45530280486962694 45670713061082378 193870694320772834 56373289377565482))) (.seq (.seq (.w4 298582589633403914 305760171450639258 193443770213273630 55805199602620766) (.w4 204427491857990926 100565102490751354 291819197172227230 133352831393373343)) (.seq (.w4 293059980086416762 101827887307363938 17247388312740134 15552310857632654) (.w4 270436414934685654 257770139650560006 33566408609964542 291827348985545226)))) (.seq (.seq (.seq (.w4 193731056345489858 46379013411247822 206111419685340846 102251701754205874) (.w4 155277914540679614 1767475894754510 90004533667758294 217514532167027074)) (.seq (.w4 194999965823075150 262412969202620710 193590318709808342 49894611646485890) (.w4 98306838620210694 45812605859988750 157421119357388050 193874143058267058))) (.seq (.seq (.w4 71616462132942 259490755174669774 276341032739347745 113507397938514418) (.w4 37373068337155218 205553005425524738 98311146635728602 204427491857990926)) (.seq (.w4 259487009930940794 226525253408984957 139824153096949330 259455446215625754) (.seq (.w4 55803936882234746 204427491857990926 259487009930940794 231590222303005253) (.w4 95352395110226730 259735001406439758 145453652436394402 193445943581281346)))))) (.seq (.seq (.seq (.seq (.w4 55804070026221918 92817758739696362 204427491858515230 206679304694862202) (.w4 101551377287291326 253679681507728591 219342143973428806 65802577706551794)) (.seq (.w4 37373068221286698 133071425101037570 103238865605037070 303788150196082042) (.w4 91270660121106782 44968292599006478 157421119357388026 174031179525723526))) (.seq (.seq (.w4 50844083863888322 55100412535311154 55280951495689690 104223151995949381) (.w4 89298707514073786 155449222447302478 270427537091925370 194435478226146694)) (.seq (.w4 205553378865382286 289887218017700746 273242471463846065 152771314578039482) (.seq (.w4 237636926525737778 103799831429318746 217509799020397234 194999965617685326) (.w4 100980833913998222 193449963523342682 103940912436286850 91269783837548986))))) (.seq (.seq (.seq (.w4 51018724698162738 204427491857728774 270427537088385402 12314730138375558) (.w4 37373068133598098 196969088082706434 194465482868070098 29913607646945945)) (.seq (.w4 155448569615161954 47786311004920882 55804035529512314 204427491857990926) (.w4 304068654499303802 37373068176853830 228496587576770562 194470306116081118))) (.seq (.seq (.w4 298582589747567785 45530280522488158 157421119357388042 242142307507737990) (.w4 26257087247096222 267902877935534310 205412280823909298 108121823643503734)) (.seq (.w4 104082500406936402 25265353522610406 99152294363072898 194432295569788022) (.seq (.w4 32159656441092718 270435276538707970 205834849710708090 45531577701046622) (.w4 157421119357388042 181114246 0 0))))))))
def a23 : List (Nat × Nat) := [(730,154914425829030853683880919311281233834549384344469528),(2160,234141188270069060580435943499292488359966),(620,17083218470919236262244886328290261135771757166608),(392,37820882215334165837052347867408718326755627155486),(2059,2843673083898484075859200627795645171292586057),(1381,46819708603437318355204902495586171801608164038119200361540583586005831106576)]
noncomputable def s24 := ReplayFast.carry4 6 s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s23,ReplayFast.get4 s23 0) p23).1 a23 = true := by
  simp only [s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : ReplayFast.Good4 f s23) : ReplayFast.Good4 f s24 := ReplayFast.splice4 h ok23

def p24 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 304068654499832253 139511969984613190 78604977728463614 193168054840264074) (.w4 311637603423947802 128992799380540286 47782991005557502 193449611343236998)) (.seq (.w4 45530280486966750 157421119357388042 304068654601803142 6233568512117574) (.w4 273242544478421582 15276294773088954 100985416580275718 194992810171368114))) (.seq (.seq (.w4 220439637955516106 68893025824474950 312792209661562870 197104405100042278) (.w4 100988719521535534 258183294037727466 303785040542637610 66781701355145402)) (.seq (.w4 298435220636632490 103232315697596622 6546958370150126 71616462127454) (.w4 101126858389790158 47782054575282786 101547408645491778 206111436865734194)))) (.seq (.seq (.seq (.w4 85644678128277170 196971394411204646 311637092425733498 129977961799027582) (.w4 47782991005557026 193449611344547878 45530280486966750 157421119357388042)) (.seq (.w4 304068654601803142 267864559364672326 298296287089334414 82544545070516722) (.w4 37367051068051198 135327287727292418 133352083907874542 205553005256840598))) (.seq (.seq (.w4 91274272217962202 86906784228772322 204427491858515230 303925821066908026) (.w4 3556287965107026 304810408339505154 137862241873631917 139542020808056878)) (.seq (.w4 137993878572966194 139826631136316266 193308882523198830 103231521370609002) (.seq (.w4 44826262496023930 193870694320772834 103521932997790506 212450430802529154) (.w4 54260312780507146 204427491857990926 256038886705402234 246089370432772334)))))) (.seq (.seq (.seq (.seq (.w4 103233973596528686 44826262326417758 193870694320772834 85641057516721902) (.w4 297168007807801583 238909220235707810 313643059935910122 144326760521469982)) (.seq (.w4 85638763841652746 129974934071090638 103236881333030950 44972600600237434) (.w4 303928909018367226 11895416868115282 87330680515526998 45389229460887006))) (.seq (.seq (.w4 193870694320772834 133352831392060823 228493215858759062 128953390089573854) (.w4 101120119680337474 109008625783737126 201892138514055886 99152534909160086)) (.seq (.w4 69884171064904190 136448153978997122 194716210112433862 28789009267496310) (.w4 36381789643670186 293938411310875538 174031183709544550 196969088012853694)))) (.seq (.seq (.seq (.w4 45531577569577506 157421119357388042 247634990871844230 259316340878151990) (.w4 228493215873570498 44826262370846926 80010664479754662 45812605859726598)) (.seq (.w4 157421119357388050 25271434098480518 202594588848363426 298723799634611086) (.w4 89582024902640038 153901148758285830 205412267867705190 98307920978712926))) (.seq (.seq (.w4 46094179620947214 231551796399113498 155306431971527318 259597210257789250) (.w4 193445943581547810 53130057610500446 45389229508068914 206111445455931722)) (.seq (.w4 47786293760693938 12176874604759103 226519712758962878 247776098740147802) (.seq (.w4 103235691644913962 91269783977137530 44967042763523342 45952196630742266) (.w4 193870694320772834 79307032924198642 50879421777091223 155311826460674558))))))) (.seq (.seq (.seq (.seq (.seq (.w4 101268914546475354 49893838573999482 45107745897384682 54961066768144110) (.w4 101544518106941826 206111436865734194 75230103989982898 267893862992616619)) (.seq (.w4 253963956780994202 258189835348025070 74246333064354402 53129924600202574) (.w4 206111436865734194 101545312778000050 12320798916419078 79313767338410458))) (.seq (.seq (.w4 18657021403044190 12183664947694642 94089983939256366 111678295870604542) (.w4 98307869442644706 204427491857990926 193445973584974202 12455497752159211)) (.seq (.w4 16399269796978110 246082623039150686 25966425232968690 75226801314794498) (.w4 113226773378566642 12314961890843286 270435276538707970 205271538969023866)))) (.seq (.seq (.seq (.w4 206533181349762766 79309017199089394 105624822933292250 157421119357395390) (.w4 14188572822148486 252415659818164509 85641495487776590 139826953242609754)) (.seq (.w4 303787772152578450 45531577600510498 45952196630742282 193870694320772834) (.w4 43701410388706526 14185313041583034 252415659818164509 85641495487776590))) (.seq (.seq (.w4 110412998598658138 303787772060700690 45531577600510498 45952196630742282) (.w4 193870694320772834 43701410388706526 14185313041583034 139545156250963465)) (.seq (.w4 126493721221074822 145174685849947661 126461934173753382 100557298365832254) (.seq (.w4 228496583211942290 206111436865733962 43845644086744754 105624818671879374) (.w4 14182400954147262 25262785130201873 192459011410958754 177967959406089554)))))) (.seq (.seq (.seq (.seq (.w4 180360466646242266 182190019636433790 183738110535341734 185426917447635782) (.w4 186130570530591522 187115702885094146 187960093456274150 18226353173500602)) (.seq (.w4 167547990800798378 166849452879582454 182612511287351994 104080477362127378) (.w4 165300245445678634 104222275740964014 179095804985942302 65802479060718150))) (.seq (.seq (.w4 108583973771086122 163328588996870146 270432098499109334 135324066604191486) (.w4 204988264344915654 205694112211471222 209352801577145266 44826262496023826)) (.seq (.w4 45389229499419170 206111454046128550 161641951182263986 266209862079287786) (.w4 158545631946412486 203722327052325266 205412280718659974 205131192311548762)))) (.seq (.seq (.seq (.w4 205268047172801726 103800063312172223 32161241275635542 65802337096111706) (.w4 139827438722418986 205694112211209078 44971638549056394 45389229492733178)) (.seq (.w4 206111454046128550 206538180625503922 271702222314772210 75225710165034830) (.w4 56789279550413410 26250361365501783 104078119546718926 31886535234100514))) (.seq (.seq (.w4 25270571809964946 152774802214420898 247770643989337942 193445135938684990) (.w4 228490484369790674 206111436865735402 105347926498023090 43282479251523790)) (.seq (.w4 105624818638848854 247812803491996094 112238917934457073 103520430748797590) (.seq (.w4 32161924175438474 14847807259744994 268459492854532482 113226773378571782) (.w4 193447120391441434 103940912436549326 45389229508073822 105092834))))))))
def a24 : List (Nat × Nat) := [(2222,10491840799969671709649736764494882671683634670130310960897992989153107990),(2165,40213345732418363778183501106808897553),(1595,12806765020804649304081292984739351546359774772197600921198616),(2159,28581688021248664547798721770992033822),(563,77378853432718029740769353),(527,154914425829030855345456481341442687474902290318360649),(100,234141188533784950664453117949177376284702),(1327,12856754999153748425588343654717157086663215233182142113898526),(1493,6110752675915371911381354940058672049465466944),(801,260766344544745668957160128092379653304145295025239578142244987944320199338002155935734300676)]
noncomputable def s25 := ReplayFast.carry4 6 s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s24,ReplayFast.get4 s24 0) p24).1 a24 = true := by
  simp only [s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : ReplayFast.Good4 f s24) : ReplayFast.Good4 f s25 := ReplayFast.splice4 h ok24

def p25 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 193870694320770181 43282479251523790 105624818638848854 112845552159236542) (.w4 145172452326971221 112805514393489446 206111436865738106 105347926498023090)) (.seq (.w4 30048774640306382 303925829516985566 298965053411759582 193447888983360234) (.w4 193027360303289718 275355806051898735 97468100305687918 139543515444087282))) (.seq (.seq (.w4 18792687515930498 98312108675768790 204427491857990926 18826059462152570) (.w4 129977605353705393 218082524384920094 261422180280107110 145456629020827086)) (.seq (.w4 100557508942827302 79311276270488710 43700328044627150 193449963712089018) (.w4 228496583223219918 45389229489722846 193870694320772834 151504527128306111)))) (.seq (.seq (.seq (.w4 265783517990035950 101121489612247282 235251218091019814 55805512962867542) (.w4 46093621275198734 246367212047500570 205133138008279122 15135187906139850)) (.seq (.w4 64815882144260594 139401803199746354 204990055405523218 157421196669034938) (.w4 45249544291292550 33995547882652930 291829075562403166 233844440182757114))) (.seq (.seq (.w4 305756920077551410 86908184386019722 153760132034790686 193870144626434490) (.w4 89019676422903502 83111742673849486 45531118052906462 233876794170344714)) (.seq (.w4 91270239114436893 86906784228772322 243513778384995614 100422067136699574) (.seq (.w4 218072839232880978 154882943835772978 1625617348758006 307584067975973178) (.w4 153763675478105606 259313076594875722 193449963525183170 205553370438899074)))))) (.seq (.seq (.seq (.seq (.w4 228496583128585946 47641583331513822 83248094872405478 45249544237417742) (.w4 45670713061082370 193870694320772834 307166879518138814 152356042781954254)) (.seq (.w4 101542465300925986 205271886932807414 270427133447181698 193871793924935526) (.w4 314904014061147854 250021821005368114 293232877275383902 131100095088231898))) (.seq (.seq (.w4 152357726657124546 85498035165790898 273953529077242034 15137429782339878) (.w4 228914221453607886 43285997101325826 193731060544768950 44968799554049734)) (.seq (.w4 89018164424279290 204427491857990926 270431501346738554 147986935928264070) (.w4 6544437215437246 71350159737198 193452948560485838 152389526536259810)))) (.seq (.seq (.seq (.w4 63263182561418161 313073667529706382 253829236720212906 103940873733735646) (.w4 105343880544192274 154180231462326290 193452948556812398 213717612512253406)) (.seq (.w4 224413933409474018 50745113813255978 55100403997937186 55805512962867542) (.w4 58901471488576234 206679304557102366 271133084236186966 81841634890424354))) (.seq (.seq (.w4 206111436865734418 193448194083066234 103236958705752414 202738494974960058) (.w4 102393633187628806 131105940645284794 144751696056229402 154180532064946282)) (.seq (.w4 3589787387891946 270435276569640962 103235060268994670 205553370427889374) (.seq (.w4 63689724500320698 45531577602607382 45952196630742282 193870694320772834) (.w4 134793771353711038 262405418647225889 305752195696361822 196969088115613134))))))) (.seq (.seq (.seq (.seq (.seq (.w4 51018724698162738 204427491857728774 101261943754658170 202175975695224679) (.w4 308432993985306910 44826262353021434 45531294134765330 45952196630742282)) (.seq (.w4 65797294848939762 207802065042708083 223001159733544410 104076354283184414) (.w4 305760442065813506 48912447051603406 253963316796791078 193446828147410510))) (.seq (.seq (.w4 205271886861505918 91269783947778398 45389229499418162 206111454046128550) (.w4 105347926498023090 105486860028027326 101549791269848270 85505834834398210)) (.seq (.w4 104076354283183026 308434398665572354 65798158194378070 63689724500317562) (.w4 45389229473596978 193870694320772834 43280890174972350 40885153331971919)))) (.seq (.seq (.seq (.w4 138696797056863898 193451870675870194 43279992635726174 56790018284783438) (.w4 101129210960252662 85505950589325138 56789034733081978 50850732558587254)) (.seq (.w4 58342013356547786 101124036683700146 138002739081183790 90151245649485774) (.w4 74944686370921762 193166384045428606 228493215957063030 55804357652059614))) (.seq (.seq (.w4 45248659474154766 157421119357388034 43283080816825734 134757878194046286) (.w4 262412857558996331 148412111826395694 192889947223035750 55808425152419194)) (.seq (.w4 204427491857990926 80018537292435834 192917920100585206 192884054524497041) (.seq (.w4 43282788656154446 239614947828074319 34270040327520974 143345003940347950) (.w4 12040981848859198 63689617103719238 193874143046207026 205271886932809422)))))) (.seq (.seq (.seq (.seq (.w4 298582289044936066 85500809645591438 308427814436642007 103237186380963054) (.w4 85499894693435742 77337081775693039 260583995989891798 33850550945519358)) (.seq (.w4 15139173473523038 157420784254125006 44967463671236146 45952196630742266) (.w4 205412280823909162 85505731682440798 273948306465299750 45389229499419570))) (.seq (.seq (.w4 89057656660500774 89020836047294061 218080432848178050 352880978107606) (.w4 267050275387015182 16678374014523754 73544875835758 270435276809641474)) (.seq (.w4 193731060628788958 205553370438899398 55808425152416650 204427491857990926) (.w4 80018537292435834 65796096606801654 199639213426772919 137999943057479214)))) (.seq (.seq (.seq (.w4 12036991687662698 228493215871992146 45389229468489182 193870694320772834) (.w4 193306009050486510 2885201369339250 267621239949426702 137012108929471858)) (.seq (.w4 205412267878061386 43280890174972350 196964122944150590 206111436865733962) (.w4 205025252625684146 255935136232184829 148410857628966178 302102349669400578))) (.seq (.seq (.w4 193445685832523214 45530280620923230 157421119357388042 134758587072189830) (.w4 38217539257861326 34305808709262026 12042665530826129 74105256321030166)) (.seq (.w4 25688515202715358 34272720207282894 135178406957613218 267052427239686966) (.seq (.w4 298581567527131314 38774425813583666 6544686213563282 135040796219342982) (.w4 268465978469842946 133352848412057094 193731056193963854 205163245674632902))))))))
def a25 : List (Nat × Nat) := [(2159,3488975588531220391544075535638558),(568,4178602278692640984822335922577438),(931,347128061451664459221177271102040682274846),(957,3894648544241517598887074404573214),(1436,35352758374525336455529563530159431046534905536558),(243,284377164970883470856789773201229473723246435249700876),(1457,919027349474675672171901807107782440131916560887835930453059808129859919435513860)]
noncomputable def s26 := ReplayFast.carry4 6 s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s25,ReplayFast.get4 s25 0) p25).1 a25 = true := by
  simp only [s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : ReplayFast.Good4 f s25) : ReplayFast.Good4 f s26 := ReplayFast.splice4 h ok25

def p26 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.w4 196969088115611333 45389229501515962 206111428275537322 303928522567390898) (.w4 205164186155685614 202173939908418145 253963316946475642 78607790775141710)) (.seq (.w4 45389229468485002 193870694320772834 245800173303143475 99156812838543782) (.seq (.w4 48064594670324098 253964180129646674 63686112432821626 45389229508068914) (.w4 45952196636248486 193870694320772834 31885951311846451 293931161407267866)))) (.seq (.seq (.w4 268456761193333650 205553370428284422 196969087929489110 110412023585639450) (.seq (.w4 101543818035661826 134758586972575098 64678124090529478 228493215915643202) (.w4 45531577569576722 46094360048239882 157421119357388058 143310692427437446))) (.seq (.w4 253823184973013414 104084926938292578 12176874433223970 55804357785750334) (.seq (.w4 86906784228772586 51018741878557262 204427491857728774 12315988553044346) (.w4 228495504995058726 313076506446299487 253821110392521554 193446828241132722))))) (.seq (.seq (.seq (.w4 200910951940721586 247489014580845490 63122694166486982 216526131413849858) (.w4 228490462773184302 55804357652056250 46374387582437070 46093324921931006)) (.seq (.w4 47786684648064282 204427118300174630 226518037760874791 56795327000019294) (.seq (.w4 105351285141345990 71616466985402 196969087907208654 148412425473000403) (.w4 253966701201786078 80013374752228942 303787879519822270 262408206277182419)))) (.seq (.seq (.w4 63124700131820370 312376104641299678 74944686166444550 34414497183764350) (.seq (.w4 63690686540350798 45389229508068914 45952196636248486 193870694320772834) (.w4 56795327012345582 303925047917745862 34454771145313202 197251336000447169))) (.seq (.w4 73523584500774 268464011130903066 113508239736898902 103234330098207770) (.seq (.w4 228490484369659258 80855390090892766 206111436865734974 80894787896284850) (.w4 43844256810473765 268456761215230114 80854737392440698 303787879519820850)))))) (.seq (.seq (.seq (.seq (.w4 80013374752228942 103521932848767422 128994654806416674 26389617231202050) (.w4 64671489470964398 137012212093880402 253963265240400850 228496583211943502)) (.seq (.w4 98306838630045150 92819025754916110 204427491858515230 303925821066908026) (.seq (.w4 134758586981619438 224550533563127494 155556962878951554 29772616751978910) (.w4 272687059230986414 127725363190504534 224413933390860538 64817424067921666)))) (.seq (.seq (.w4 224548949785774586 78611158030161274 55804035542353414 86906784228772586) (.seq (.w4 45952196604660302 206111445455931722 105347926498023090 71616462132978) (.w4 40925435758845390 90286124644768593 258468239282866562 228493215873568414))) (.seq (.w4 127691975284037358 303080107538324566 48064594670324666 258471250022959186) (.seq (.w4 193446776574378326 78607898265985466 45531577569576722 58901471488574730) (.w4 204427491858515230 100563242769912186 19499437271059023 148728878585942142))))) (.seq (.seq (.seq (.w4 67205228271437221 131627105804813850 245799743682447970 308433350597609630) (.w4 89302474064201046 311103377166900514 43699907139537798 228777757456141242)) (.seq (.w4 8656337020327990 270435276524945510 205553370427889374 228496583128585942) (.seq (.w4 98306838630041786 58900006865668722 45248659474679070 206679304797357314) (.w4 254389270242592994 47645650667899690 204427491857990926 201291247820935546)))) (.seq (.seq (.w4 85646263053653634 137012212047618622 196969088012846410 45531577602606866) (.seq (.w4 45952196630742282 193870694320772834 134758586981622206 71508027086534) (.w4 148415874161645782 228493215905026026 300689536398104030 278314574513381878))) (.seq (.w4 29766955988884166 238905062695443902 255938679778123042 63685369382245754) (.seq (.w4 45812605869689110 83248752142910738 204427491857990926 205550273756860794) (.w4 32159982890322806 915 0 0)))))))
def a26 : List (Nat × Nat) := [(1457,3488975588531294228069313734582302),(87,444688442683598056956986350792807748889856845105907906443661803251367003489026064),(1609,85165106254622087552646462235220270063836382115754440571146715152),(403,28581688053440545735406874749655302160),(1836,35352758374525336313470987425711166535013169856536),(551,101329729625829325061825929646984867460862475188761907155232383198461891706910),(326,40046482348613051675345279350460719134),(1623,2676371206537683197942485322942104521429860369),(228,4305723713989428620781894906197998431646246770139065721732860941727023947451308829171417211977752)]
noncomputable def s27 := ReplayFast.carry4 6 s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s26,ReplayFast.get4 s26 0) p26).1 a26 = true := by
  simp only [s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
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
  let v : Nat := (if page < 34 then (if page < 17 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x280e5018a02940428065008a00940027fe4ff89fe93fc27f64fe89fc93f827ee4fd89fa93f427e64fc89f893f027de4fb89f693ec27d642808350f381d4239ac7080d681a7c2a3c5468a8014ea299052e0a31145225cc47888991122220c3f886530b0a15e029f053d0a7814ec28e847803fe050c0a00014 else 0x288e5118a22944428865108a209440287e50f8a1e943c287650e8a1c9438286e50d8a1a9434286650c8a189430285e50b8a16942c285650a8a149428284e5098a12942428465088a109420283e5078a0e941c28365068a0c9418282e5058a0a941428265048a089410281e5038a06940c28165028a049408) else (if page < 3 then 0x290e5218a42948429065208a40948028fe51f8a3e947c28f651e8a3c947828ee51d8a3a947428e651c8a38947028de51b8a36946c28d651a8a34946828ce5198a32946428c65188a30946028be5178a2e945c28b65168a2c945828ae5158a2a945428a65148a289450289e5138a26944c28965128a249448 else 0x298e5318a6294c429865308a6094c0297e52f8a5e94bc297652e8a5c94b8296e52d8a5a94b4296652c8a5894b0295e52b8a5694ac295652a8a5494a8294e5298a5294a429465288a5094a0293e5278a4e949c29365268a4c9498292e5258a4a949429265248a489490291e5238a46948c29165228a449488)) else (if page < 6 then (if page < 5 then 0x2a0e5418a8295042a065408a80950029fe53f8a7e94fc29f653e8a7c94f829ee53d8a7a94f429e653c8a7894f029de53b8a7694ec29d653a8a7494e829ce5398a7294e429c65388a7094e029be5378a6e94dc29b65368a6c94d829ae5358a6a94d429a65348a6894d0299e5338a6694cc29965328a6494c8 else 0x2a8e5518aa295442a865508aa095402a7e54f8a9e953c2a7654e8a9c95382a6e54d8a9a95342a6654c8a9895302a5e54b8a96952c2a5654a8a9495282a4e5498a9295242a465488a9095202a3e5478a8e951c2a365468a8c95182a2e5458a8a95142a265448a8895102a1e5438a86950c2a165428a849508) else (if page < 7 then 0x2b125620ac395862b0a5610ac195822b025600abf957e2afa55f0abd957a2af255e0abb95762aea55d0ab995722ae255c0ab7956e2ada55b0ab5956a2ad255a0ab395662aca5590ab195622ac25580aaf955e2aba5570aad955a2ab25560aab95562aaa554caa915512aa0553caa7154d2a98552caa51548 else 0x2b925720ae395c62b8a5710ae195c22b825700adf95be2b7a56f0add95ba2b7256e0adb95b62b6a56d0ad995b22b6256c0ad795ae2b5a56b0ad595aa2b5256a0ad395a62b4a5690ad195a22b425680acf959e2b3a5670acd959a2b325660acb95962b2a5650ac995922b225640ac7958e2b1a5630ac5958a))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x2c145824b0416072c0c5814b0216032c045804b0015ff2bfc57f4afe15fa2bf257e0afb95f62bea57d0af995f22be257c0af795ee2bda57b0af595ea2bd257a0af395e62bca5790af195e22bc25780aef95de2bba5770aed95da2bb25760aeb95d62baa5750ae995d22ba25740ae795ce2b9a5730ae595ca else 0x2c945924b2416472c8c5914b2216432c845904b20163f2c7c58f4b1e163b2c7458e4b1c16372c6c58d4b1a16332c6458c4b18162f2c5c58b4b16162b2c5458a4b1416272c4c5894b1216232c445884b10161f2c3c5874b0e161b2c345864b0c16172c2c5854b0a16132c245844b08160f2c1c5834b06160b) else (if page < 11 then 0x2d145a24b4416872d0c5a14b4216832d045a04b40167f2cfc59f4b3e167b2cf459e4b3c16772cec59d4b3a16732ce459c4b38166f2cdc59b4b36166b2cd459a4b3416672ccc5994b3216632cc45984b30165f2cbc5974b2e165b2cb45964b2c16572cac5954b2a16532ca45944b28164f2c9c5934b26164b else 0x2d945b24b6416c72d8c5b14b6216c32d845b04b6016bf2d7c5af4b5e16bb2d745ae4b5c16b72d6c5ad4b5a16b32d645ac4b5816af2d5c5ab4b5616ab2d545aa4b5416a72d4c5a94b5216a32d445a84b50169f2d3c5a74b4e169b2d345a64b4c16972d2c5a54b4a16932d245a44b48168f2d1c5a34b46168b)) else (if page < 14 then (if page < 13 then 0x2e165c28b8497082e0e5c18b8297042e065c08b8097002dfe5bf8b7e96fc2df65be8b7c96f82dee5bd8b7a96f42de65bc8b7816ef2ddc5bb4b7616eb2dd45ba4b7416e72dcc5b94b7216e32dc45b84b7016df2dbc5b74b6e16db2db45b64b6c16d72dac5b54b6a16d32da45b44b6816cf2d9c5b34b6616cb else 0x2e965d28ba497482e8e5d18ba297442e865d08ba097402e7e5cf8b9e973c2e765ce8b9c97382e6e5cd8b9a97342e665cc8b9897302e5e5cb8b96972c2e565ca8b9497282e4e5c98b9297242e465c88b9097202e3e5c78b8e971c2e365c68b8c97182e2e5c58b8a97142e265c48b8897102e1e5c38b86970c) else (if page < 15 then 0x2f165e28bc497882f0e5e18bc297842f065e08bc097802efe5df8bbe977c2ef65de8bbc97782eee5dd8bba97742ee65dc8bb897702ede5db8bb6976c2ed65da8bb497682ece5d98bb297642ec65d88bb097602ebe5d78bae975c2eb65d68bac97582eae5d58baa97542ea65d48ba897502e9e5d38ba6974c else (if page < 16 then 0x2f965f28be497c82f8e5f18be297c42f865f08be097c02f7e5ef8bde97bc2f765ee8bdc97b82f6e5ed8bda97b42f665ec8bd897b02f5e5eb8bd697ac2f565ea8bd497a82f4e5e98bd297a42f465e88bd097a02f3e5e78bce979c2f365e68bcc97982f2e5e58bca97942f265e48bc897902f1e5e38bc6978c else 0x30166028c049808300e6018c02980430066008c0098002ffe5ff8bfe97fc2ff65fe8bfc97f82fee5fd8bfa97f42fe65fc8bf897f02fde5fb8bf697ec2fd65fa8bf497e82fce5f98bf297e42fc65f88bf097e02fbe5f78bee97dc2fb65f68bec97d82fae5f58bea97d42fa65f48be897d02f9e5f38be697cc))))) else (if page < 25 then (if page < 21 then (if page < 19 then (if page < 18 then 0x30966128c249848308e6118c22984430866108c209840307e60f8c1e983c307660e8c1c9838306e60d8c1a9834306660c8c189830305e60b8c16982c305660a8c149828304e6098c12982430466088c109820303e6078c0e981c30366068c0c9818302e6058c0a981430266048c089810301e6038c06980c else 0x31166228c449888310e6218c42988431066208c40988030fe61f8c3e987c30f661e8c3c987830ee61d8c3a987430e661c8c38987030de61b8c36986c30d661a8c34986830ce6198c32986430c66188c30986030be6178c2e985c30b66168c2c985830ae6158c2a985430a66148c289850309e6138c26984c) else (if page < 20 then 0x31966328c6498c8318e6318c6298c431866308c6098c0317e62f8c5e98bc317662e8c5c98b8316e62d8c5a98b4316662c8c5898b0315e62b8c5698ac315662a8c5498a8314e6298c5298a431466288c5098a0313e6278c4e989c31366268c4c9898312e6258c4a989431266248c489890311e6238c46988c else 0x32166428c849908320e6418c82990432066408c80990031fe63f8c7e98fc31f663e8c7c98f831ee63d8c7a98f431e663c8c7898f031de63b8c7698ec31d663a8c7498e831ce6398c7298e431c66388c7098e031be6378c6e98dc31b66368c6c98d831ae6358c6a98d431a66348c6898d0319e6338c6698cc)) else (if page < 23 then (if page < 22 then 0x32966528ca49948328e6518ca2994432866508ca09940327e64f8c9e993c327664e8c9c9938326e64d8c9a9934326664c8c989930325e64b8c96992c325664a8c949928324e6498c92992432466488c909920323e6478c8e991c32366468c8c9918322e6458c8a991432266448c889910321e6438c86990c else 0x33166628cc49988330e6618cc2998433066608cc0998032fe65f8cbe997c32f665e8cbc997832ee65d8cba997432e665c8cb8997032de65b8cb6996c32d665a8cb4996832ce6598cb2996432c66588cb0996032be6578cae995c32b66568cac995832ae6558caa995432a66548ca89950329e6538ca6994c) else (if page < 24 then 0x33966728ce499c8338e6718ce299c433866708ce099c0337e66f8cde99bc337666e8cdc99b8336e66d8cda99b4336666c8cd899b0335e66b8cd699ac335666a8cd499a8334e6698cd299a433466688cd099a0333e6678cce999c33366668ccc9998332e6658cca999433266648cc89990331e6638cc6998c else 0x34166828d049a08340e6818d029a0434066808d009a0033fe67f8cfe99fc33f667e8cfc99f833ee67d8cfa99f433e667c8cf899f033de67b8cf699ec33d667a8cf499e833ce6798cf299e433c66788cf099e033be6778cee99dc33b66768cec99d833ae6758cea99d433a66748ce899d0339e6738ce699cc))) else (if page < 29 then (if page < 27 then (if page < 26 then 0x34966928d249a48348e6918d229a4434866908d209a40347e68f8d1e9a3c347668e8d1c9a38346e68d8d1a9a34346668c8d189a30345e68b8d169a2c345668a8d149a28344e6898d129a2434466888d109a20343e6878d0e9a1c34366868d0c9a18342e6858d0a9a1434266848d089a10341e6838d069a0c else 0x35166a28d449a88350e6a18d429a8435066a08d409a8034fe69f8d3e9a7c34f669e8d3c9a7834ee69d8d3a9a7434e669c8d389a7034de69b8d369a6c34d669a8d349a6834ce6998d329a6434c66988d309a6034be6978d2e9a5c34b66968d2c9a5834ae6958d2a9a5434a66948d289a50349e6938d269a4c) else (if page < 28 then 0x35966b28d649ac8358e6b18d629ac435866b08d609ac0357e6af8d5e9abc35766ae8d5c9ab8356e6ad8d5a9ab435666ac8d589ab0355e6ab8d569aac35566aa8d549aa8354e6a98d529aa435466a88d509aa0353e6a78d4e9a9c35366a68d4c9a98352e6a58d4a9a9435266a48d489a90351e6a38d469a8c else 0x36186c2cd851b0936106c1cd831b0536086c0cd811b0136006bfcd7f1afd35f86becd7d1af935ee6bd8d7a9af435e66bc8d789af035de6bb8d769aec35d66ba8d749ae835ce6b98d729ae435c66b88d709ae035be6b78d6e9adc35b66b68d6c9ad835ae6b58d6a9ad435a66b48d689ad0359e6b38d669acc)) else (if page < 31 then (if page < 30 then 0x36986d2cda51b4936906d1cda31b4536886d0cda11b4136806cfcd9f1b3d36786cecd9d1b3936706cdcd9b1b3536686cccd991b3136606cbcd971b2d36586cacd951b2936506c9cd931b2536486c8cd911b2136406c7cd8f1b1d36386c6cd8d1b1936306c5cd8b1b1536286c4cd891b1136206c3cd871b0d else 0x37186e2cdc51b8937106e1cdc31b8537086e0cdc11b8137006dfcdbf1b7d36f86decdbd1b7936f06ddcdbb1b7536e86dccdb91b7136e06dbcdb71b6d36d86dacdb51b6936d06d9cdb31b6536c86d8cdb11b6136c06d7cdaf1b5d36b86d6cdad1b5936b06d5cdab1b5536a86d4cda91b5136a06d3cda71b4d) else (if page < 32 then 0x379a6f30de59bca37926f20de39bc6378a6f10de19bc237826f00ddf9bbe377a6ef0ddd9bba37726ee0ddb9bb6376a6eccdd91bb137606ebcdd71bad37586eacdd51ba937506e9cdd31ba537486e8cdd11ba137406e7cdcf1b9d37386e6cdcd1b9937306e5cdcb1b9537286e4cdc91b9137206e3cdc71b8d else (if page < 33 then 0x381a7030e059c0a38127020e039c06380a7010e019c0238027000dff9bfe37fa6ff0dfd9bfa37f26fe0dfb9bf637ea6fd0df99bf237e26fc0df79bee37da6fb0df59bea37d26fa0df39be637ca6f90df19be237c26f80def9bde37ba6f70ded9bda37b26f60deb9bd637aa6f50de99bd237a26f40de79bce else 0x389a7130e259c4a38927120e239c46388a7110e219c4238827100e1f9c3e387a70f0e1d9c3a387270e0e1b9c36386a70d0e199c32386270c0e179c2e385a70b0e159c2a385270a0e139c26384a7090e119c2238427080e0f9c1e383a7070e0d9c1a38327060e0b9c16382a7050e099c1238227040e079c0e)))))) else (if page < 51 then (if page < 42 then (if page < 38 then (if page < 36 then (if page < 35 then 0x391a7230e459c8a39127220e439c86390a7210e419c8239027200e3f9c7e38fa71f0e3d9c7a38f271e0e3b9c7638ea71d0e399c7238e271c0e379c6e38da71b0e359c6a38d271a0e339c6638ca7190e319c6238c27180e2f9c5e38ba7170e2d9c5a38b27160e2b9c5638aa7150e299c5238a27140e279c4e else 0x399c7334e661ccb39947324e641cc7398c7314e621cc339847304e601cbf397c72f4e5e1cbb397472e4e5c1cb7396c72d4e5a1cb3396472c4e581caf395c72b4e561cab395272a0e539ca6394a7290e519ca239427280e4f9c9e393a7270e4d9c9a39327260e4b9c96392a7250e499c9239227240e479c8e) else (if page < 37 then 0x3a20743ce871d0d3a18742ce851d093a10741ce831d053a08740ce811d013a0073fce7f1cfd39f873ece7d1cf739ec73d4e7a1cf339e473c4e781cef39dc73b4e761ceb39d473a4e741ce739cc7394e721ce339c47384e701cdf39bc7374e6e1cdb39b47364e6c1cd739ac7354e6a1cd339a47344e681ccf else 0x3aa27540ea79d4e3a9a7530ea59d4a3a927520ea39d463a8a7510ea19d423a827500e9f9d3e3a7a74f0e9d9d3a3a7274e0e9b9d363a6a74d0e999d323a6274c0e971d2d3a5874ace951d293a50749ce931d253a48748ce911d213a40747ce8f1d1d3a38746ce8d1d193a30745ce8b1d153a28744ce891d11)) else (if page < 40 then (if page < 39 then 0x3b227640ec79d8e3b1a7630ec59d8a3b127620ec39d863b0a7610ec19d823b027600ebf9d7e3afa75f0ebd9d7a3af275e0ebb9d763aea75d0eb99d723ae275c0eb79d6e3ada75b0eb59d6a3ad275a0eb39d663aca7590eb19d623ac27580eaf9d5e3aba7570ead9d5a3ab27560eab9d563aaa7550ea99d52 else 0x3ba27740ee79dce3b9a7730ee59dca3b927720ee39dc63b8a7710ee19dc23b827700edf9dbe3b7a76f0edd9dba3b7276e0edb9db63b6a76d0ed99db23b6276c0ed79dae3b5a76b0ed59daa3b5276a0ed39da63b4a7690ed19da23b427680ecf9d9e3b3a7670ecd9d9a3b327660ecb9d963b2a7650ec99d92) else (if page < 41 then 0x3c227840f079e0e3c1a7830f059e0a3c127820f039e063c0a7810f019e023c027800eff9dfe3bfa77f0efd9dfa3bf277e0efb9df63bea77d0ef99df23be277c0ef79dee3bda77b0ef59dea3bd277a0ef39de63bca7790ef19de23bc27780eef9dde3bba7770eed9dda3bb27760eeb9dd63baa7750ee99dd2 else 0x3ca67948f289e503c9e7938f261e4b3c947924f241e473c8c7914f221e433c847904f201e3f3c7c78f4f1e1e3b3c7478e4f1c1e373c6c78d4f1a1e333c6478c4f181e2f3c5c78b4f161e2b3c5478a4f141e273c4c7894f121e233c447880f0f9e1e3c3a7870f0d9e1a3c327860f0b9e163c2a7850f099e12))) else (if page < 46 then (if page < 44 then (if page < 43 then 0x3d267a48f489e903d1e7a38f469e8c3d167a28f449e883d0e7a18f429e843d067a08f409e803cfe79f8f3e9e7c3cf679e8f3c9e783cee79d8f3a9e743ce679c8f389e703cde79b8f369e6c3cd679a8f349e683cce7998f329e643cc67988f309e603cbe7978f2e9e5c3cb67968f2c9e583cae7958f2a9e54 else 0x3da67b48f689ed03d9e7b38f669ecc3d967b28f649ec83d8e7b18f629ec43d867b08f609ec03d7e7af8f5e9ebc3d767ae8f5c9eb83d6e7ad8f5a9eb43d667ac8f589eb03d5e7ab8f569eac3d567aa8f549ea83d4e7a98f529ea43d467a88f509ea03d3e7a78f4e9e9c3d367a68f4c9e983d2e7a58f4a9e94) else (if page < 45 then 0x3e267c48f889f103e1e7c38f869f0c3e167c28f849f083e0e7c18f829f043e067c08f809f003dfe7bf8f7e9efc3df67be8f7c9ef83dee7bd8f7a9ef43de67bc8f789ef03dde7bb8f769eec3dd67ba8f749ee83dce7b98f729ee43dc67b88f709ee03dbe7b78f6e9edc3db67b68f6c9ed83dae7b58f6a9ed4 else 0x3ea67d48fa89f503e9e7d38fa69f4c3e967d28fa49f483e8e7d18fa29f443e867d08fa09f403e7e7cf8f9e9f3c3e767ce8f9c9f383e6e7cd8f9a9f343e667cc8f989f303e5e7cb8f969f2c3e567ca8f949f283e4e7c98f929f243e467c88f909f203e3e7c78f8e9f1c3e367c68f8c9f183e2e7c58f8a9f14)) else (if page < 48 then (if page < 47 then 0x3f267e48fc89f903f1e7e38fc69f8c3f167e28fc49f883f0e7e18fc29f843f067e08fc09f803efe7df8fbe9f7c3ef67de8fbc9f783eee7dd8fba9f743ee67dc8fb89f703ede7db8fb69f6c3ed67da8fb49f683ece7d98fb29f643ec67d88fb09f603ebe7d78fae9f5c3eb67d68fac9f583eae7d58faa9f54 else 0x3fa67f48fe89fd03f9e7f38fe69fcc3f967f28fe49fc83f8e7f18fe29fc43f867f08fe09fc03f7e7ef8fde9fbc3f767ee8fdc9fb83f6e7ed8fda9fb43f667ec8fd89fb03f5e7eb8fd69fac3f567ea8fd49fa83f4e7e98fd29fa43f467e88fd09fa03f3e7e78fce9f9c3f367e68fcc9f983f2e7e58fca9f94) else (if page < 49 then 0x40268049008a010401e8039006a00c40168029004a008400e8019002a00440068009000a0003ffe7ff8ffe9ffc3ff67fe8ffc9ff83fee7fd8ffa9ff43fe67fc8ff89ff03fde7fb8ff69fec3fd67fa8ff49fe83fce7f98ff29fe43fc67f88ff09fe03fbe7f78fee9fdc3fb67f68fec9fd83fae7f58fea9fd4 else (if page < 50 then 0x40a68149028a050409e8139026a04c40968129024a048408e8119022a04440868109020a040407e80f901ea03c407680e901ca038406e80d901aa034406680c9018a030405e80b9016a02c405680a9014a028404e8099012a02440468089010a020403e807900ea01c4036806900ca018402e805900aa014 else 0x41268249048a090411e8239046a08c41168229044a088410e8219042a08441068209040a08040fe81f903ea07c40f681e903ca07840ee81d903aa07440e681c9038a07040de81b9036a06c40d681a9034a06840ce8199032a06440c68189030a06040be817902ea05c40b6816902ca05840ae815902aa054))))) else (if page < 60 then (if page < 55 then (if page < 53 then (if page < 52 then 0x41a68349068a0d0419e8339066a0cc41968329064a0c8418e8319062a0c441868309060a0c0417e82f905ea0bc417682e905ca0b8416e82d905aa0b4416682c9058a0b0415e82b9056a0ac415682a9054a0a8414e8299052a0a441468289050a0a0413e827904ea09c4136826904ca098412e825904aa094 else 0x4228844d08921114220843d087210d42168429084a108420e8419082a10442068409080a10041fe83f907ea0fc41f683e907ca0f841ee83d907aa0f441e683c9078a0f041de83b9076a0ec41d683a9074a0e841ce8399072a0e441c68389070a0e041be837906ea0dc41b6836906ca0d841ae835906aa0d4) else (if page < 54 then 0x42a8854d0a9215142a0853d0a7214d4298852d0a521494290851d0a321454288850d0a12141428084fd09f213d427884ed09d2139427084dd09b2135426884cd0992131426084bd097212d425884ad09521294250849d09321254248848d09121214240847d08f211d4238846d08d21194230845d08b2115 else 0x432a86510c9a192432286410c7a18e431a86310c5a18a431286210c3a186430a86110c1a182430286010bf217d42f885ed0bd217942f085dd0bb217542e885cd0b9217142e085bd0b7216d42d885ad0b5216942d0859d0b3216542c8858d0b1216142c0857d0af215d42b8856d0ad215942b0855d0ab2155)) else (if page < 57 then (if page < 56 then 0x43ac87550ea21d343a487450e821cf439c87350e621cb439487250e421c7438c87150e221c3438487050e021bf437c86f10dda1ba437286e10dba1b6436a86d10d9a1b2436286c10d7a1ae435a86b10d5a1aa435286a10d3a1a6434a86910d1a1a2434286810cfa19e433a86710cda19a433286610cba196 else 0x442c885510a221344248845108220f441c8835106220b441488251042207440c881510222034404880510021ff43fc87f50fe21fb43f487e50fc21f743ec87d50fa21f343e487c50f821ef43dc87b50f621eb43d487a50f421e743cc87950f221e343c487850f021df43bc87750ee21db43b487650ec21d7) else (if page < 58 then 0x44ac895512a225344a48945128224f449c8935126224b449489251242247448c8915122224344848905120223f447c88f511e223b447488e511c2237446c88d511a2233446488c5118222f445c88b5116222b445488a51142227444c8895112222344448885110221f443c887510e221b4434886510c2217 else (if page < 59 then 0x45308a5d14aa29445268a49148a290451e8a39146a28c45168a251442287450c8a15142228345048a05140227f44fc89f513e227b44f489e513c227744ec89d513a227344e489c5138226f44dc89b5136226b44d489a5134226744cc8995132226344c48985130225f44bc897512e225b44b4896512c2257 else 0x45ca8b91171a2e245c28b8116fa2de45ba8b7116d22d945b08b5d16aa2d445a68b49168a2d0459e8b39166a2cb45948b25163a2c6458a8b11161a2c245828afd15f22bd45788aed15d22b945708add159a2b245608abd15722ac45568aa9154a2a8454e8a9915222a345448a85150229f453c8a7514e229a)))) else (if page < 64 then (if page < 62 then (if page < 61 then 0x465a8cb1195a32a46528ca1193a326464a8c91191a32246428c8118f231d46388c6d18ca318462e8c5518a231346248c45188230f461c8c35186230b46148c251842307460c8c15182230346048c0518022fe45fa8bf117d22f945f08bdd17b22f545e88bc9177a2ee45da8bb1175a2ea45d28ba1173a2e6 else 0x46e08dbd1b7236d46d88dad1b4a36846ce8d991b2a36346c48d851afa35e46ba8d711ada35a46b28d611aba35646aa8d511a9a35246a28d411a7a34e469a8d311a5a34a46928d211a3a346468a8d111a1a34246828d0119fa33e467a8cf119da33a46728ce119ba336466a8cd1199a33246628cc1197a32e) else (if page < 63 then 0x476a8ed11d9a3b247628ec11d7a3ae475a8eb11d5a3aa47528ea11d3a3a6474a8e911d1a3a247428e811cfa39e473a8e711cda39a47328e611cba396472a8e511c8a38f471c8e351c6238b47148e251c42387470c8e151c2238347048e051bfa37e46fa8df11bda37a46f28de11bba37546e88dcd1b92371 else 0x4806900920023ff47fc8ff51fe23fb47f48fe51fba3f547e68fc91f8a3ef47dc8fb11f4a3e847ce8f991f223e347c48f7d1ef23dd47b48f651ec23d747ac8f511e9a3d247a28f411e7a3ce479a8f311e5a3ca47928f211e3a3c6478a8f111e1a3c247828f011dfa3be477a8ef11dda3ba47728ee11dba3b6)) else (if page < 66 then (if page < 65 then 0x489e9139226a44c489691292242447488c9115222244348849105220243d487890ed21d2439487090dd21b2435486890c9218a430485e90b9216a42c485690a9214a426484a9091211a4224840907120da4194830905d20b241548289049208a410481e9039206a40c48169029204a408480e9019202a404 else 0x4930925924aa49349249245248248e491a922d244a488490e9219242248349049205240247e48fa91f123da47948ee91d923aa47448e691c9238a47048de91b9236a46c48d691a9234a46848ce9199232a46448c69189230a46048be917922ea45c48b6916922ca45848ae915922aa45448a69149228a450) else (if page < 67 then 0x571e96313eda6b14ecab3593be28b74cb29ca5659ad3a4fd4a1c1359ad9f5a16937126c24d649a4934526824cf499c933526624cb4994931d262a4c0497e92f925ea4bc497692e925ca4b8496a92d1259a4b2496292c1257a4ae495a92ad254a4a8494c929525224a24942928124fa49e4938926d24d2499 else (if page < 68 then 0x5858b1056f1aaba4c0498196a1a61d4e7a9bc12d6adfd52ea9941320260d57a8993570bad485c7cb0ed3a62c55574aae2d3662b224ba296e16eba7dc5ad0b4cd3e2ac035c20b3a55dba733563cb3ad494aac45c3ab7212e029274db6b89541f26b44bfca26d67babed5bb69a9d2f4a61956ceb2bd2c5a8bb else 0x989d5cd26894ed4b1bd36b2b8c4b34abd131b2adf5200a3993bdadb256309dd96dc2df15a9c9b2d40eaafd)))))))
  (v >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := outDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet) i)
noncomputable def outRhs (i : Nat) : Nat :=
  let r := outRef i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r)
  else if r<9539 then prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet) (r-5054)) else get4 s27 (r-9539)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg1 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg2 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg3 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg4 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg5 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg6 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg7 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg8 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg9 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg10 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg11 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg12 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg13 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg14 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg15 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg16 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg17 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg18 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg19 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg20 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg21 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg22 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg23 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg24 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg25 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg26 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg27 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg28 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg29 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg30 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg31 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg32 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg33 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg34 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg35 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg36 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg37 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg38 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg39 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg40 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg41 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg42 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg43 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg44 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg45 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg46 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg47 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg48 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg49 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg50 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg51 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg52 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg53 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg54 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg55 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg56 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg57 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg58 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg59 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg60 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg61 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg62 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg63 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg65 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg66 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg67 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg68 : ∀ i : Fin 23, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outEq (i : Nat) (hi : i<4375) : wantedMask i=outRhs i := by
  by_cases he0_34 : i<2176
  · by_cases he0_17 : i<1088
    · by_cases he0_8 : i<512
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
            · have h := outPg7 ⟨i-448,by omega⟩
              rw [show 448+(i-448)=i by omega] at h
              exact h
      · by_cases he8_12 : i<768
        · by_cases he8_10 : i<640
          · by_cases he8_9 : i<576
            · have h := outPg8 ⟨i-512,by omega⟩
              rw [show 512+(i-512)=i by omega] at h
              exact h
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
        · by_cases he12_14 : i<896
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
    · by_cases he17_25 : i<1600
      · by_cases he17_21 : i<1344
        · by_cases he17_19 : i<1216
          · by_cases he17_18 : i<1152
            · have h := outPg17 ⟨i-1088,by omega⟩
              rw [show 1088+(i-1088)=i by omega] at h
              exact h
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
        · by_cases he21_23 : i<1472
          · by_cases he21_22 : i<1408
            · have h := outPg21 ⟨i-1344,by omega⟩
              rw [show 1344+(i-1344)=i by omega] at h
              exact h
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
      · by_cases he25_29 : i<1856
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
            · have h := outPg28 ⟨i-1792,by omega⟩
              rw [show 1792+(i-1792)=i by omega] at h
              exact h
        · by_cases he29_31 : i<1984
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
  · by_cases he34_51 : i<3264
    · by_cases he34_42 : i<2688
      · by_cases he34_38 : i<2432
        · by_cases he34_36 : i<2304
          · by_cases he34_35 : i<2240
            · have h := outPg34 ⟨i-2176,by omega⟩
              rw [show 2176+(i-2176)=i by omega] at h
              exact h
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
      · by_cases he42_46 : i<2944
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
            · have h := outPg45 ⟨i-2880,by omega⟩
              rw [show 2880+(i-2880)=i by omega] at h
              exact h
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
    · by_cases he51_60 : i<3840
      · by_cases he51_55 : i<3520
        · by_cases he51_53 : i<3392
          · by_cases he51_52 : i<3328
            · have h := outPg51 ⟨i-3264,by omega⟩
              rw [show 3264+(i-3264)=i by omega] at h
              exact h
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
      · by_cases he60_64 : i<4096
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
            · have h := outPg63 ⟨i-4032,by omega⟩
              rw [show 4032+(i-4032)=i by omega] at h
              exact h
        · by_cases he64_66 : i<4224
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

end CollectiveLeaf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  unfold OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2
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
