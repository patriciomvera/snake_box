import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
def prevDec (w : Nat) : Nat := (List.range 35).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
def refAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 17 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x3f80fd03f00f803dc0ed03a80e803740dc036c0da03640d8035c0d603500d003380c803180c503100af029c0a1027c09a0254094024c09202440900228089021c08601fc07901bc06e01b006a0190060017405a015c054013c04c0120045010c03f00f803b006c01a00640180058014 else 0x7901e307881e0077c1d407241c8071c1c607101c207041bf06f81bc06e81b706d819a06641970658194064818e063018b060417205b816c05a816605901610578157053414b050c14004f813a04e013504b812c04a81270494121048011f046c11a045410a042410804181040404100) else (if page < 3 then 0xad82b50ad02ac0aac2aa0aa42a80a9c2a10a8029f0a7429b0a602970a542940a4c27109b426c09ac2670998261097c259095c256093824d0924243090424008dc236089c21c086c216084420e083420b0824208081420207fc1fc07ec1f907d81f507cc1f207c01ed07b01ea07a41e5 else 0x11204451110442110043e10f443c10e443610d043210bc42d10b042b103040b102840910203fc0fe83f90fe03f70fd83f50fc43f00f603d00f2c3c80f1c3c20f003b80ec83b10ea83a90e283890e203870e183400cdc2e10b742d90b5c2d50b4c2d20b442d00b3c2ce0b002be0af02b7)) else (if page < 6 then (if page < 5 then 0x14e0537143050b14285091420507141850514044ff13e84ec13ac4ea13a44e8139c4e613904e213844e013784d413044c012fc4be12f44bc12ec4ba12d44b412cc4b212c04ac12ac496125048f1238488121048311f447c11ec47a11e447811cc472116c45a1150453114844f113044a else 0x18005fd17e85f917d45f317c85f117b85ed17b05eb17a85e917905e317785dd17605d7174c5d117205c517085bb16d85b516d05b316c85b116b85ad16b05ab16a85a916a059a166059416445901634585160458015fc57815dc56d15b056b1534546150053f14f853d14f053b14e8539) else (if page < 7 then 0x1b2c6c51aec6b91adc6b41ac46a81a9c6a61a9069f1a786961a546941a386891a186841a0c67c19d066b199c6641988661197865c196c6591960657195865519506531948651193864d193064b1928649192064118cc63218c463018bc62e18ac62a18a4628189c626189461a185860d else 0x1ec87ac1ea47971e587951e507931e447901e3c78e1e247831e087811de07741d8c75f1d607541d3c74e1d0c7311ca87291ca07271c987251c907231c887211c8071f1c7871d1c6c71a1c647181c587141c4c7111c307091c207071c006f01bbc6ee1b986e51b906d61b546d41b346cc))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x20a08272098824208c8222084820207c81d2050811203880d20308071ff87fd1ff07fb1fe87f91fe07f71fd87f51fcc7f21fc47f01fbc7ee1fb47ec1fac7ea1f987e11f707db1f687d91f607d71f587d41f4c7d21f407cf1f387cc1f2c7ca1f247c71f187c51f107be1ef47bb1ee87b9 else 0x257495c2568959255c955254094f253494124f493824bc92e24b492c24ac92a24748fa23e08f523c48ef23b88e523908e323788db23588d523388cb22f88bc22ec8b922ac8a922a0899224888f2224888220c88121cc87221c486f214084f2120847211883720d883520d082b20a8829) else (if page < 11 then 0x28aca2a28a4a282848a112840a0f2838a0d2828a0627f49f127bc9ed27b09e627949e127809dd27709db27609d727509d327409cf27049b626c89b026b89ab26a89a926949a0267c99e267499c266c99a26609962654993263898c25f097325c096f25b896d25b096b25a89672598961 else 0x2a6ca992a54a932a44a8e2a34a8c2a2ca8a2a24a872a18a852a10a8029fca7e29f4a7629d4a7329c8a7129c0a6e29b4a6c29aca6a29a4a682998a64298ca622984a60297ca5e2970a5b2968a522944a4e2930a4a2924a46290ca4128fca3d28eca3928e0a3628d4a3328c4a2f28b8a2c)) else (if page < 14 then (if page < 13 then 0x2e04b7f2df4b792dd4b6f2db4b6b2d9cb652d8cb602d78b5c2d5cb532d34b452d04b3f2ce8b382cd8b312cc0b2f2cb0b172c54b122c40b0d2c2cb072c14aff2be0af32bbcaed2bacae92b9cae32b6cad92b5cad32b40ace2b1cac52b00abf2af4ab82adcab52abcaab2a94aa32a84a9d else 0x336ccd83358cc73304caf32b4ca8329cca53280c9f3244c8131fcc7d31e4c573154c53313cc4b3114c4330f4c3930ccc263080c1c3054c11302cc073014bff2fecbf32fc4bef2fb4beb2f94be12f6cbd92f5cbd52f4cbc72f04bb12e8cba12e7cb9b2e5cb912e3cb8d2e2cb892e1cb85) else (if page < 15 then 0x3830e0437f0de43788ddb3768dd736fcdbd36e8db836d4db336b4daa36a0da5368cd9d3664d933634d8b3614d8335f4d7b35d0d7335c8d6f356cd593558d543544d4f352cd493510d4134fcd3c34e8d3634d0d3034b8d2a3490d223470d1a345cd153444d0e3428d053410d0033b4ceb else (if page < 16 then 0x3df8f7d3de8f633d74f583d4cf4e3d30f4a3d10f433d08f3f3cb0f2a3c94f223c80f1d3c6cf163c44f0d3c20f073c0cef03bb8edc3b64ed73b4cecb3b24ec53b0cec13ad4eb33ac4ead3a2ce893a14e8339fce7339c4e6d397ce593924e4338e0e3638c0e2c3898e243878e183858e12 else 0x43890dc43690d9435d0cf43350c643150c343050bd42f10ba42e10b542cd0af42b50aa42a50a642950a24281097424d091421d086421507d41f103340c502f40b5028409d026408d00e402900540110034000fed3facfe63f8cfdf3f78fda3f1cfc53eecfb73eccfb23eb8f9a3e60f7f))))) else (if page < 26 then (if page < 21 then (if page < 19 then (if page < 18 then 0x46d51a9469d1a5466d199465d18d462d189460117e45f117545b916c45ad160457d15e45711584545150453d14d4525145450d14144ed13644d513444c913144b51284499124448d11c44651174459114443510b4429109442110643f90fd43f10f343c90f043bd0ee439d0e643910e3 else 0x4ab92a74a8d2a24a852a04a612974a592944a4928d4a212864a112834a0527f49f127449c927049b9264498525f4975258494124e4931242490524048e523848dd222488521f4875219484520f483520047f91fc47c51f047b91ec47a11e1477d1dd474d1d1473d1c747151c346e51b7) else (if page < 20 then 0x4dd13734dc93714dc136f4da93674d913634d893604d713564d513524d253484d1d3464d1133f4ced3394ce13374cd93304cb132a4ca13224c7d31e4c753164c513124c213064c112fa4be12f64ba92e94ba12e74b992dd4b652d74b512d34b492cb4b192c44b092c04ae52b44ac92b0 else 0x51e147751d947551b546c5191463518946151254485119445511144350f943c50c142f50b942d50ad4135025408501d4065015404500d4024ff93fd4ff13fb4fe93f94fe13f34ee93b74ed93b54ec93b14ec13af4ead3a94e913a24e7139a4e4d3914e293884e0937f4df937d4ded377)) else (if page < 23 then (if page < 22 then 0x54a15275499525548d521548151f547951d547151b5469513544150e543550454094fc53d94e353894e153814d8535d4d653554c552e94b952e14b652d54b452cd4b252c54b052bd4ae52b54ac52ad4a2527d49c525d4955251493524549052214875219485520d47e51f547c51ed479 else 0x59d967559d167059bd66e59b1668599d6665995664598d6605949647591964558d563458ad62758896185855608581160357f95fd57b95ec57955e0575d5be56c15ae568959c560157f55f556a559955f557955c55615545549550553d5495521541550153d54e153554c953054ad529) else (if page < 24 then 0x5e157825e0177b5de57765dc576c5dad76a5da17675d997635d857555d4d7525d1173f5cf973b5ce17325cbd7215c817105c2d7095c016ff5be56f35b9d6e45b5d6ca5b156c45b0d6be5af56ba5ae16b35ac96b15ac16af5aad6aa5aa56935a3168a5a1d6855a1167f59f567a59e5678 else (if page < 25 then 0x63f18f963a98e463858da633d8ce63318bf62e98b962b58a562918a3628989d627189a626589762598936249891623988161f587a61c985661558526141841610183f60ed82860918226085811603d80b5fd97f15fc17e95fa17e65f717da5f157bf5ee97b95eb97ac5e7d7915e4178b else 0x6b29ac96ae1ab46ac9ab16ab1a956a3da8b696da57692da496921a476919a3e68e5a3368c5a3068bda236879a126831a0568019fe67f59fa67e59f167ad9c966e19b1665999565d59706589960657d9596559953654993f64f592f64b19266489920647591a646190d64199056411902)))) else (if page < 30 then (if page < 28 then (if page < 27 then 0x6f15bc46efdbbd6ef1bba6ed1bac6eadbaa6ea5ba86e99ba36e69b956e31b806df1b6d6d9db656d71b5b6d5db566d51b526d45b506d2db466d15b426d05b3e6cf5b3c6ce9b336cc9b276c95b246c75b1b6c55b146c35b0c6c25b016c01aff6bf1af66bd1af16bb1ad76b59ad46b41acb else 0x717dc5e715dc567155c547145c50713dc4e7121c467115c3d70f1c3970d9c3570d1c3370c9c3070b9c2d70b1c2b70a9c2970a1c267091c1f7079c1c706dc1a705dc137045c107039c0d702dc067015bf46fcdbea6f95bdf6f69bd76f59bd56f51bd36f45bd06f3dbce6f35bc86f1dbc6) else (if page < 29 then 0x7785de07775ddb775ddd3773ddc076f1db97685d9f7669d98765dd94760dd827601d7f75d1d6d7595d477519d44750dd427501d3e74f5d3774d5d2f7471d1a744dd117441d0573c5ce6738dcdf7371cda7331cc37309cbe72c9caf72b5cab7275c987245c887219c7d71b5c6c71a5c67 else 0x7d95f627d21f347cb1f237c4df0b7c21f077bfdefb7bc1ebb7ad9eb57acdeb27ac1eaf7ab9eaa7a79e9c7a61e927a0de8179dde7579cde6b799de627979e5c794de527931e4b7929e467915e3e789de267889e1d786de157849e107831e077819e04780ddfd77f1dfa77adde97795de2)) else (if page < 32 then (if page < 31 then 0x87c21ee87aa1e9879e1e4878e1e287861cd871a1ac8682191863618b862217785b616c85a2167857a15c85461508466114839a0d9834e0d283260c382de09a81c6069819e0578156044810603d809a02380720168015fe17f69fd87f25fc37eddf947e45f857e0df827dfdf747dc5f6b else 0x8c3630c8c263058c123038c0a3008bfe2fe8bf62fc8bea2f98bda2f38bca2f08bbe2ed8baa2e88b9e2e48b8e2df8b6e2da8b5a2cf8b2e2c18ae22b28ac22ae8ab62ac8aa22a78a9229f8a7227789ce26d89b2253891e246890223d88c222d88a2225889221d884e210883e20887e21f7) else (if page < 33 then 0x8eb23ab8e8e39d8e6e3928e4238e8de63758dc636c8dae3688d9e3658d923638d863608d7e35e8d7635c8d6e35a8d663588d5e3568d563548d4e3528d463508d3e34c8d2e34a8d263488d1e3448cf233b8cda3358cca3318cb632a8ca23278c9a3238c8a3188c5e3158c523118c4230e else (if page < 34 then 0x913644c912e44a91224479116444910e441910243e90f643c90ee43a90be42e90ae41b9026405900a3ff8ff23fb8fde3f68fd63f48fc63f08fba3ec8faa3e68f963e48f8a3dd8f6a3d98f623d78f5a3d58f523d38f4a3d18f423cf8f263c78f1a3c38ef23ba8ee23b48ece3b28ec23ad else 0x24b992d24a691624529146450913e44e))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def rhs (i : Nat) : Nat :=
  let r := refAt i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r) else prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet) (r-5054))

noncomputable def seedValue (i : Nat) : Nat := rhs (if i<2185 then i else 0)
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
theorem inPg0 : ∀ i : Fin 64, refAt (0+i.val)<9402 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg1 : ∀ i : Fin 64, refAt (64+i.val)<9402 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg2 : ∀ i : Fin 64, refAt (128+i.val)<9402 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg3 : ∀ i : Fin 64, refAt (192+i.val)<9402 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg4 : ∀ i : Fin 64, refAt (256+i.val)<9402 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg5 : ∀ i : Fin 64, refAt (320+i.val)<9402 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg6 : ∀ i : Fin 64, refAt (384+i.val)<9402 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg7 : ∀ i : Fin 64, refAt (448+i.val)<9402 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg8 : ∀ i : Fin 64, refAt (512+i.val)<9402 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg9 : ∀ i : Fin 64, refAt (576+i.val)<9402 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg10 : ∀ i : Fin 64, refAt (640+i.val)<9402 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg11 : ∀ i : Fin 64, refAt (704+i.val)<9402 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg12 : ∀ i : Fin 64, refAt (768+i.val)<9402 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg13 : ∀ i : Fin 64, refAt (832+i.val)<9402 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg14 : ∀ i : Fin 64, refAt (896+i.val)<9402 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg15 : ∀ i : Fin 64, refAt (960+i.val)<9402 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg16 : ∀ i : Fin 64, refAt (1024+i.val)<9402 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg17 : ∀ i : Fin 64, refAt (1088+i.val)<9402 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg18 : ∀ i : Fin 64, refAt (1152+i.val)<9402 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg19 : ∀ i : Fin 64, refAt (1216+i.val)<9402 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg20 : ∀ i : Fin 64, refAt (1280+i.val)<9402 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg21 : ∀ i : Fin 64, refAt (1344+i.val)<9402 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg22 : ∀ i : Fin 64, refAt (1408+i.val)<9402 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg23 : ∀ i : Fin 64, refAt (1472+i.val)<9402 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg24 : ∀ i : Fin 64, refAt (1536+i.val)<9402 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg25 : ∀ i : Fin 64, refAt (1600+i.val)<9402 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg26 : ∀ i : Fin 64, refAt (1664+i.val)<9402 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg27 : ∀ i : Fin 64, refAt (1728+i.val)<9402 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg28 : ∀ i : Fin 64, refAt (1792+i.val)<9402 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg29 : ∀ i : Fin 64, refAt (1856+i.val)<9402 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg30 : ∀ i : Fin 64, refAt (1920+i.val)<9402 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg31 : ∀ i : Fin 64, refAt (1984+i.val)<9402 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg32 : ∀ i : Fin 64, refAt (2048+i.val)<9402 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg33 : ∀ i : Fin 64, refAt (2112+i.val)<9402 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg34 : ∀ i : Fin 9, refAt (2176+i.val)<9402 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inEq (i : Nat) (hi : i<2185) : refAt i<9402 := by
  by_cases he0_17 : i<1088
  · by_cases he0_8 : i<512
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
          · have h := inPg7 ⟨i-448,by omega⟩
            rw [show 448+(i-448)=i by omega] at h
            exact h
    · by_cases he8_12 : i<768
      · by_cases he8_10 : i<640
        · by_cases he8_9 : i<576
          · have h := inPg8 ⟨i-512,by omega⟩
            rw [show 512+(i-512)=i by omega] at h
            exact h
          · have h := inPg9 ⟨i-576,by omega⟩
            rw [show 576+(i-576)=i by omega] at h
            exact h
        · by_cases he10_11 : i<704
          · have h := inPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
          · have h := inPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
      · by_cases he12_14 : i<896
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
  · by_cases he17_26 : i<1664
    · by_cases he17_21 : i<1344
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
          · by_cases he24_25 : i<1600
            · have h := inPg24 ⟨i-1536,by omega⟩
              rw [show 1536+(i-1536)=i by omega] at h
              exact h
            · have h := inPg25 ⟨i-1600,by omega⟩
              rw [show 1600+(i-1600)=i by omega] at h
              exact h
    · by_cases he26_30 : i<1920
      · by_cases he26_28 : i<1792
        · by_cases he26_27 : i<1728
          · have h := inPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedOk (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 4348, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet) j))) (i : Nat) (iok : i<2185) : Sat f (rhs i) := by
  have e := inEq i iok
  unfold rhs
  split
  · exact hr _ (by assumption)
  · exact hi _ (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem seedInit (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 4348, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet) j))) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  split
  · exact seedOk f hr hi _ (by assumption)
  · exact seedOk f hr hi 0 (by decide)

def p0 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 136026813394001533 57782117317283654 307165527644898574 194572788320114058) (.w4 103380964646785182 104224881810448906 15974196832570238 1340177997568378)) (.seq (.w4 185711239996312718 104927280762164634 197815926668859874 13723543724561922) (.w4 34691806100002122 263391122236309926 105910623108406550 16677824026318062))) (.seq (.seq (.w4 223569546873734038 46374387582436914 88173404443576038 194012587007739166) (.w4 113082612817137822 185711240098682254 291263762589390234 188523614555277378)) (.seq (.w4 85921621810284082 144328598786706095 214134118035167610 493000058149598) (.w4 105484386296333138 103940388447130954 223569546873733522 63122226024744498)))) (.seq (.seq (.seq (.w4 46094218275652878 149680239660172570 89724531945968798 194151344610937226) (.w4 43702196548313175 44692177733487450 32158526999823386 31179678041178530)) (.seq (.w4 276346096590983230 147712882562501142 12314571150795306 130396734104735730) (.w4 185424851577019590 194716248817865882 103380964572468642 266214341865704330))) (.seq (.seq (.w4 263671686611277210 57774965971425490 82121709624690434 194012587006952710) (.w4 221002433282642078 53693969685879102 112100761708595050 233103705425908970)) (.seq (.w4 143486243827031898 126038137015966950 45952196615017870 45107745926355594) (.seq (.w4 149677529534633390 194434769613034654 241972323342292122 66786473229097894) (.w4 55805586046132782 63123600397895494 198234913521337614 88178859185739082)))))) (.seq (.seq (.seq (.seq (.w4 194012587007739166 233105861576167582 104638986239675302 130816678904661094) (.w4 260302525376564026 129411928093427854 237213412433797678 194997736671352206)) (.seq (.w4 194577701678162370 45531414360819962 44826262330344714 45249608842282950) (.w4 198234913577043202 88178859185739082 194012587007739166 279406339171487902))) (.seq (.seq (.w4 16118726742969234 105202086655623622 113364087769206942 194575245108516238) (.w4 144610047993614231 85779875079982998 237217024605619702 201893778951439058)) (.seq (.w4 14848863731384330 263391122165271494 105910885101411606 44971565569742062) (.w4 14144510580950266 71582102520282 45530280645696838 45952196631921930)))) (.seq (.seq (.seq (.w4 185707683763262894 100981439334619735 109849077909620878 305337365240188018) (.w4 144046857493092670 201893779115549190 65520123560531342 45530503862355282)) (.seq (.w4 45952196631921930 185707683763262894 191896688547111399 100987035863157674) (.w4 194434765204429842 45531569135883498 218075974646301962 105206939894355266))) (.seq (.seq (.w4 23011461174891914 102247118918588766 77056547496592406 36944954632111978) (.w4 185990270956798778 33426134884748218 263395911055120130 105207197737356230)) (.seq (.w4 194856994896286874 266208131340635074 263671686611277210 45389229470324946) (.seq (.w4 185707683763262894 191757600510353895 100986035135519602 130960040465336462) (.w4 12314571317644894 194995000785178518 223564655081497026 92959578698620302))))))) (.seq (.seq (.seq (.seq (.seq (.w4 44968331253712142 45952196631921914 185707683763262894 306606001024735830) (.w4 27937166703234967 352631866985442 144615300645851206 260296920351048102)) (.seq (.w4 189792498374089530 304770250161460738 188523614653715786 55808352173103314) (.w4 70019591296058638 82127619500082462 194012587006952710 85925903989672878))) (.seq (.seq (.w4 194151353201789014 32164192133356347 146581214444847522 218080626159326398) (.w4 245240916860935854 12314571105046026 130678217667973250 105207197673918358)) (.seq (.w4 194434769538061462 188380360307971486 266214341865704314 263671686611277210) (.w4 45389229484480722 185707683763262894 296050245877080618 201893779162731798)))) (.seq (.seq (.seq (.w4 65520123560531178 45530503862355282 44826262359180554 82121726805084618) (.w4 194012587006952710 282784141971230878 221876750161745158 274515126334201438)) (.seq (.w4 240596579745204758 133075797246281578 194156756353093346 103937789902523310) (.w4 71354725507594 65515003992153414 45531414353479170 149680239660172554))) (.seq (.seq (.w4 40744792729425054 148979567139292122 74664323643412502 80013812745570350) (.w4 140669290927294706 126737228561449518 77054150685433454 113794129984948074)) (.seq (.w4 307727030389903362 194716270209734030 306599773211009474 4298431435055650) (.seq (.w4 263671686620840854 45530340642330834 45670713061999882 185707683763262894) (.w4 100988517471920683 263393445902884626 113367519380309866 12180838741904498)))))) (.seq (.seq (.seq (.seq (.w4 32300553091744014 304069268744634370 185707683763263698 272934566599139850) (.w4 46093763057228514 188097901814416954 79981468500169958 71146582302722874)) (.seq (.w4 282393406110502290 43002417521695246 352241021289170 223562412960710670) (.w4 123080669634958730 194434769613032422 208930846802646170 14853730042970862))) (.seq (.seq (.w4 34697728844832142 205126244370127431 262130343085015906 185711239914134806) (.w4 194434769613034906 186802162755114138 29913938263475130 185569768001838670)) (.seq (.w4 194013450428945814 124206642589798558 304069268613695338 40181546357066726) (.seq (.w4 263395911232717750 194434503297665990 236691196064631746 247770059875485953) (.w4 124063177694189898 1340560331840070 108722061260423518 123078625206406430))))) (.seq (.seq (.seq (.w4 194153032643453482 306599773318747546 249042370053906978 191757445878978878) (.w4 236687309179131498 32863120713129237 40462777397870610 247734455687512814)) (.seq (.w4 42295843740125270 254531674148638522 191480008142034414 88174542646876742) (.w4 65516137709111042 45248500593395250 45107758777173278 195277175703012634))) (.seq (.seq (.w4 132085759993119066 138278733498355558 307728168490700614 194013450538918434) (.w4 185707683680556430 306634974683800002 74837683937497 12459792479232378)) (.seq (.w4 206535444680483278 113224754681681730 149680273936029326 304067327270130846) (.seq (.w4 113224729140961827 13581603759890987 280986675436519786 194434795232102242) (.w4 185711239912297894 61969818 0 0))))))))
def a0 : List (Nat × Nat) := [(2185,11706682964971194343227511335581240517921829782504617055063253552204169250),(683,4315538601884933631052054925470646406696894492),(2069,812264665710436764314826256231457009270255270273692895838752773259292),(1709,180358986792236553574262915736553662432441665795465262),(1720,345768760382463245715444412368508350079123),(1939,56164304704157329758367865764219150370),(1681,13694689265732309180795790920453516243979210970319404895716623950078361712),(300,2074143549139241489221759089988965238648946714),(2178,2832475066948485451560299430495530178301927454),(2184,93187490923445102445569633222328241713708774699555732365206510305565716234268),(2186,4460479834213984402325231276751968768570687504),(472,1489766020871671007234701812339078218428439025724407693324)]
noncomputable def s1 := ReplayFast.carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s0,ReplayFast.get4 s0 0) p0).1 a0 = true := by
  simp only [s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : ReplayFast.Good4 f s0) : ReplayFast.Good4 f s1 := ReplayFast.splice4 h ok0

def p1 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 38352853297336433 42995790389906302 29765993819865574 34695061593981778) (.w4 212408739007362 221873580282812390 51300384373677334 189790286476805662)) (.seq (.w4 34693820519483190 148410913606537374 107180876780996326 33426379727865567) (.w4 185570416601798818 144432284536214934 73966597674043102 202733986283326374))) (.seq (.seq (.w4 91272244858525122 14855950666368330 266214238639161750 65062092147594398) (.w4 282391799892478126 13018739535059426 29907624661549066 219766057004899918)) (.seq (.w4 14285308219430530 185568037196602762 266208131238532498 148413486300206238) (.w4 266916491468016162 54255909341340098 216533020395641698 105203250438670014)))) (.seq (.seq (.seq (.w4 57774738450092190 53129817088132366 46093389346440446 39759544185357594) (.w4 145452196398826138 64812819653532974 14711476455016810 146440558602160942)) (.seq (.w4 220893971317725286 202736876807457162 102386898589390650 257059807811674666) (.w4 105207193279603234 188380360308102562 195982929078586234 266914584631123342))) (.seq (.seq (.w4 304067872814470502 65515003830405450 63122526702733338 84936489456436494) (.w4 46093389346440446 28499888212903194 104075946029155338 91274487025931907)) (.seq (.w4 145452763487214730 29908268920012814 31181353239518526 216947819830381502) (.seq (.w4 113223311573451670 9500152224615942 57782121421930838 45531130887472642) (.w4 45393644780720250 185427561702431894 105909527866578334 194575245108513658)))))) (.seq (.seq (.seq (.seq (.w4 307485507246693794 123506107578130893 257203762447190410 105913101142000938) (.w4 304071489179552634 190353189104587994 45537138531996966 209073473957727174)) (.seq (.w4 213428536480169990 194007205372174846 185711239829067158 41031236938864026) (.w4 265790742014661750 32299255752491950 257198049978161570 266771364522822890))) (.seq (.seq (.w4 188523799322107102 185711239997885306 188104932712322458 113264307169465566) (.w4 66929229220356249 16684506115441962 262830448516858222 105062908140652650)) (.seq (.w4 75934826566978470 280561572510238314 14285913876267430 188523528747027430) (.w4 194575245108513674 187960656205520290 38779846093473903 44550418049469750)))) (.seq (.seq (.seq (.w4 70375199801730 21048258425462034 105064261054565782 246645650311153730) (.w4 92958874354915126 14856367081195058 185568037196598214 266210712513877394)) (.seq (.w4 83672210137224350 257058476566973374 188103798774764766 44584408494576934) (.w4 55662168516008265 14715092721664098 23016959546951270 185985924490005418))) (.seq (.seq (.w4 32164840461501462 29063380153992438 33425164252152290 89721508428977342) (.w4 1340508755922358 194013368897438046 185568037188474254 194856994896287122)) (.seq (.w4 185711239912295362 105767007960241562 257058476566975958 103377421240962194) (.seq (.w4 190493930961311166 307446852538666414 213858723733676554 230880835341975638) (.w4 220891037773005146 257058476566973374 190491950847954066 307446783711057186))))))) (.seq (.seq (.seq (.seq (.seq (.w4 103380964654652834 185711240101041598 85923214413370778 266349182172465654) (.w4 266212718310793310 192745838081807518 131205980083393902 220753912562385986)) (.seq (.w4 76989557048506 304348755003639846 18226078241458190 304485992243989418) (.w4 225254359712473554 113226665942915866 185568037113891146 103374917340960146))) (.seq (.seq (.w4 192886575570165134 203162353544009070 103937811518527098 45531568995632522) (.w4 44968537448973578 149680239660172538 70752137614494 28221004164432226)) (.seq (.w4 47359584455301678 300976290987313486 103380964571809806 257485434969072162) (.w4 45389229484483082 185707683763262894 140954781624338447 307022707257181606)))) (.seq (.seq (.seq (.w4 47365614644566274 190212382860973450 306990388577897330 305901826894171110) (.w4 100981886133930034 266205403958938798 49899297453839770 45530340617423586)) (.seq (.w4 149680239660172554 223251582931375262 47365322570405114 149402015983536462) (.w4 18648492451502214 29907624661549066 105765174078414142 71354478827938))) (.seq (.seq (.w4 72550542475730258 307447024150451350 203162353542564750 83530691069156502) (.w4 195274650262374958 72591026968008074 266348903110479581 196969126612771282)) (.seq (.w4 191620028435996478 103937811467279446 110273742911770782 244081001866008206) (.seq (.w4 134622281930315242 230880801227472982 264093899076338874 68335062249308430) (.w4 72559342957562186 49893666639907410 45395629106988302 149680239660178582)))))) (.seq (.seq (.seq (.seq (.w4 307450399994746014 227786045170423439 189504726783563866 49618518114764030) (.w4 187821657939051910 196686655141906762 195841951019375758 72591168739939554)) (.seq (.w4 209074101058078313 304626729582136262 6090262648264074 25826001296498022) (.w4 293086564717628266 32300028860760418 352009083093350 116038297550782466))) (.seq (.seq (.w4 263395911270342874 106049243069089926 58203513666602586 92959595739678982) (.w4 105770237824010850 68330264891690234 185427596060984642 194856986306221210)) (.seq (.w4 14575712583229890 190353390965824910 110270977022039334 188524065612436702) (.seq (.w4 107840288642632010 232853355008041474 90711420847589510 280560567449098038) (.w4 81982101757036130 45811424744112130 55944846037819610 75092347274461986))))) (.seq (.seq (.seq (.w4 109008969453472246 194009181061587118 304069010940431278 187823560748635370) (.w4 187958280901696734 188527222427423970 302658698421108911 55100429863159054)) (.seq (.w4 124344893162457482 187820098828307698 187958280901696734 188527222427423970) (.w4 184296993175273647 33151789797414078 230880835341976390 185711239996576922))) (.seq (.seq (.w4 216526237621654938 89727594369189870 47361491383814966 105203826143204842) (.w4 195841882395186598 187960656097252802 53129817223271714 243977771289582359)) (.seq (.w4 92958874337478778 25405790307681534 106045708391751462 31181353292596046) (.seq (.w4 12033345265142718 194014562752594094 195980107363849366 187960656208667146) (.w4 110309206461191458 0 0 0))))))))
def a1 : List (Nat × Nat) := [(101,316951038064029601916007292962),(460,10684705497872500517089042662361021819697609881710370228500887678975459352),(1440,747754171070993406110260871209),(1847,1397790843858709871274145928069658534782016876766778605585),(2184,23203624580374710473981602066664767310016756850718),(804,209001277063704216246171163015395361183967769841452830113703239714),(21,940873120169152680562618900509),(1443,190084092227896672153414996945420343748069463001669662),(515,22016176818488384911652547539767414325306804387856),(766,296747494179139198106667857049360074555421),(783,1557168883531074493126726140122418589442485590728479350814)]
noncomputable def s2 := ReplayFast.carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s1,ReplayFast.get4 s1 0) p1).1 a1 = true := by
  simp only [s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : ReplayFast.Good4 f s1) : ReplayFast.Good4 f s2 := ReplayFast.splice4 h ok1

def p2 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 207763905156942877 71268783816926 255508951196434554 194014412440535214) (.w4 185711239996576922 187960656097252762 76359185474493530 222864072839990242)) (.seq (.w4 186834648812948422 30329940452908310 230880835341976390 109143367715589054) (.w4 243972007338115418 185568299111619674 195839369875494294 194575245108519434))) (.seq (.seq (.w4 187960656019268130 110309206461191458 73684379515685113 117730506153467686) (.w4 28500202550397894 194015924438106518 304524363330036162 85928867595231641)) (.seq (.w4 46523032173611510 103377438406018966 186132373453640930 33010936345073426) (.w4 4996182984819526 255508951196434554 194434503249958282 272157056072359310)))) (.seq (.seq (.seq (.w4 247213964893293845 88597330642274874 44968095074815274 42997976352096342) (.w4 357695875121874 262131610120817606 9503274520347510 304487641370919254)) (.seq (.w4 118292412574141430 190353266341514542 185424851576886926 103377438588868006) (.w4 203199131454608834 273951313037826525 149677529539352842 83669890856195230))) (.seq (.seq (.w4 42855782008850978 38780339936756926 246646453520761922 73396792852287078) (.w4 249318919564757926 14288211596479966 149680269724552854 77056929811207326)) (.seq (.w4 42582458854639466 264097382264799638 273953048022679898 239748293745384506) (.seq (.w4 83670474874231006 195980124464420234 47641991482774890 46520621742528682) (.w4 140814258884223511 25410231475183450 13018636445614566 29907624661549066)))))) (.seq (.seq (.seq (.seq (.w4 14285914031719150 14712962555385118 194293761430986014 266205000199116182) (.w4 218601808565441694 16678244940709890 210473702177706038 106190861023776674)) (.seq (.w4 223288226566834014 85922528264787678 1340878092177558 14716437110391134) (.w4 300974877910962262 103937789984969882 192745928342836674 80859582082520426))) (.seq (.seq (.w4 72974387071485322 45389229475302114 45952196615014086 185707683763262894) (.w4 257486014596319374 225250442593602727 31180236395453758 264097189271109634)) (.seq (.w4 246645925127586138 257486014729096058 72974387065981178 45530503829588562) (.w4 44826262326412554 45952196615014086 185707683763262894 47505128085035875)))) (.seq (.seq (.seq (.w4 132645682176101543 80576316048869350 280140219080841362 194997736679213174) (.w4 190209887518527646 76638882313635690 229481092738780886 14426114418612706)) (.seq (.w4 492591958786438 272961163999380302 125333487421165278 12174168553623078) (.w4 34692244104748454 239750419797311894 206816292558408226 92959037581238618))) (.seq (.seq (.w4 80855209687058866 190214504642315534 194012587204740362 194434769538061462) (.w4 103380964572467358 266214315992746890 203163946978186398 89304187918392163)) (.seq (.w4 65662600520468278 45811441927785034 57493031426000126 83674190007703350) (.seq (.w4 107846176820888898 197108927780815118 47360379126746046 188101629730166154) (.w4 221350698226357470 239749547684465689 44967017037766438 91274641425892970))))))) (.seq (.seq (.seq (.seq (.seq (.w4 221318593240303466 188098808015951242 25374687263790302 272968976544760950) (.w4 120826816935297442 77056117892124002 209068740919887946 185423343916489034)) (.seq (.w4 266210892902372506 255092506768512158 120582579252172002 16116141173971273) (.w4 262969755784250630 105061417867739554 185985937374511758 230886174019224598))) (.seq (.seq (.w4 29063380153992438 33425164252152290 263395911039386486 280563419377371666) (.w4 194153285910856974 194293765761602706 188527145027442070 187960656019131258)) (.seq (.w4 203162091577212966 185711240101044770 14288420980495770 92684198322572230) (.w4 57493027119105294 77055812921530166 221310071969221854 307444198141269386)))) (.seq (.seq (.seq (.w4 246648184446719630 52818497700694346 89305540833253054 60877525838399286) (.w4 12316151667558218 109143294504273166 199074931826689642 47641677855266614)) (.seq (.w4 83675190776367246 188523533000709514 307450400080989050 187960656097253006) (.w4 75090400574544738 32587774456958194 31174373841240074 106053735681032598))) (.seq (.seq (.w4 45248491980005158 77060155102135914 194013381771726194 103377438486762650) (.w4 188101853258523146 248302868970411230 87195436270819062 44967017033173314)) (.seq (.w4 49752216156046598 60909957211428078 234968136716060993 114493239123184574) (.seq (.w4 115480900970152206 60876422186474366 105207193258362182 195980107363847106) (.w4 91270299270976802 76638882207861066 229481092724362514 352262493635282)))))) (.seq (.seq (.seq (.seq (.w4 29907624886468622 14285304146365382 118574931083992458 239749513380038730) (.w4 65516137714096458 185568037196596786 266208131238532498 66785747349083294)) (.seq (.w4 56196764181531914 75086304255478026 106046133525355166 115482430009712422) (.w4 91270814656823642 117449056947603306 307447243327215762 306599773211137418))) (.seq (.seq (.w4 4717821862388259 29910622548730054 261985954878521882 86767386949787038) (.w4 213571692210883510 195136734653388806 188523614748874142 195274650262374726)) (.seq (.w4 194012565661094050 24811183354613918 355247506129646 258887518314895938) (.seq (.w4 105485266601450774 111256367033156386 188380274455421030 49897085528902538) (.w4 195274650262374782 194012565661094050 293763229431042206 183596625826352706))))) (.seq (.seq (.seq (.w4 18338586035164570 16396465017259246 26951802497205034 139404594865966902) (.w4 189791377185380190 192886622750575446 47360250268812650 103940388357087390)) (.seq (.w4 184864336861271490 45530100090602750 46093664239420682 183596625734075674) (.w4 185707683763262874 17488122285984654 110690904343512274 62846334691909866))) (.seq (.seq (.w4 18648711497319058 492591946861022 29766883055310126 261989975051797330) (.w4 86767386812291702 216390406057429290 48768935116344354 291826709046165774)) (.seq (.w4 188523614646637714 186693928429620090 89158635711829130 63122526689233210) (.seq (.w4 149821015663641870 149680239659521122 111645831341741214 149820874125156510) (.w4 190669779739939938 18261232444446577 0 0))))))))
def a2 : List (Nat × Nat) := [(43,190087381108427751091464457672626941554529576792866832),(1733,104499935527161162075497163553235306169652626398476365261168721950),(1933,26919463377545041783459103888692756497),(1946,1671696897306314084213488479460791795291026603348418089049455294816329),(2181,990414600903503638146095227025),(809,66466329004106042721808385521241817233),(1414,1477503813048698976041920467042886955852466291025255972894),(856,225444520490269805991188540708317582473306898169176548091032256542),(432,545855124073823786832361233938267103174794),(1704,1015318869404713698740912623934336233496907089043403266704894932509843744153124881),(2184,2832473698673727653873072486933844287671246878),(1443,18910463520715183780512975583762469083242494713889),(2073,180356520497056849196237382075342687884454804765040656),(1752,328066599644470722858782634973162258006032),(346,12103521205550200492980165247550008454021898419023356253896720),(1354,104501642911102133877333521891358452078463230946244703734762553360),(129,33435217603324521097105803166042795000239283814414)]
noncomputable def s3 := ReplayFast.carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s2,ReplayFast.get4 s2 0) p2).1 a2 = true := by
  simp only [s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : ReplayFast.Good4 f s2) : ReplayFast.Good4 f s3 := ReplayFast.splice4 h ok2

def p3 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 18648848947943601 261985954895036430 213572357738011254 190635136370153478) (.w4 188523614646769038 83533340950729914 149821015663641870 149680239659521122)) (.seq (.w4 307447243194438814 28218400242508298 214562042775277374 111121556476200258) (.w4 184864336860222862 42259822905985934 297168845320166662 111112618851508474))) (.seq (.seq (.w4 351944669987042 261983747281715214 255372409807506358 103377434199921962) (.w4 83533345245831690 195274650262373994 194578960178286754 190669779698128266)) (.seq (.w4 104779921259168449 102108176900103502 71144211305661898 132363975042993634) (.w4 284367411817154922 267051469590829722 103374917341350830 49897085528905150)))) (.seq (.seq (.seq (.w4 45389229503088954 44826262362326502 304071489136563630 90708036478634314) (.w4 25412284431407030 29765989531975962 132229473920294166 183596625727657354)) (.seq (.w4 219585970248291738 127165329518042890 35817993592963610 261983747254452710) (.w4 216390406057429482 300408204256414026 188382782668739882 184727310149424366))) (.seq (.seq (.w4 183596625724511418 190669779739943458 137858973621229493 135922982663294742) (.w4 183596625655832745 64924146379724186 222162485594491426 47360250217829746)) (.seq (.w4 92959110412443806 44967042763523342 46093664239420666 149680239660172570) (.seq (.w4 261421174439122078 236513491684495138 53699252677443594 284508827910865742) (.w4 213572357734074786 185145919215572998 45531126625670282 183596625734075658)))))) (.seq (.seq (.seq (.seq (.w4 185707683763262874 91274967850454803 254244624252864362 136413971457579178) (.w4 216390406085615510 273954499724119842 188523614748872470 72974387116313466)) (.seq (.w4 45389229475301702 194575180575610286 294252571127649674 300974697329008989) (.w4 213576768665487778 137715869467744262 188523614748876970 45530340644823562))) (.seq (.seq (.w4 183596625734075658 149680239659524642 279548816126186654 261420256142361150) (.w4 102949994589913314 29767269425283082 261985997940130642 105490059927424674)) (.seq (.w4 213571176626198434 131667790961907718 294219865092066990 45529949811578154) (.w4 149821015663641850 185145768890143882 103943992022996098 185707683763787146)))) (.seq (.seq (.seq (.w4 306637556038312386 64112555318515453 192605113476255846 106048225185431958) (.w4 305478541856538894 89862310159649106 194151877181508750 64394223761298578)) (.seq (.w4 45531414386248418 149680239660172554 85786243504379038 142464493806749174) (.w4 106053856015614358 46515223903278698 49893404777715086 45389229503088178))) (.seq (.seq (.w4 44826262365734302 185707683763262894 130927369724299602 256356571523383702) (.w4 68334370761147694 45535400219314514 149680239660172554 85928780597531806)) (.seq (.w4 192458951370935094 255657483953310662 102815055392214066 103380964654645602) (.seq (.w4 223569546873733478 45531568979642150 149680239660172554 248476353400116382) (.w4 125756155190513538 260722792194707406 44971552515098518 45389229503087866))))))) (.seq (.seq (.seq (.seq (.seq (.w4 45249608842282950 197812589442827522 223567253539722746 195274667442768330) (.w4 307481895033050506 6972924599932825 209916902427925790 111965070858194054)) (.seq (.w4 201893779224992786 31181353292598214 12033345379699646 185568037196732158) (.w4 103377438486762898 32302429887077774 223569546873734250 63122526698014502))) (.seq (.seq (.w4 46094218275652878 149680239660172570 26538002956653726 267898359739125390) (.w4 256360750399036158 67625787014579558 192607651755658402 223570856934970766)) (.seq (.w4 45531414355314470 44826262365734154 185707683763262894 25411734512377487) (.w4 265085929133769094 266065082877149194 29907624694972846 263394717161426950)))) (.seq (.seq (.seq (.w4 104922063234211094 304770250368685570 185427566003557706 188523799330231450) (.w4 104081310678980818 88173421623969330 194012587007739166 265115671938928798)) (.seq (.w4 144335238597509813 85929262528660178 147708458743300106 228771993707676598) (.w4 263395911039392054 106052352710352050 126172586634057026 194151877181509242))) (.seq (.seq (.w4 105910893657525166 194577701757329858 223569546873734038 45530340617422386) (.w4 45107745926350090 195274658852571494 265119911038096778 104219338006923641)) (.seq (.w4 18649080875648218 492592201663274 15138619536383370 142497619668042762) (.seq (.w4 261990872721857766 53693969774748166 191760624040746114 185568037196732010) (.w4 223567253542213010 55805590442417550 45531534654507390 46093664264717578)))))) (.seq (.seq (.seq (.seq (.w4 45249608842282266 105207193339888898 27061101972623518 14989296299344474) (.w4 273844316753823830 101124332858052741 273806847586274102 105624260293887198)) (.seq (.w4 33428295282917386 105062877990950658 186829451942369638 218078727779196222) (.w4 141517387943053802 194434503175247246 304066575736051102 27379379525326058))) (.seq (.seq (.w4 223569546873734038 45389229470320130 84654975824890142 149680278175548694) (.w4 104078497462951278 12320197678405002 103381042039554394 38774541734940599)) (.seq (.w4 130816365157490058 129831241427259018 261990872698784570 198231971687111910) (.w4 280848248703358274 194151683896053210 194434769538061462 46093664390812906)))) (.seq (.seq (.seq (.w4 45249608842282266 149677529535808770 104078497462951278 12320197678405002) (.w4 103381042039554394 149112165763813303 52574396264154522 235531842639694046)) (.seq (.w4 63828937161250290 103800058992335538 255657483834958330 126736172079449394) (.w4 265083378039721614 12174168790342674 60167859951045470 80855390068475366))) (.seq (.seq (.w4 44967025571464998 44826283758126350 194153324698862858 103377438481129922) (.w4 149680239686525450 209883179489105054 230184346307462910 288026736799976014)) (.seq (.w4 188523614660271218 185707683763263698 86485658391483682 67626925377389846) (.seq (.w4 242950729688225050 14287365591991566 9502419820156518 55945735296978158) (.w4 83951335860274454 190353253450189762 86527650357905282 0))))))))
def a3 : List (Nat × Nat) := [(789,1557107244916765260455066853268581600666202619096601100058561303789584),(965,5151800207460218490694918865928887502375338019),(1946,328066599644547476048060469915890349580334),(964,12153946440324525502829064782969305287270602100180524346884124),(968,40378777971365410621576612237779634139427674284060),(2178,345760949545132770248177793815166539014174),(1368,12756548206173358352359142630622625943661748994656708468154384),(691,560852471141849033017945380410575648030748),(1471,6653977781274584021029165766432751937141615527629842579290100433795907600),(2184,2305053652449089079527352537537328387821557260464274374680),(1955,12756548206173358017843881264260227559064414409643753927352350),(614,6654078881486564650595557866777778014719528159203524685385957621081849889)]
noncomputable def s4 := ReplayFast.carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s3,ReplayFast.get4 s3 0) p3).1 a3 = true := by
  simp only [s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : ReplayFast.Good4 f s3) : ReplayFast.Good4 f s4 := ReplayFast.splice4 h ok3

def p4 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 194151026729486745 87194117773232539 45811424746473058 74808926517528106) (.w4 86486504467926254 190351209061223882 194015026681550046 105910627336131982)) (.seq (.w4 104084729321300418 305752629529583247 146587394887715782 12459255881205838) (.w4 147428457092418426 70753381589442 194013450368654662 113365470824829086))) (.seq (.seq (.w4 306602543545782218 268176093800866291 28225870093293466 201896106947450702) (.w4 31181353292598214 67492956491684258 185568037121492270 103374917340960146)) (.seq (.w4 147425695361736078 306600958684373442 223569546873734038 45389229475301158) (.w4 194155764110005678 305793045172786570 21181002758554293 14287996861875126)))) (.seq (.seq (.seq (.w4 106052679218042046 214414020949646622 74809811365208534 130678617251054898) (.w4 102386894304648210 32300956585894386 45387842184479498 123782961254833478)) (.seq (.w4 194155764132027482 194434769538061462 306599773211009474 266209527102511314) (.w4 275250519160460446 27411986747299537 201894333069335461 100983247454538694))) (.seq (.seq (.w4 255651595598760158 127300878634387534 271131606699016542 55803876628039342) (.w4 44967592552367498 89862271483577614 132793690972686210 275220067771158242)) (.seq (.w4 188527145109621646 194013450538912634 69567903674863774 282394205011510694) (.seq (.w4 198231954246927058 304767939553466706 15278012825670986 14291626260237254) (.w4 146301126981655838 82127142997006986 55805104993798086 45248088244815654)))))) (.seq (.seq (.seq (.seq (.w4 130397133441795358 45389242343424002 66219730619138398 141939634850962758) (.w4 123079432682672114 185568037113894286 304066575735657874 194013450349647086)) (.seq (.w4 194575245108514974 194156743353211087 26529869352312823 112804530848989382) (.w4 109431847786846926 197812580859317358 106051549655012866 9506826386873662))) (.seq (.seq (.w4 188523790752219478 39759326336589198 65520123630518274 88173421623970386) (.w4 239044026321274822 195274641672177950 185707683680556426 113366398620571391)) (.seq (.w4 194156150734655478 103380964655041454 57782095812434126 194012587007214862) (.w4 247741950479765662 14289203816499286 129128997281008582 80860509796503466)))) (.seq (.seq (.seq (.w4 63123600414279218 46094218275652878 149680239660172570 256638762652505246) (.w4 230746694945148494 124771727090847338 256781597177482042 194153526495354642)) (.seq (.w4 55804379288638702 88173421623970386 239044026321274822 195274641672177950) (.w4 185707683680556426 300096893059139458 45389229476486902 185707683763262894))) (.seq (.seq (.w4 100987602757261651 228069049224202382 197526016271911866 218078727783776662) (.w4 67633745689119686 194713525808469758 39759326254011810 82127147256446978)) (.seq (.w4 194012587006952710 304738167952445598 131098398549286646 223567425294110678) (.seq (.w4 195274650262374182 228105951600645514 65943212107178369 207099601556409986) (.w4 287878903956969810 64389868433247054 194153324495570190 223564655189101506))))))) (.seq (.seq (.seq (.seq (.seq (.w4 223426430112830858 80545814426230414 60449227356707802 56085287164380970) (.w4 46797497865406006 12174168660839618 67627105563118610 119982486359319066)) (.seq (.w4 304069268707155958 275221515161375982 9508291060209871 67631185994783862) (.w4 64390143542369478 118155080783693070 185707683763262862 134334729597919723))) (.seq (.seq (.w4 133211114465594282 201893779195759470 278879504608861926 12318612716064230) (.w4 110135586784739674 305476493136958726 65514763324557770 45529984144705074)) (.seq (.w4 67627105533625626 132789881395025326 223428672056397538 194575502806556302) (.w4 306599773211140546 185707683763263698 125470097475280527 267897719663296782)))) (.seq (.seq (.seq (.w4 256354819176732726 110974071559625514 103377434109348782 304067541985204434) (.w4 64391620853828090 86345286009292170 88596085060470030 118858768224945406)) (.seq (.w4 185707683763262862 261843404939762807 136586447585221022 50458566560124766) (.w4 208644187721763642 136030026032154070 250870601164066618 215687538914565878))) (.seq (.seq (.w4 256783349596227350 128145312154454094 256356459639275870 57774360376052070) (.w4 64389868433245522 45670704435102998 89866845624272122 138700825711675266)) (.seq (.w4 185003626902392578 194013450509685902 304069010940433806 306599773211137258) (.seq (.w4 67766623443132047 45392175806481710 149680239660178582 294077966737970334) (.w4 12035905047825598 290976288438813982 197108854931921898 257200502349432710)))))) (.seq (.seq (.seq (.seq (.w4 187960724819217742 105910614440744162 195982929078064362 266916787820497230) (.w4 147993325848076738 23299069192932782 145456603097006454 53559661897914230)) (.seq (.w4 31181395061083042 146438218016693294 104218165399588974 304069277269955734) (.w4 266205395177374730 148027433164805278 39762860935289245 295902461200239058))) (.seq (.seq (.w4 103656366414562742 145458437084743202 74248016818275926 104780694591708014) (.w4 57774965962376498 61011069190997734 295625873939039518 192745880941565778)) (.seq (.w4 304071489080856190 105907513387713806 281687743223210219 296467988329464610) (.seq (.w4 197108859137231154 222161923019841518 63127173904146642 72975379234358890) (.w4 89862314451469874 209210260064765182 192745880982589562 257480620114777414))))) (.seq (.seq (.seq (.w4 149679973371024814 266911801417995422 12176917409374658 52848544123494611) (.w4 53130994068555226 185707683680552230 123463571373757658 191763707827782038)) (.seq (.w4 188527145101367786 295447689839187394 67345153871124966 52712453816653622) (.w4 45529949776971370 89865402554845626 119841744571665598 295624826099406046))) (.seq (.seq (.w4 293651894053437790 105913105507617098 275221515161379266 142922005447352531) (.w4 206399109486020026 234967660116381626 76989473296262 189784870512823802)) (.seq (.w4 68335152555560538 286897426653059894 195980107363847086 192886609925835082) (.seq (.w4 54115087078331762 95351033530091114 70018762366846206 194012587007739166) (.w4 48205982 0 0 0))))))))
def a4 : List (Nat × Nat) := [(2184,154689532074909185961886300694570354709770090728232789218452275224),(1620,23203635748447144267381470698084334969795864002588),(1821,34231779186556758550119496936996478992),(1955,345761116570860040473669364074161398620190),(983,180356520497055488066789985688596184723934062760525858),(2086,1477480615911878558237825737985213686147678667096772034576),(875,39881038839948882606497935615418957858),(374,10953055833890289950344249652879384),(2100,2832473703659022274655957283528413977535324190),(367,812253558504384457539209790156266164039475998854293604790431125733380)]
noncomputable def s5 := ReplayFast.carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s4,ReplayFast.get4 s4 0) p4).1 a4 = true := by
  simp only [s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : ReplayFast.Good4 f s4) : ReplayFast.Good4 f s5 := ReplayFast.splice4 h ok4

def p5 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 92360556380358077 91270243400877774 209913140082050378 74809734157377738) (.w4 83674190116619570 51618216253920582 114071163865209245 234969914895572094)) (.seq (.w4 82830022887151402 195982705816046510 95106100155713866 71427713676545193) (.w4 73543491893660574 24559351239052419 26529482567392742 102108486194626758))) (.seq (.seq (.w4 29765989548231310 221879696530017214 9641503684363450 109566761057190042) (.w4 291678811844975954 114216591449327034 194293765761604578 188386407539086742)) (.seq (.w4 194575245108513658 63792168984188190 105625364139018318 197386855225432062) (.w4 205548525569906142 89867614469692838 63123398537971586 98026196904248938)))) (.seq (.seq (.seq (.w4 80855209687058458 255228824596186918 257480620114777374 185284114088531374) (.w4 188380360299450526 195986309217326318 51764610229149906 186830267781289669)) (.seq (.w4 71268570701078 105764512439272342 47360379126746330 185565674893151582) (.w4 105910906550949270 275218135211379578 295625032255610254 190493999607256290))) (.seq (.seq (.w4 106046132429751742 45537457589128218 74808926517402094 188523520157091854) (.w4 200343038126886019 219201170076928822 49756717418480902 47365829244165262)) (.seq (.w4 83674413449677810 190493999607256290 112660545286015482 51730048805702522) (.seq (.w4 86067087046445710 219201170076928822 49756717418480902 47365829244165262) (.w4 89863439855326442 204987237927262295 84936682753951190 45529949811574246)))))) (.seq (.seq (.seq (.seq (.w4 194012479852054970 187960647514917806 31180398694602022 33706647819062302) (.w4 218779662151521470 12033345368820718 185568032825871346 103377438404318614)) (.seq (.w4 188104052073373906 51726840386098398 280528437947861498 55802850114472902) (.w4 194015885752732970 200307915053536402 86350006181107166 280561572504734010))) (.seq (.seq (.w4 194010246221073350 188523614564324498 107595233713001762 197391642829883722) (.w4 83669959479729022 32158535447118439 263395911055115198 21604594145758150)) (.seq (.w4 107597333877162242 112663982482064686 83670015316264834 194716248809739658) (.w4 103377438404318626 49857834999422606 45392197472814350 195281123015598426)))) (.seq (.seq (.seq (.w4 95109025104860554 186830001528046509 105767458855256978 82972886462306286) (.w4 49892820495828238 47365829247042946 95071495651396950 185568032901629374)) (.seq (.w4 149680265429456278 103377438404318366 51765233177797130 209806753865733981) (.w4 279119143149707097 25369447395297238 15270925895270410 266205395417498342))) (.seq (.seq (.w4 185429644760913054 266668019156718994 143062395034867913 49614278959504794) (.w4 290418209001898778 132930502796319802 192886609925838274 98025887819830642)) (.seq (.w4 44967742843192590 46093664239420666 149680239660172570 102111242335655070) (.seq (.w4 63832248508809762 250867740738653778 267196313031215078 267230973321611306) (.w4 199640063800970897 49754660185901126 351845892031594 272960824696832838))))))) (.seq (.seq (.seq (.seq (.seq (.w4 14288821719207542 124908530462694794 194293765761598906 188527145068205462) (.w4 194575245108516290 60171171294156062 124942447687042994 23432793995680157)) (.seq (.w4 76075392186392794 234507807545952374 267755856942535926 134478636734945102) (.w4 251011707909901114 63828520547064022 46797497891358082 124908410124965622))) (.seq (.seq (.w4 125891747149322362 60167391600117702 54116113422288642 65515527861242290) (.w4 46093492459210290 193169991733282046 45956637723137382 195281122777957626)) (.seq (.w4 105910627336131978 306599773211140546 12314902021084606 124948104173913534) (.w4 24843810994064709 104922076146894982 55804177408137014 280560193816167122)))) (.seq (.seq (.seq (.w4 272963594937238350 266210712513479062 262270118674633886 187958495791353162) (.w4 194293761469125850 213396870835017110 200202717268085650 280563299245561654)) (.seq (.w4 81982101757036130 45811424744120094 55944846037817838 89722770973989194) (.w4 115760237153946422 105207193267277150 103377438481125534 185711239997891082))) (.seq (.seq (.w4 51721398760576410 188101385077066058 213467397423830238 79449827798222293) (.w4 90711420849299346 85084373922810822 82404640606455274 45248492199151898)) (.seq (.w4 55809541673780478 227785332204308014 185284114088527950 188380360299450526) (.seq (.w4 187816731750634734 89862950221714658 254110114497071387 105626356287342854) (.w4 93527106948106506 74950029056346702 33428720455060278 263395911039386486)))))) (.seq (.seq (.seq (.seq (.w4 114355885914130962 105910893657524506 83674190111384002 82017513738671398) (.w4 250871786455371145 214978461495263974 94225868020319370 105625454309476950)) (.seq (.w4 45811459092319698 263395911297081118 90707834590398010 218782543943764934) (.w4 115335799853489234 185568032797297918 103377438404318614 12314901841125898))) (.seq (.seq (.w4 187822577096656318 190493935182746850 89869907956665822 290978374687233970) (.w4 218779661983220118 81983209879440566 83672248809490938 103377438404318354)) (.seq (.w4 12176917606768270 25371745181434206 15270925918470154 14293185292210230) (.seq (.w4 49616366431051146 61011838185054510 46093754468206514 142782053891900670) (.w4 190212597649577330 300968504016569626 194012587204747610 194434769538061462))))) (.seq (.seq (.seq (.w4 185711239998017694 196542429201536410 14288649751699878 83254786478246386) (.w4 55809541673780494 46797497839978038 213432011122740466 12174168668707930)) (.seq (.w4 185286824307525054 275221515161375982 128002174015938771 293792060548251994) (.w4 266912853714603774 194575180575613378 261420628848907422 290412582470222626))) (.seq (.seq (.w4 258892706536033250 127579441629694342 284501204468961018 287318801632266658) (.w4 131528148813158326 188381257900822286 185005078654948590 45389229494307198)) (.seq (.w4 194575180575610286 135641421751195018 44967055654199653 65515768348083450) (.seq (.w4 45530503862355994 149680239660172554 214945343889282206 111534461706765042) (.w4 110838767384724294 287034397509224978 111260511675946934 110871619538848870))))))))
def a5 : List (Nat × Nat) := [(366,122138163692172820549225536465380848877335032296853766929707665675996824674368),(1557,6681702724245817403734435430547019806144166481559454938816987841876443152),(153,745940990014637093497083933177515252744304),(675,179608231658743426902137350611985655669723377111908368),(1490,596244828612304115553933293727005268975750),(353,6369137167629245682836196886487082),(352,131781917218396796135645337),(894,99152045715867243351954320087434834477475097516393262303318081560),(850,85165156471433724866116804492257627365364498819472976472992661534),(2100,345760949545132770248177793815165800816670),(959,2308406191493552596166941787710297925187018782),(963,23203646898816254309090201371476443717312415277086),(934,22016176818488385134764005242398217426324326785088),(787,18640281707777076529505329127367672280572313022272322328598775289833145791461124488679794287434859542491263410192)]
noncomputable def s6 := ReplayFast.carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s5,ReplayFast.get4 s5 0) p5).1 a5 = true := by
  simp only [s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : ReplayFast.Good4 f s5) : ReplayFast.Good4 f s6 := ReplayFast.splice4 h ok5

def p6 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 195841968330574925 251148884879021242 195274650262373770 67626916652193162) (.w4 194575180575608474 110875235825030302 7952413364788485 128563706387694290)) (.seq (.w4 239750209122403150 90713993640484118 215686718784736182 110831143714098762) (.w4 304065897012727450 195839369875494122 83530420372968590 195274650262374994))) (.seq (.seq (.w4 194012565661094050 135604691224432798 131563724082716882 215680572658355773) (.w4 251150061746331998 49897416165233898 195274650262373938 194012565661094050)) (.seq (.w4 135604691224432798 131563724082716882 214950510700601701 300830261871313650) (.w4 132364507631517698 105486769853242646 215686718784738874 257904000832178682)))) (.seq (.seq (.seq (.w4 135604583957073582 92959600068726526 45529949767141862 195274650261718274) (.w4 295624697249075362 194015984540390846 194575240738180014 188523614638641310)) (.seq (.w4 104926869363008011 97327654918234258 46515524494236866 218078663192158734) (.w4 55944700054935146 223567253625046294 92959110412438470 195274650262374146))) (.seq (.seq (.w4 103095877569025418 143595328487883174 306177586435529398 259030798590220894) (.w4 194013450434187202 194575245108514974 188947849027881926 53694188861332914)) (.seq (.w4 250308845262904307 45811819890804858 250338596441497462 188947020995430981) (.seq (.w4 251716636760020210 291118765528390850 194293761389954550 34270100257448386) (.w4 283376330867417118 218078779262309614 33571592640599658 185568312159698958)))))) (.seq (.seq (.seq (.seq (.w4 63123600414280622 46094218275652878 32021006450623770 71354468862906) (.w4 149680239686524230 306602560650810526 106609821270248386 159104119293150302)) (.seq (.w4 158545627651445142 194997736671351958 102675961846272434 58761751849140394) (.w4 158827076856254830 161360441843978690 163049343245423094 165019728213643814))) (.seq (.seq (.w4 166708629641302634 169241964536861326 172197550579454694 174730911271949110) (.w4 176701291945202546 172338515708023742 147565844426069634 160235100263881258)) (.seq (.w4 249599045910727470 306742529383139910 195135738170908574 105910906550949274) (.w4 175716413006484218 493150465234158 198375006879293362 149680239686521878)))) (.seq (.seq (.seq (.w4 194293340485915806 197811945284113922 89724480454989222 165337289635991654) (.w4 104219230644932593 113082685714014718 14855297593315930 195138452644236922)) (.seq (.w4 266205103388693918 105207927774318982 39759519458984118 45812653307920386) (.w4 92959110541549430 60166661441259266 46094218275128574 211280360572186))) (.seq (.seq (.w4 201891146367697738 493605732944838 223567163347902386 155027100245366154) (.w4 152775223120040234 151227063501790454 149960378860376254 185707683722368378)) (.seq (.w4 104639522115786138 76353289369749746 266349689005744074 248898197473002506) (.seq (.w4 59041938578278294 194997736679347594 266206005064565106 186832252230767774) (.w4 107177638438306746 185568312074771850 240594684777829526 237503855398030170))))))) (.seq (.seq (.seq (.seq (.seq (.w4 129136006549544886 4723985317568594 39761551136462902 283376330890740922) (.w4 33571592640599278 185568312159698958 45530503862355782 32300226569504010)) (.seq (.w4 194013450498932738 194716261694771358 166146516237913026 165019801229529726) (.w4 164034673169863322 163049566584902342 162205184603656946 161360806917378842))) (.seq (.seq (.w4 160516420641166146 159390546503209826 158123939171603322 156575874043155350) (.w4 155309271006385094 154183426932937718 152916819601331230 151931674361664558)) (.seq (.w4 151509165568889918 160232218244224522 101124281452269766 169526119593745334) (.w4 244680814603866478 194856994770192722 149960378860376254 170931617539626362)))) (.seq (.seq (.seq (.w4 185567740835861738 45255063408939702 283376330894673154 194293898892743918) (.w4 63123600414283258 177124088404575502 106051858809427446 105206939894356178)) (.seq (.w4 112774604666377610 241442623883649526 352619143302302 241473564967633742) (.w4 240599276979949565 4161099704896346 1486434718908522 194716270292566438))) (.seq (.seq (.w4 157843031230714902 188526513611279078 201894582281901558 92960321754958790) (.w4 194012587007214862 111924484600959134 279863962492280758 98168746876275190)) (.seq (.w4 259032392042748738 289286051294418318 186832252237584438 306605330723701690) (.seq (.w4 32302464238425494 92963933859807234 194012587007214862 145565653465501854) (.w4 146586037798765958 46521902577425878 143736323696561010 237503855396198630)))))) (.seq (.seq (.seq (.seq (.w4 291123614547774614 185568037111924214 198094064502642066 105206939894356022) (.w4 105624462214239626 194716261551899530 304069268636371906 76351734801931699)) (.seq (.w4 305897403125304226 194011015239370238 261983742959354578 267653443519581110) (.w4 105206939809947261 228179035770262938 3729670240013146 104077724389149846))) (.seq (.seq (.w4 245516593671511478 142215685351214722 105207197694234718 4723985318090154) (.w4 189934069022006670 50743911173391254 73115257705793078 63126516899972374)) (.seq (.w4 25409075957531918 105490742631661578 33571592640599658 194438197015019534) (.w4 185707683790787738 105068606442673546 254671707191053166 271277275040779994)))) (.seq (.seq (.seq (.w4 59464151005994814 218075957465783694 45811759807141482 49898262353092470) (.w4 63123600397895494 46094218275652878 149680239660172570 194151417612670110)) (.seq (.w4 240594796402543590 278598575120649106 45530040127523898 149680239660172554) (.w4 194151417612670110 245524453441707443 83957726622064010 73121034507722162))) (.seq (.seq (.w4 304069272966731150 201893723373502598 493605732944838 45252765601701810) (.w4 32021006450623746 71354468862906 149680239686524230 306602560650810526)) (.seq (.w4 69034633988115394 226801591550543778 74240805422302998 101549869691247630) (.seq (.w4 130396553826600438 185424851577020498 304069277269955738 185707683763263698) (.w4 105624462214235942 194716261551899530 94604226 0))))))))
def a6 : List (Nat × Nat) := [(2137,4908858169709522070128680068333641),(2178,42207147161271090118185765846577848350),(1778,112186894464879068272214623873187919443323062869066385291413757267635315228784),(1715,1712160668032884711714024602703700843227949466676686271014610730721296),(383,133595638106312254655119519),(1901,1489712312301752840360309973324704666220631374295984187556712692334621),(1951,8397427665545105018689637101740105),(519,23203635748443655043857863602462215157273105547294),(721,1382066019898999339183578590405779177384828172824370974622096165139634288824006441785042005105354130621439659916671582236)]
noncomputable def s7 := ReplayFast.carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s6,ReplayFast.get4 s6 0) p6).1 a6 = true := by
  simp only [s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : ReplayFast.Good4 f s6) : ReplayFast.Good4 f s7 := ReplayFast.splice4 h ok6

def p7 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 145279372344232773 20343531588225198 102253582940704754 252980142890748718) (.w4 227509088540629826 113091288626700050 194575532804218054 4720454956815774)) (.seq (.w4 32305049905332818 50743911173391466 101967228823078454 198093768232731926) (.w4 197813134889388938 106051858809427450 285486010192434366 223567163347902986))) (.seq (.seq (.w4 45531414376942510 149680239660172554 58624999089083550 124765581157112963) (.w4 45811759948305806 223567661558603638 307482148469674142 256634988279696973)) (.seq (.w4 102815764078206310 194156249447866914 5424339856594346 89862851299442870) (.w4 92960321749850430 101125844692698382 55950987852062482 201893680418325782)))) (.seq (.seq (.seq (.w4 194012295046568146 144047171038781987 252975762115468382 194156747770891422) (.w4 189931182803981738 197953314149565334 45531414406830134 279859577415468298)) (.seq (.w4 149681141609465730 195669676796482718 54678324761135970 19212310217428662) (.w4 63122728598837070 194012587007214862 74805147067158686 133457243017776674))) (.seq (.seq (.w4 228206458062314390 127304860114553742 134338028152494914 101129267841933038) (.w4 67632903908952886 194150107724057426 4720454956815770 39764136788165202)) (.seq (.w4 283376330867410338 218078779262309614 33571592640599658 185568312159698958) (.seq (.w4 92958573555026862 105629444320068878 263671686611272586 185707683763263698) (.w4 105914316754982306 268141649166535562 67492007544690510 304066575609562414)))))) (.seq (.seq (.seq (.seq (.w4 283376330869249642 63122728683115758 194012587007214862 228173765946577054) (.w4 102253582937163918 285634452917911670 245521086163782806 147426610247700098)) (.seq (.w4 32300960895141282 201887929235870998 105207197698563958 304069285860152746) (.w4 194013450257765614 186832252222509214 306605330723701690 56895362149717398))) (.seq (.seq (.w4 45248079664974782 72699006616470 36388769248906650 105910906550946702) (.w4 266209527102511314 186832252230767774 188104365528515514 118158400865768670)) (.seq (.w4 194296222410020238 260616302854215062 201467482046531401 66787186077144674) (.w4 307163259961149582 58620941498782946 201647561463106846 46516478023114745)))) (.seq (.seq (.seq (.w4 108723495846348694 58623316725800174 123080742779420806 194150970926506434) (.w4 186832252117653298 306605330723701690 42121847177549206 30752199940185402)) (.seq (.w4 194293761393761674 33571592640468382 185568312159698958 26248402988997871) (.w4 230179901218422982 307168568482138366 185423442725111702 266210892902372506))) (.seq (.seq (.w4 123080734101279902 124062834136916418 50776973946854638 93526209333626701) (.w4 102249477075044494 285063909650402194 124063177671511058 201610006155828462)) (.seq (.w4 266205103286850986 123083762053223582 194150970926506434 186832252117653298) (.seq (.w4 306605330723701690 228599019248358806 237356125658876862 57493924953268418) (.w4 45811424746474070 58624115356665386 185707683763259470 118154930592617698))))))) (.seq (.seq (.seq (.seq (.seq (.w4 286724916109972878 29492499136184522 185429133508673538 186834953756941710) (.w4 194437552504505274 209916381684143258 83951335858051470 210369647884568206)) (.seq (.w4 295059835914753629 252975762115468382 58197612363058194 62982506429482830) (.w4 45249587186698018 279718590724246090 116461820065286966 201610113799363370))) (.seq (.seq (.w4 123078711100512050 73118865599436066 185708817723362246 185568333549475210) (.w4 105910902255850902 493605563343298 137122327694745522 185005078653371570)) (.seq (.w4 73121403983136799 7952645440605118 261983742959354782 201891146173712774) (.w4 223564732396803486 65515003912721506 45389229475301970 195274667442768330)))) (.seq (.seq (.seq (.w4 185707683763260722 132086043443793666 250346086869700422 32440238293064965) (.w4 261842880916815890 102957240278123202 137150913662354558 218078727722441942)) (.seq (.w4 223564710973609282 55808060038386830 82121709624690282 45812635924497670) (.w4 194010254979564818 58621289389035678 194151563639721530 102950217068159426))) (.seq (.seq (.w4 267335044812702498 136028634646383586 197531097449038542 77930216756502) (.w4 100988500266256470 58624802628378706 185146988662558266 138283861714080906)) (.seq (.w4 45531569002974890 45952196631921930 194012552715900334 185816308847153310) (.seq (.w4 183597708064787378 237497897280705722 254525472174967642 137151824354936954) (.w4 225820277268617202 261990834048271482 32299255752491870 105910618835452778)))))) (.seq (.seq (.seq (.seq (.w4 149680239686516870 138706074179146910 29349438007217834 17495986559057934) (.w4 137152833587184418 230184544117922462 183595178226419606 132086352799011978)) (.seq (.w4 45530340653598970 194150992467920138 230217013925975434 102245869059637353) (.w4 230179549008035886 135185996450041698 188383070432073130 493150296801374))) (.seq (.seq (.w4 137576497937719218 57775404126249410 118858768225469710 149680239659130910) (.w4 267895292154975390 46797278705289554 3729631492087231 62561964909333586)) (.seq (.w4 74803764152836566 195136438448882994 138280185302160798 45531414355314470) (.seq (.w4 44826262365734154 194012552715900334 304805387411853470 189368829848525465) (.w4 62706473256687142 42155063303930618 40327971263551082 30336924066319286))))) (.seq (.seq (.seq (.w4 32307287313941318 185424911754396522 44972450183714206 45530804483458298) (.w4 194010254979564810 29349437999354014 67627535253962766 89870165772537670)) (.seq (.w4 194014189223843919 253576237275877534 237353900907895817 217658263363324762) (.w4 191761736522996842 279719144891028938 138559138994657678 35264041680705614))) (.seq (.seq (.w4 250304794936281594 60167980035934494 80855338519693906 44967034173458214) (.w4 44826292390003982 132085760103220490 186692476762656614 194153286006808606)) (.seq (.w4 185568032902679470 304069010940433822 4714806793671918 285486010194526738) (.seq (.w4 105067253729305098 222160312552591398 235808842293255158 230036844257944106) (.w4 307760827293833026 0 0 0))))))))
def a7 : List (Nat × Nat) := [(1824,124527440017555127872512157),(724,190088477602657519959838939605071914742114848873390153),(1851,21270224108097785514805977735403667485),(360,36224059348042778067087092730980204573),(519,280423577490218197008396148388267603288090),(1320,181424452345891),(1903,45311992721716310393439268035491996659136804823152),(2055,42207167550153813534383467294209155102),(2186,16460522356906037305665273238065808243975496480384081235762451559633829167722172693236565921039428522230799482914)]
noncomputable def s8 := ReplayFast.carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s7,ReplayFast.get4 s7 0) p7).1 a7 = true := by
  simp only [s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : ReplayFast.Good4 f s7) : ReplayFast.Good4 f s8 := ReplayFast.splice4 h ok7

def p8 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 49900718996791849 188521102171112718 266205412582951242 46093664239424922) (.w4 149680239660172570 44403662483985566 234542252041904086 104218895681262842)) (.seq (.w4 207946405861203082 307730659620626942 194856994896940006 266205528311663554) (.w4 280561572536063386 493605732944838 188523528747425714 257483764166232394))) (.seq (.seq (.w4 195274633081987522 307763370009761162 238206340365619089 28225711442560330) (.w4 282397787076889514 144471500748423390 104922101888130326 73343032558406)) (.seq (.w4 148275828205750666 148411665066697258 257485117083553734 266205399471038914) (.w4 98025660127974558 186832252310848782 194437552504505274 14466697716503706)))) (.seq (.seq (.seq (.w4 209073383807459781 209489536072877934 32273354134199714 105765199871149294) (.w4 91277038140070410 221735033436965778 266775157219989270 194716270211572166)) (.seq (.w4 4723985235383714 49897377587207566 280561572512074054 493605732944838) (.w4 188523528747425714 260408822552925578 289711853466388094 205268833031752614))) (.seq (.seq (.w4 188101385103939382 23721307383370974 122092157224394587 75507442873474906) (.w4 91274877860384178 221735033436965778 266775157219989270 32580739328975402)) (.seq (.w4 29492499158598798 291118232784666626 87610459026558390 119841744571667786) (.seq (.w4 188101389292999974 195135738106156250 195977096597804446 55808352098131342) (.w4 45530340653598534 33571592640601894 194438197015019534 266914567453873306)))))) (.seq (.seq (.seq (.seq (.w4 289295186705975626 304241333673951643 71268783955925 82827235470148502) (.w4 221735093594953178 148276227802601238 130535392887244082 190212597649707130)) (.seq (.w4 195138487111582970 149680261125837970 266205103388691394 98025183386604702) (.w4 106054259535448378 285486010192434366 194012380979336598 32270686760012106))) (.seq (.seq (.w4 105632515379494914 197386051924855722 104224887076361690 266769281658984214) (.w4 233844620555786726 123641433489212722 216811841210225958 123218224426584570)) (.seq (.w4 194715969645780386 195977096699382722 49897377587207566 45530340644423218) (.w4 33571592640601894 194438197015019534 194012381075936410 77055228929540507)))) (.seq (.seq (.seq (.w4 295901924366260243 139829873851965274 255517133033642114 125898451535858538) (.w4 113224419645005886 105208752433076394 194577701680518550 192883719296714122)) (.seq (.w4 44826262372026734 219767255415592366 45530503843748922 194012380905283366) (.w4 202736807036165270 206536561472247978 47365184998941206 149680273936025934))) (.seq (.seq (.w4 45530100231378078 194012380905283366 290448780627088746 33848218514956329) (.w4 65092937446789174 19635231251302206 102251418346654610 237503855494633630)) (.seq (.w4 14855808963518814 219765043501011030 194293761475681338 18648135970788766) (.seq (.w4 65519238869615566 280561572517054490 493605732944838 188523528747425714) (.w4 44826262326418582 45952196615014086 185707683763262894 131240794094210195))))))) (.seq (.seq (.seq (.seq (.seq (.w4 104926869499219538 213713851305891490 131386565047688594 36383756915382530) (.w4 47366525216033678 194716244514637454 34270100265177246 280561572544841098)) (.seq (.w4 83674357615233990 186836873554756006 194437552504505274 194575245108515994) (.w4 286753987616214647 105910906550944654 186834953756941710 194437552504505274))) (.seq (.seq (.w4 41735779083064474 131238916954326082 79046755943530 29766878758764554) (.w4 105772221916060170 131379504310459734 222157305877174942 207946405861201022)) (.seq (.w4 291685692374983166 129269936426258038 185427595985756522 105910910846047646) (.w4 34270100265173126 83533637304130958 106054259535448658 285486010192434366)))) (.seq (.seq (.seq (.w4 194012380979336598 144998253992809758 289714547222322330 222154986703493278) (.w4 252276438353780106 254248683000631446 194293761475675778 4723985235383710)) (.seq (.w4 80855652188888462 101826564337764166 280561572517055058 493605732944838) (.w4 185568312179367858 255233325859542254 44967743070346390 149680239660172538))) (.seq (.seq (.w4 251117292187096222 38781399916971662 284364100315841750 82825045020050590) (.w4 255509036905731186 195139307244421550 194997736679871634 83111424839064974)) (.seq (.w4 106054259535448658 266066775274493166 185427304003605906 103660329586625466) (.seq (.w4 41591104022315586 71363066135434 262124480474841098 291684790637108566) (.w4 67627105613716450 210622836189239418 195135738198166410 105910906550949014)))))) (.seq (.seq (.seq (.seq (.w4 18648135970791874 266210939997979218 45531568974140826 33571592640601894) (.w4 194438197015019534 190207155921949850 44974456074607702 149680239660172538)) (.seq (.w4 202173504895423646 43989418006485122 358713562697402 76069520939486934) (.w4 213713962972946070 134616518108978570 21606324963186298 46522327743930902))) (.seq (.seq (.w4 185424851576883094 149680252544160922 192882954777988038 83676225930335598) (.w4 185711239939293606 41735778961429914 39759313307370562 29484514547925918)) (.seq (.w4 262124897184449358 34699854902009746 239753469101675770 184583995680950818) (.w4 306180751937702746 133638395115012134 185427596004098470 4720656718566814)))) (.seq (.seq (.seq (.w4 34270147513614706 83533637304130958 190213027204368978 280561572539599810) (.w4 493605732944838 185568312179367858 83674413454922990 61579820541779998)) (.seq (.w4 59463072925161410 195982705738850110 63827004413773194 67626328185964622) (.w4 269413268752500018 36388438293546062 38351586236500878 284364164799991534))) (.seq (.seq (.w4 82830018633079318 32581941912210362 29766878583128066 207946406012067098) (.w4 46798382615829926 298723120905259514 127440349075934090 84937984168239450)) (.seq (.w4 44830694927172862 195135738274585750 194856994887898258 304066575693976998) (.seq (.w4 20900086116712582 194575245108516290 92959647328175910 186832252310848782) (.w4 306605330723701690 105485718 0 0))))))))
def a8 : List (Nat × Nat) := [(2186,1020129090855113380005154029713),(2006,113643749982281690096525337),(2161,990424876846811380884868145297),(102,2832473703659022274655957283528413977535299612),(1540,129968417871567401768009887),(1877,296747494179166437925577558249222621626394),(1784,120900219836853471319154833),(1520,745988676068985877354282688241176040054896),(804,104500990092521653662534065276237177582923202488347838975742033948)]
noncomputable def s9 := ReplayFast.carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s8,ReplayFast.get4 s8 0) p8).1 a8 = true := by
  simp only [s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : ReplayFast.Good4 f s8) : ReplayFast.Good4 f s9 := ReplayFast.splice4 h ok8

def p9 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 188526694130060433 291505979144344970 119700912770850194 255092635609275790) (.w4 187961295946061634 187815881355888234 45530100103451874 119738339006291750)) (.seq (.w4 109004855065906549 120408366726807923 79030492782464330 205272007010093198) (.w4 55803936703186562 106054259535447658 285486010192434366 289291570409841162))) (.seq (.seq (.w4 187814618625021166 119735873694536930 115904638385458425 76352439110929638) (.w4 47360250232899158 194575245108512398 116603562635498722 105772286408957331)) (.seq (.w4 77056560213465758 221735033305500562 291685692658882326 115760155515493778) (.w4 194716270223232242 194575245108510854 280561572512074322 493605732944838)))) (.seq (.seq (.seq (.w4 185568312179367858 14431513344417822 113229118500181218 58619446866251083) (.w4 56507851826961811 4154871982367019 105632601173988830 29765989554914186)) (.seq (.w4 185286858490453274 105910906550949014 83114199215440006 197393442536916586) (.w4 264238201580754402 67627105697861326 116604580639344970 195136180708253074))) (.seq (.seq (.w4 185711239819892126 92958814059697562 106054259535447658 285486010192434366) (.w4 289291570409841162 187814618625021166 113229118500181218 118579367876136267)) (.seq (.w4 200481211538017190 68329470138588394 188101384872725442 55387169365265698) (.seq (.w4 234546345292010742 306177526446623266 194716433569225310 83529402297816298) (.w4 186832252310848782 194437552504505274 83674357615236250 40181546323381538)))))) (.seq (.seq (.seq (.seq (.w4 105631484587344718 118578302730313046 233836765048675750 115481227485714370) (.w4 119700856761292534 190494042463470846 105201712885208354 105910902247331242)) (.seq (.w4 266210940148449414 87329314660226206 186832252310848782 306605330723701690) (.w4 188526694130062742 305897398793508234 126312052571021815 194012926469409638))) (.seq (.seq (.w4 190209861757244842 24136656612592478 206393319939571858 74102696597196690) (.w4 104925744132858358 185711239947812906 219768087711028634 66929645942153218)) (.seq (.w4 47367500182391330 49891961558469470 92959660172183366 83676582291506794) (.w4 45107745891615998 105764418059441582 352619053253518 148134940553970510)))) (.seq (.seq (.seq (.w4 31880264576338734 194859112134149014 192745880948905374 106054259535448802) (.w4 123218409277428974 14853609717043318 186838295308341190 194437552504505274)) (.seq (.w4 194575245108515994 216667555964428791 105069375375509666 219766057040944414) (.w4 196824558127618062 3738887349278174 1487078987602002 185427295414325190))) (.seq (.seq (.w4 266205103244907922 57774738458350750 266911792788211366 104920774772459850) (.w4 32300226486012626 194716261767774210 192743750630050754 50745143967028590)) (.seq (.w4 45531569167471902 33571592640601894 185568312159698958 39451017477428462) (.seq (.w4 289709449108718186 146441765661900998 148135541813217374 97463689343601454) (.w4 89721125961272250 74893522306154 193025994568304034 185429498727961958))))))) (.seq (.seq (.seq (.seq (.seq (.w4 194997736679871890 194575245108513730 106054259535448802 285486010192434366) (.w4 188523528747426314 289289667571684746 77478204901401026 28226706599414690)) (.seq (.w4 185429644586189546 266210892902372506 226910826526479518 114780039720536530) (.w4 68190541015615110 32300467016631182 295904295151277698 122377892684695706))) (.seq (.seq (.w4 194713491500374214 195836784228242850 45530503862355994 194012380905283366) (.w4 187960656037087562 50739633563309286 186832672970183970 194437552504505274)) (.seq (.w4 194575245108515994 77520451237119298 79167210070053 257063548957564290) (.w4 105207197548349594 194575245108510814 83530106729072010 280561572517055058)))) (.seq (.seq (.seq (.w4 123499884151379338 123638323931579810 191757501543157166 186832252225131814) (.w4 306605330723701690 289291888229160342 77520507106299214 204845284855186897)) (.seq (.w4 59779994143622818 122379249820966953 204985975100999842 118996331915446850) (.w4 104216709370289290 3729670428104862 119838016503881118 194293761475677102))) (.seq (.seq (.w4 266205103204144542 92959110547182750 280561572514039402 83676582328735114) (.w4 89725884930528474 14431401546943926 53137681245736378 191757501543156078)) (.seq (.w4 106051450869323046 285486010192434366 195982615630258698 286197676634251294) (.seq (.w4 70379509056414 5805622190342330 123360117252489902 114778532339062846) (.w4 67772773647844998 105204397178422574 185707683764049322 251465449752299850)))))) (.seq (.seq (.seq (.seq (.w4 20339352450177557 104216237066624138 251435664250969110 123499819690820902) (.w4 103937377534285130 83674245947919802 266912407194633894 304069285860674478)) (.seq (.w4 6550273969946758 64393338887806350 280561572544841098 493605732944838) (.w4 185568312179367858 14431513344417822 140955215398216183 145171005048029330))) (.seq (.seq (.w4 72131164748581742 202455371753526946 247630787097336066 49891961599893098) (.w4 106054259535448090 193024611523564782 9646322647897458 102394380667125762)) (.seq (.w4 14849250356037262 285486010192434366 266205004494083478 234506042397758622) (.seq (.w4 205975080393184986 192745971183720650 143030759377540462 205976871270160642) (.w4 185707683637560642 91693022817879434 186832252310848782 194437552504505274))))) (.seq (.seq (.seq (.w4 305898851728299162 32021006445905314 71354468862906 289293765194751314) (.w4 306602560650805658 38492911216593858 149540623012528794 238203965171113874)) (.seq (.w4 77056560292108810 102252564993081902 114215719842813718 194715978226668970) (.w4 185711239997101474 19670617535223194 19668663229159625 39618807730603077))) (.seq (.seq (.w4 73823274514583698 33848622267699286 102251418358189006 223005798155228410) (.w4 19637439013263562 194856715715019174 194575245108516262 92959660213077830)) (.seq (.w4 188521102171112718 105772080321205642 143062395162755631 205969912415490010) (.seq (.w4 39759519460819078 31880264618673038 194859112134149014 190208263946573214) (.w4 305900788820672922 106054259535448802 191861950 0))))))))
def a9 : List (Nat × Nat) := [(92,45198863454762383358639227676540870690),(1892,1020124556940631018871215833236),(2122,1025081455032442849000772714526),(102,345760949545132770248177793815165800792092),(516,1094395821141704590749162791066),(1585,174245675670388456081715074507068296921117),(46,10367646692855744372768),(1786,1671692782440101752105309085022304324859662318372157792836330579034141),(2173,345760950153689242511713535586964596867102),(1016,10304065784012625383342924557582380),(1463,974586289408395070819898432173947332431665371725067810364821887282604780095275038)]
noncomputable def s10 := ReplayFast.carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s9,ReplayFast.get4 s9 0) p9).1 a9 = true := by
  simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : ReplayFast.Good4 f s9) : ReplayFast.Good4 f s10 := ReplayFast.splice4 h ok9

def p10 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 285486010192434909 289291570409841162 223251127842706670 134659759717026294) (.w4 20339352450177557 252975762258204842 89867614487516950 195135738170640258)) (.seq (.w4 266210940141639070 19671236012217502 19637438817179849 105627593338723298) (.w4 50735866729661322 190214504681374974 194716274646516986 105910627336132002))) (.seq (.seq (.w4 49892077429006786 106054259535448802 285486010192434366 289291570409841162) (.w4 305893371355141358 120828857004496607 295908598952435078 32299255752491870)) (.seq (.w4 76352439025861518 47359910788926378 194716244514637454 33571592640468386) (.w4 185568312159698958 57250782506849506 32448106406806345 194716244371770362)))) (.seq (.seq (.seq (.w4 82790570306639266 32583466625600442 196963568800039282 105772222153818958) (.w4 194856994887898258 57775275152444354 186832252310848782 194437552504505274)) (.seq (.w4 188101573974889626 119247867602080990 225961757762067550 57072721678240246) (.w4 195138194891939126 92957255121442202 57217311828936098 280561572502111850))) (.seq (.seq (.w4 493605732944838 188523528747425714 298688165357882226 237496253304081342) (.w4 57217818559188310 280561572512071814 493605732944838 188523528747425714)) (.seq (.w4 190353189104588170 107032898133859639 124483229944055930 26954456871538086) (.seq (.w4 184296022599860970 261990950009377918 29485429623423254 32300243567575046) (.w4 120409728196345898 266210888671501402 57775575976973470 186832252310848782)))))) (.seq (.seq (.seq (.seq (.w4 306605330723701690 188526694130062742 305893371270469002 205975123326342370) (.w4 118439407685508407 43984057887299202 217794529650346098 267052981258094598)) (.seq (.w4 44685263087016134 207658175041575862 262126653784392526 83668889999445290) (.w4 118715681456981410 4720454846324022 194575245108511250 45530503862355994))) (.seq (.seq (.w4 33571592640601894 194438197015019534 194012381075936410 188242131183927706) (.w4 234934083144062242 20340267278207522 207947359252585566 194716270209731610)) (.seq (.w4 194575245108516290 197108876411438679 89868202844788195 103940388337026946) (.w4 30335820259558999 262265295245214534 273245061424022414 102251418252550442)))) (.seq (.seq (.seq (.w4 108868167450434654 185427595927553622 105910906550949266 266205597031145922) (.w4 92959110547182750 191757501543159074 49899104173626662 57778479368705506)) (.seq (.w4 186832252310848782 194437552504505274 273282938801951898 255509530828413461) (.w4 67627105726955638 255371503634286922 185710780437569110 194716253113617326))) (.seq (.seq (.w4 49892077429006786 194015189757527658 187960656207217050 190494042463470846) (.w4 186832252225132254 306605330723701690 289291888229160342 232964067597945738)) (.seq (.w4 49048962515011286 105204397177771730 286087301460594846 267057104595910773) (.seq (.w4 92118710056067010 100981435188320534 83670500642721066 273245456556950946) (.w4 87610458786438454 205975123328701770 49894276461306358 106054259535447846))))))) (.seq (.seq (.seq (.seq (.seq (.w4 195138448390034622 194716253112964250 33566035029726442 195986309386928142) (.w4 44403576311488542 105490888876826522 137718150169436318 188386407689031502)) (.seq (.w4 45389229598905582 194575180575610286 305933782661141898 45530100277123937) (.w4 183596625734075658 185707683763262874 300267345423338334 183596625780477802))) (.seq (.seq (.w4 109677168733132186 238342057044680806 190209363558469394 285486010165564654) (.w4 195274650262374726 194012565661094050 136273216842698910 102245911044921214)) (.seq (.w4 135748465358217178 215682969087969698 194716270238701494 4714772607472874) (.w4 65519277542277134 45530503853574170 183596625734075658 185707683763262874)))) (.seq (.seq (.seq (.w4 102245911044917578 256782065339145058 194716270288898466 45531126598014190) (.w4 183596625734075658 185707683763262874 128424747026127715 103943695613630470)) (.seq (.w4 188386407706726178 285486010165559358 80855652049421566 63123600421226310) (.w4 149821015663641870 149680239659521122 306605953721767070 261392181276639642))) (.seq (.seq (.w4 29767269425152226 105490583934144262 297033051261308734 255372409725460734) (.w4 185146142553873206 45389229468488842 194575180575610286 305898598289053066)) (.seq (.w4 245138877198565786 7250323751898945 261983116021402478 29484802347966298) (.seq (.w4 70375186960246 32300243597859358 30751963897469406 48769793975982914) (.w4 135467621560293634 232716994087425386 47365829455847582 105908170570794638)))))) (.seq (.seq (.seq (.seq (.w4 46374387582436746 44826262372026734 194575180575610286 103095877569025418) (.w4 32587284003260746 233976982874685450 105485266719546646 83111240155075870)) (.seq (.w4 194012587007214862 135427168414929054 222155579217877598 82549140629687386) (.w4 3313079970896734 47085402196476038 149821015663641870 149680239659521122))) (.seq (.seq (.w4 32588220094846110 239472152913710178 261988622126351182 105485395446536118) (.w4 4720459141158174 45531414574727182 183596625734075658 185707683763262874)) (.seq (.w4 76356535329327434 30195082623127362 30336924066317434 30752126900699974) (.seq (.w4 216390616542419778 285909644323391786 185849602359631466 72981100053857090) (.w4 195274650262375138 194012565661094050 14434927840792734 245097482319896606))))) (.seq (.seq (.seq (.w4 242705189745368683 57775288128308878 149680278175286542 194575180575610806) (.w4 215686121692533918 242742959663288170 135319896066556357 39582469238101122)) (.seq (.w4 24421207796810958 253117234038770482 300544956055619666 85358366967667442) (.w4 243694178863091518 31884533781303154 25404110970094478 29766878583128066))) (.seq (.seq (.w4 82686493567556886 255372409804888050 185568032949214826 105910910846047646) (.w4 17099705942480106 285486010194526738 185005125889627582 45389229496142562)) (.seq (.w4 194575180575610286 305898598289053066 245138877198565786 239750192144912049) (.seq (.w4 215682754326240106 127197481723563694 32584609322311077 29766878583128066) (.w4 90707834636541206 132229388123572714 200909146 0))))))))
def a10 : List (Nat × Nat) := [(956,380152928872699248204737209512552611892706940472074270),(406,2537967529094579437513731815064241606872834346647699046429),(1400,1025086593483838170375010828318),(405,122138163206823837104685184510136408376343422201047845046396359134755693002781),(2032,320304164710345338640797899320431570281688868364337225),(102,42207147161271090118185765846577856542),(2173,2308406191493552630829867904121177482211885086),(1724,226007894687154703499938862970115395272560914372780062),(11,6085317144302300910238890115440657),(1741,42207147161280459809805628733752156190),(1532,1015377224719218776157979193349465284834529777330765483588638356657310995574947870)]
noncomputable def s11 := ReplayFast.carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s10,ReplayFast.get4 s10 0) p10).1 a10 = true := by
  simp only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : ReplayFast.Good4 f s10) : ReplayFast.Good4 f s11 := ReplayFast.splice4 h ok10

def p11 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 92966446398380017 195274650262374714 195836655451574434 194575498549207070) (.w4 188523614638641310 105350920077353483 185286828404316746 28649374483843410)) (.seq (.w4 247071573822972011 188523614702863902 101825275826084050 218078774961440042) (.w4 194009838358827166 26389144700492071 226520129326616638 188948988160444270))) (.seq (.seq (.w4 266064236800055882 263397607566019558 105489402836753686 185568037188474134) (.w4 266208109763696018 83108151929804186 93943658646538834 103373053185952406)) (.seq (.w4 82127619672837050 105207231854740742 130394702458850818 32018141630890314) (.w4 223569546873734038 123080600915481994 194855564520396190 236835287987588034)))) (.seq (.seq (.seq (.w4 146299821057180109 12745884763884434 147705074392308562 50454825591705606) (.w4 201894242893892074 46522692891253322 130402278887721298 11757458038787214)) (.seq (.w4 88175191119167818 55804065625213522 46092504756979082 32300338099193086) (.w4 45389207984472538 263677643730124802 223565256338641002 185568032901764490))) (.seq (.seq (.w4 105909527866578334 103236700992774594 194575245108519434 23998814951609699) (.w4 148267371415145174 195141824078872938 140250797873239462 148416711639499154)) (.seq (.w4 289154182024896962 142077236894439250 206956016506839506 71354654723002) (.seq (.w4 293514811597594842 86344585899745426 98025312131811074 49893142644459714) (.w4 46092908311676710 130537875225117950 192886618518524026 45952166662182246)))))) (.seq (.seq (.seq (.seq (.w4 195281122777957626 105910627336131978 103374238651192558 11900458887479626) (.w4 60877920077980098 233563097452480842 187816916331864122 233562414474958050)) (.seq (.w4 32306316749637150 257057896782430210 123641433353953430 304632025354147110) (.w4 103372048132545950 103240227084113290 146438222314381779 142077696462094758))) (.seq (.seq (.w4 148273435908970390 41025899393125306 261986818162623294 71268568079698) (.w4 148408641425703830 105910906550949150 194575245108519362 285486010192434366)) (.seq (.w4 299388352393450902 104922067573080870 914864789686339 74386731275322666) (.w4 116326670325449126 286755855925448118 7530346870932314 25263278983683350)))) (.seq (.seq (.seq (.w4 31455805782556674 148415732626689466 280561572510239458 1197293174721478) (.w4 123224967777681422 194434503257953634 304066575736051102 185711240101041390)) (.seq (.w4 42296091859850650 231310031459910270 254667691467932894 194294027834563142) (.w4 11195453162984858 88173962808460850 11619838641112350 87336216502534478))) (.seq (.seq (.w4 45252898803092418 101126828376261890 260156367596756478 105207927809186586) (.w4 49894594362017686 45530040204856182 149680239660172554 353207383692446)) (.seq (.w4 29625247746556750 240140399457017110 248058286524270582 248475997870032846) (.seq (.w4 124767775819107918 65515768468936074 883602732684610 187679163981168690) (.w4 254667691467932890 44688144977566278 354964256915490 266067307897094158))))))) (.seq (.seq (.seq (.seq (.seq (.w4 227368355280520014 263397607716494846 218081343412051222 185427295409474486) (.w4 105910893665653914 194577701678028014 2042061570113854 49892652978995558)) (.seq (.w4 47923779873211954 45389229475301970 45952196615014858 45107745926355594) (.w4 231446023071274414 223569546873734038 83955579152700810 11619838777690006))) (.seq (.seq (.w4 103381041794318670 82831521765302095 185286828370501038 185707683763263698) (.w4 83952748707251594 129098972101150614 130115009909039422 246083495083842422)) (.seq (.w4 207236971658281682 263395911039385814 194155970341178310 266208191368074394) (.w4 44826262462600602 88173421623970530 105629444320593182 263671686611278258)))) (.seq (.seq (.seq (.w4 185707683763263698 11892676406616250 212557397925634570 263391452874604754) (.w4 105487233754537238 201891133309782838 260160851684826354 126742696094407038)) (.seq (.w4 294783274460057230 105207197531178902 266208109763695770 103378507931915674) (.w4 306596977022665042 55803936740541694 63123600397895494 46094218275652878))) (.seq (.seq (.w4 149680239660172570 66787279660094622 192602424919526514 278595783117835426) (.w4 45530040015462222 105490145785349386 71354654720878 11616501616942406)) (.seq (.w4 218078581682151946 194009838358827166 105061331971643775 112240605928033414) (.seq (.w4 276487285126273958 67627105534937166 242428443541572718 185427295330835734) (.w4 304069277269955738 103377563040947598 45530280512783214 231446023155156234)))))) (.seq (.seq (.seq (.seq (.w4 223569546873734038 113791926684030346 281970897267788850 306596981487632718) (.w4 52286053722659199 75091200567871710 89298372406479670 201895265181436870)) (.seq (.w4 109848949212256206 231446023235898530 46374623850727782 45811038229957346) (.w4 45669317161190654 195281311756518650 304069298661823886 223567378090759402))) (.seq (.seq (.w4 103377352545736074 306596977022665042 28359409407926095 242142587738587346) (.w4 194577701853793646 185707683763263698 11614397052029818 194434769613032422)) (.seq (.w4 14288091498615962 294887230970203594 271555726170327642 68336973604916562) (.w4 190069532210563410 11892672111779662 192608609581337466 7389523642982223)))) (.seq (.seq (.seq (.w4 236654572860671110 281406422832455198 142641995194633870 194149927335435374) (.w4 192605190854478710 261984211152606486 218078779262307254 45811759807141482)) (.seq (.w4 186832252225134454 194437552504505274 47923114138735770 45389229475301970) (.w4 195274667442768330 105632841626747774 263671686611272586 185707683763263698))) (.seq (.seq (.w4 105913565135705506 212585253944990831 40746679105029138 278172132023142642) (.w4 194577701762702246 105490742638478286 105207433879295482 283376330890741302)) (.seq (.w4 33571592640599278 63127586255738262 194012587007214862 74805198606766238) (.seq (.w4 264798308047946919 206258376458965042 59323280220032530 131101516863964326) (.w4 184158089530646610 41908940342760558 0 0))))))))
def a11 : List (Nat × Nat) := [(2178,5152239643709849867942598369943582),(2074,2832368885889282676033973511204963584806494239),(2085,190087381297986809532015791837671960430045359976300560),(1492,5132046379392283221340698971365521),(528,28684790938254847884958178220545820161992758083595),(1368,42207147235557768861293156199580639266),(2003,2832522706646880110215409794510829620711145505),(1819,23204026012851241862929212247812464349135252299810),(297,992670987748631920645469680759367088861620130748318148302078463540995752365422227262504234235215891244492961066431534314721049160701724369740194061258612653676736997801988)]
noncomputable def s12 := ReplayFast.carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s11,ReplayFast.get4 s11 0) p11).1 a11 = true := by
  simp only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : ReplayFast.Good4 f s11) : ReplayFast.Good4 f s12 := ReplayFast.splice4 h ok11

def p12 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 4158694465150737 221731983867845214 31462643446390710 64390237778281354) (.w4 198234797562595266 45528742869271658 76165005640982 263677845828207882)) (.seq (.w4 195135738273535406 105910906550949014 306599768916173250 223567378096397710) (.w4 6549960557270410 33571592640594054 194437445395742734 46522528742216858))) (.seq (.seq (.w4 286444763977680790 122515675249444590 28359478026508894 296751340013554602) (.w4 116463009923927058 286755855925448134 7530346870932314 71268568079638)) (.seq (.w4 208925761418494870 106054345569668554 492725121914046 195138452774657970) (.w4 194856994896286874 266214315985931202 194013450432746906 212557398002307230)))) (.seq (.seq (.seq (.w4 146578319634268902 106053692745391014 185422077095117666 266210892902372506) (.w4 126460834661995930 45530280533754190 113365466538771722 130681821110010194)) (.seq (.w4 71354468991306 194013450368654662 31460770907623582 249076095022863778) (.w4 201896274397962561 242424861423247206 126454053024242598 11754803756207746))) (.seq (.seq (.w4 231445954264891722 32300956582478734 45387842184479598 123779581115571526) (.w4 194013450515979354 194715973931570574 105910627336132002 282008620240276342)) (.seq (.w4 223815391960435877 291961029856271682 304069277269950870 31460766612659598) (.seq (.w4 28649109049115210 146156592487112003 206677431926063466 200763592701448102) (.w4 48631118094468386 213992770664202854 195982903393717166 193168089197513034)))))) (.seq (.seq (.seq (.seq (.w4 54116555769316746 46374546496095502 70018762366846206 194012587007739166) (.w4 68331175358173342 131381183629266459 231446023218728474 295900571427734422)) (.seq (.w4 249041765502747438 255230589796680014 87333923070215562 194012587007214862) (.w4 306599768913547422 195844072866253762 192601338116251470 264376246108199847))) (.seq (.seq (.w4 194715973854233926 223252910172083618 264383959784950262 29203950371277754) (.w4 264101891987408014 76070340723550 32017793663304634 194434503309205426)) (.seq (.w4 266208191368467870 190209269049660826 281975415800267646 45531568974144010) (.w4 149680239660172554 7397854839805086 80017828540124298 38354446741997550)))) (.seq (.seq (.seq (.w4 107172372664228366 44403662415954678 105905189974777814 31460766612659598) (.w4 66786716963406230 266214238772861454 109567289519314078 266064657686004046)) (.seq (.w4 185427304003605906 221880645501517834 71989683307386142 255651930631641326) (.w4 67627105534942650 231446023191863258 261983742959354782 190209866153924770))) (.seq (.seq (.w4 55804881651571798 103373070366344706 11754923955915898 195274633081980850) (.w4 192745657651369354 11898212619455542 75089932319038614 109567620134144394)) (.seq (.w4 257479597881625654 195274650262375138 110027198870525322 147288561362997217) (.seq (.w4 2323034020452958 492725197021426 89726961855602610 221878910405382234) (.w4 29492498899076238 32300277927318718 109995059520667662 31457055679257510))))))) (.seq (.seq (.seq (.seq (.seq (.w4 45393644880594190 185568299190787222 149680265429456278 185711240101039042) (.w4 249078775163196826 91269710977505561 2611684889561950 105631432950090974)) (.seq (.w4 32024841770828106 87330160617920246 45528588266833458 106053692818654030) (.w4 194007587636320418 188521097796326814 185711240101038966 187822783359554970))) (.seq (.seq (.w4 102394122900411618 280248019623937942 188101385063307758 205098259450238246) (.w4 261988536149542018 32299255752491950 117031775093201330 185565533060399434)) (.seq (.w4 194575245108516246 28085969251308834 73679826845892818 307025095170001830) (.w4 194575245108512410 33571592717014234 185568312159698958 31315330448133499)))) (.seq (.seq (.seq (.w4 32299255752498454 117023425807057770 45530100100828538 33571592640601894) (.w4 147288595795345422 188523799322105226 194575245108519434 249040794850628962)) (.seq (.w4 32300608915279963 85923936970801966 46522293602159546 102389673235649930) (.w4 247213964716579019 44972497412234614 216947291500383446 2604517739009398))) (.seq (.seq (.w4 106329940742704346 239749122512850142 49894276467988758 185568037113891066) (.w4 188523816510231954 195982890500038030 68331175362627914 883138775157558)) (.seq (.w4 244253027147645346 194015099628620082 277642618288673938 233700275308530618) (.seq (.w4 1056525640210866 354375695141294 7530475723883774 263395911112526410) (.w4 233416360779650618 81841359968870182 100981886044275982 11758394352143538)))))) (.seq (.seq (.seq (.seq (.w4 194153285894865226 149680252536032174 188523614748871618 194575245108513654) (.w4 190356058045486526 147287659290237862 280250339012445054 28649108083017370)) (.seq (.w4 116885222331190494 92960334460161238 7530707652384454 29487740312297254) (.w4 32300277927318718 223288737646706702 194434503257949054 188521097796326814))) (.seq (.seq (.w4 194575245108519434 190356058045486434 115587477488343974 105062937204197770) (.w4 59609213559969522 226800079628077522 185707683680556738 188242126887259074)) (.seq (.w4 167937708534728598 166849470184231610 166005088202855146 165442185519371026) (.seq (.w4 164457066023818046 163331191885861726 162486797019583350 161642415038337946) (.w4 160798037352059842 187256122533286862 249597963664687934 185283431194626902))))) (.seq (.seq (.seq (.w4 175716413006484218 194294079281370266 169524238403834770 45530503853184414) (.w4 194012380905283366 120403208417482303 77479310067414 21604701288728222)) (.seq (.w4 200343038223390682 159249345091801890 156575251273421210 154041899171254610) (.w4 152071505612181766 197384406889337046 92114552357197274 84941970015723526))) (.seq (.seq (.w4 78886199124886822 88314146260321674 191761096627520782 33571592640601894) (.w4 285490721740750882 200202648461574334 181345779389240298 182612451145618474)) (.seq (.w4 89725747501405274 223285610996632374 194009752350167130 194856986298092462) (.seq (.w4 150241862427283658 149678899628675238 306599768916169962 157843031155744142) (.w4 4495939540322 0 0 0))))))))
def a12 : List (Nat × Nat) := [(2003,42207167550153813534383467294209155106),(1872,1557147180048715608543303021510550864207672784093106536462),(1878,2709822319516439373870297487678509805998432282),(1576,36224059348042778067087102629202116639),(1769,345766931943341604921296024345392481640482),(781,76771030317174554284781722260412301457),(1991,4888605470666813199290634983334033),(1972,114900163649950074233895412370419361286026666469242344954975434076983016931339),(821,4888605470666813338903322943447185),(1422,5132046379392283369962235722096785),(628,106758201698301546982139088975737987556444276397703738425945285677027930415177),(1423,631019134398644809742088435625407822718113297590329159167725086692903277936651),(1046,2706209148408581814529355737565781955432178456748529188646594594545698)]
noncomputable def s13 := ReplayFast.carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s12,ReplayFast.get4 s12 0) p12).1 a12 = true := by
  simp only [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : ReplayFast.Good4 f s12) : ReplayFast.Good4 f s13 := ReplayFast.splice4 h ok12

def p13 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 188104258231799897 249040799051486498 7389583772520539 205268828732989534) (.w4 103372048132546658 353546705765262 261991396618470670 14292974910376902)) (.seq (.w4 185568037196596094 194856994896287122 185711239991069634 40609024479434138) (.w4 32299255971775354 55809382815700954 74805211580007694 252976659777393854))) (.seq (.seq (.w4 499348042353494 285494003316490358 266067552493961282 185568037197649290) (.w4 103236700998669718 187820116175429006 283629344294769890 280567078798952978)) (.seq (.w4 44967017038154158 55522642328225046 85922528057165366 103372048223242742) (.w4 103236700915963274 188101384898680254 4122884158592290 75086566137856066)))) (.seq (.seq (.seq (.w4 194716270162937374 54996319813571802 194716270113914997 207798981114240895) (.w4 283659734332938518 228349691032044850 55805251009971750 280566442993585082)) (.seq (.w4 261986070838314126 4715730237068478 285494879269093378 185568299104933622) (.w4 185711239991072150 266070030756943258 192607858013179994 291650075569226622))) (.seq (.seq (.w4 115867723978309962 89727044672881454 92958045322944686 7530707652384454) (.w4 29487740312297254 32300277927318718 183037815977082894 185568299038218442)) (.seq (.w4 105910906550949270 194575245108516078 147289901376801098 306602496307436454) (.seq (.w4 290981884890618059 252979309772218447 492725354830430 109142285146464178) (.w4 147289901407473106 266214315982920614 281973435763856542 15132460657843111)))))) (.seq (.seq (.seq (.seq (.w4 14291626329441290 194575245108515990 295900571444642702 194852012734481198) (.w4 23439832370219970 240032341273677878 211746403944827810 149399022269570918)) (.seq (.w4 268742660012187950 231443158328479254 71354476200846 222162386765160666) (.w4 103091629762355734 103234179852998046 249042778892211554 193168093492486666))) (.seq (.seq (.w4 55803936961404054 45530228989167642 149680239660172554 32273100543300766) (.w4 11618902325264386 31458060791780766 207524674470190419 497071804448902)) (.seq (.w4 2330880925434670 295909741180821746 45530804669456746 194012587204740362) (.w4 185711240101040286 255376777767097754 105630547286268838 353546705771754)))) (.seq (.seq (.seq (.w4 261991396618470670 194007063843638214 89447234986677486 55809541673525658) (.w4 282821220330968302 46515554718387662 190353193399293322 265924375641495307)) (.seq (.w4 186829915615599894 493566935498754 11611047066141582 194716248817865882) (.w4 185711239914132898 191725818630575514 90003528717770358 102108713575320518))) (.seq (.seq (.w4 283663655711476626 4715343693813526 28640094026927474 296745065330049830) (.w4 266067544008753490 190494364613023498 249042779138495778 266210837149455810)) (.seq (.w4 194434503259002014 188527145110148506 102951703073104394 85781824951223830) (.seq (.w4 249181884506511942 256357164277112978 44826262381199694 63123600414279218) (.w4 223562902602189258 103092295522258790 281412547268904234 138283861714078034))))))) (.seq (.seq (.seq (.seq (.seq (.w4 306599768787064206 195274650262373714 194575455484973218 294815521081070986) (.w4 135181520827522825 105488908902407082 70426753703190 32299320165466706)) (.seq (.w4 294783381731213326 105910906550949010 92959076178531458 223562868241402326) (.w4 68331175314391934 104077187305769842 137573457077411042 49897364658135490))) (.seq (.seq (.w4 45530040204856182 183596625734075658 149680239659521378 267338814758687902) (.w4 105210268483652406 149821015663641870 194013450434581602 304067542095171742)) (.seq (.w4 194153242977700178 125467640647426235 28641897869803830 136028570226067466) (.w4 273671500214637910 138559138993609374 107032120504684346 6831929517217782)))) (.seq (.seq (.seq (.w4 30336924069858230 76040259044166 32017793663304514 294778579938779058) (.w4 194291313240770454 188380360307971486 49893907176821998 92958762564913178)) (.seq (.w4 93943688711177486 149821015663117566 194013450434581602 304067542095171742) (.w4 194151597905743706 4125568702682466 194716270332944630 41307318308872439))) (.seq (.seq (.w4 90854426101354298 138280279764307738 296853320969424742 90846123921972690) (.w4 44269935267616362 37084330339664710 493566906269830 278590221389988750)) (.seq (.w4 138697754973899858 194716240255192902 103240227084113314 45530039980335626) (.seq (.w4 183596625734075658 149680239659521378 89306944110826654 295237819486771126) (.w4 222444548951310857 134760317678453494 103093335082206594 222158259454809446)))))) (.seq (.seq (.seq (.seq (.w4 137430391698657015 102949475141354310 11752557628949398 139401356367302130) (.w4 21606324944836778 213993165861094270 137860158830878526 46522748775110002)) (.seq (.w4 105910906550946734 72973910563692994 44967742843192590 183596625734075642) (.w4 149680239659521378 214030768184693918 261983820309791557 216384242779358094))) (.seq (.seq (.w4 138138051860431742 105910906550949258 194575180575613378 26389036183295134) (.w4 127586803251217534 11470880549962542 355741447162726 102247234886895054)) (.seq (.w4 46234852762256206 239754306725156886 105485567387180946 213575742174595602) (.seq (.w4 11755508144868822 105204427209507146 188380360308102562 49897085528904942) (.w4 53129787023493714 44826262365735278 194575180575610286 195841882395186570))))) (.seq (.seq (.seq (.w4 68330608344896962 100981400797220311 41307683468414842 193025384684656630) (.w4 261986053852960102 32299255752491870 194716244371243918 98029409551848866)) (.seq (.w4 149821015663641870 149680239659521122 493476883010718 352837133115314) (.w4 261987093061245762 216386656550984350 215828727435958198 213995566618316246))) (.seq (.seq (.w4 92966467820524778 149821015663641870 194012565669483618 138699352600154270) (.w4 1900761414014915 46517929740930822 128290499371538414 103372039630166762)) (.seq (.w4 32581675624372658 492591948693990 105490742631793486 31461346461813038) (.seq (.w4 213995553907609450 194715973931567966 188386407539086754 185005065873200366) (.w4 214027924915684914 0 0 0))))))))
def a13 : List (Nat × Nat) := [(1890,190084275395131339019557687220520063666258530674163743),(1469,1557195826040240136941276776377216603459318861074140504095),(390,37636700362098304069890586433272795673807533891595),(2015,673482905394121763188654571531),(1300,281787864564065672826280782999401376522271),(2067,5132046379392283279890243174686796),(258,1557178612381753132702687893160034887104526248214433759246),(1876,601677549404832365755102388253),(2150,68626527244595145501144723838792245386),(1437,4421882244633722277073455342149661),(1368,5152239643709849867942598369943586),(2109,5517478991578334194032992543948810),(985,5152242132587135441208919347437641),(2097,40214035448253811025690325960879079497),(981,2832483234058207109510378052708975771212079135),(885,1557195826040240136941276756089846172264070381348352958495),(1533,180356520497056849196176463046009454429227702898917407),(1520,27470154364436151592791333751394166574584674174520687690072068)]
noncomputable def s14 := ReplayFast.carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s13,ReplayFast.get4 s13 0) p13).1 a13 = true := by
  simp only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : ReplayFast.Good4 f s13) : ReplayFast.Good4 f s14 := ReplayFast.splice4 h ok13

def p14 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 149821015820666121 194012565669483618 214030768279589022 105482749697269013) (.w4 213575742102511514 188386407568842142 195274650262377710 194012565661094050)) (.seq (.w4 230712615604523166 50457767670121114 62841537157209018 238344762830817758) (.w4 111394338457984570 104223280839854978 39765403759877898 17100242668159858))) (.seq (.seq (.w4 29484518843154434 102113042911265614 90707834636536898 216393069113838058) (.w4 111256392703219638 105204427210162510 188386407613142162 186693915544065262)) (.seq (.w4 80855055049102474 92959660204820018 195274650262374146 194012565661094050) (.w4 83674417742155934 192603485703839642 30158645194465802 40322220314919206)))) (.seq (.seq (.seq (.w4 91275577709498234 296885807054391146 261986053852957786 71268568073450) (.w4 37085305459770262 31455724150128774 184726666073800718 194716248817732466)) (.seq (.w4 186694027215705506 195274650262374994 194012565661094050 284644123729662110) (.w4 306602496174004162 11892672202970243 109711458771569711 149824413205599362))) (.seq (.seq (.w4 185709053856519266 29595695344324454 105483737756270598 31461432170709902) (.w4 184725746813837662 183596625681389506 194012295192712546 105910906550949274)) (.seq (.w4 104357596299105514 146301053723674554 251851369699410302 68196227329365522) (.seq (.w4 45530340747840402 46093664239420682 45249608842282266 185707683680552194) (.w4 254497478780980058 24525142704588970 144332683169432302 61717892137163154)))))) (.seq (.seq (.seq (.seq (.w4 48627622137628374 186547985616149146 107172527272959178 194013450434844062) (.w4 64388614423777438 93944388835149138 49900366753236222 46516864532415758)) (.seq (.w4 32305578000058706 194156644599270338 147707045873229947 25403681486217338) (.w4 186836160500924426 201891163387927870 259177450073167822 188383061833749902))) (.seq (.seq (.w4 57774442105609614 44967171612542222 102815931643135226 12605284580655458) (.w4 102389733344740650 306599893563411322 223569546873734038 306918945079629194)) (.seq (.w4 100559020887055601 92959673214897070 194012587007214862 31709076925649054) (.w4 261983798821323894 259274603397453198 141935180990319386 33425164222798246)))) (.seq (.seq (.seq (.w4 106048422716839102 186272570754272090 31598785220384514 284219647777637266) (.w4 259177450203319930 185568303572650874 105910906550949270 107318088155079106)) (.seq (.w4 44968189658733966 263671686611272954 65514823455283410 57775575840392706) (.w4 88173421623970574 45812635925284126 45249608842282258 105207193339888898))) (.seq (.seq (.w4 306604574981951646 104920186278552083 53839629162057734 264488466012769138) (.w4 146296844657296110 14848863748430702 194151696758938942 18829577032768910)) (.seq (.w4 194851784955593821 40747966653765030 54538978704695242 147570796490065306) (.seq (.w4 36664158234151714 34270710155907058 191479393806778382 243272743949114090) (.w4 194012423854430262 185568037188471726 266208234276066710 105626047139878046))))))) (.seq (.seq (.seq (.seq (.seq (.w4 194151696704015218 147707045871518231 263392737073632602 196120926364174862) (.w4 185286828526868074 223564775340450242 195274650262374714 105629152359421322)) (.seq (.w4 293367867985267215 194150519850601986 12878856763679170 42574303584518618) (.w4 197813134857667978 195274650262374994 46516503915992570 71354724981170))) (.seq (.seq (.w4 83957868439084358 105206939894358538 18792729530045834 46516302030250130) (.w4 26391485529489943 102953937608705158 235812407269465314 45250227270386198)) (.seq (.w4 39758849425999106 47922817785988282 103232315697595806 105490145848789946) (.w4 185286562067975026 197813134937888066 195274650262374994 46516503915992570)))) (.seq (.seq (.seq (.w4 71354724981170 149676881022098758 260722117888644254 288169286865199626) (.w4 145320804853645847 77619905314754546 85364964153428134 223567425209966470)) (.seq (.w4 45531616258886014 45249608842282250 105490704131097858 185707683785676282) (.w4 36629013510556590 26397120527008542 68191777733543046 105764795932282370))) (.seq (.seq (.w4 141934888998601614 197948190253580302 261990872830514678 189928459816606466) (.w4 194150511293041166 194434498954857390 304066575736051102 83955849844165610)) (.seq (.w4 30892310380217606 195274650262374994 231446023258840306 263671686611280402) (.seq (.w4 185707683763263698 106051493722098191 30614911530769154 90568553054673730) (.w4 32307210290272690 263673060970792198 306605897839744430 185707683763263698)))))) (.seq (.seq (.seq (.seq (.w4 241578919483509074 96759503680379838 92677016989795582 198096259136293474) (.w4 106048968296568314 107315545604301062 185707683763263698 196226008120625962)) (.seq (.w4 45812880772374014 105203027093685502 249850822371774622 93523799856974086) (.w4 218219735861362910 33149380175529090 30476712152858626 266210892894243758))) (.seq (.seq (.w4 149680239686522266 216104150782383262 90570314155494186 123078539246766230) (.w4 190071787250324878 282813363733826063 46516503828437762 83955665085599902)) (.seq (.w4 118150923390096610 90609037586402730 261988536180350125 29485429406768286) (.seq (.w4 30758187129569282 185711239996576922 8374860911711642 9641503861973002) (.w4 119978754167603202 245805717852982182 45818386919132570 89721529933170710))))) (.seq (.seq (.seq (.w4 116461197295033090 56931434431973902 59041736735659602 149680265429454110) (.w4 185711239915441090 188242126779258266 100563530415805730 304069268613702154)) (.seq (.w4 307197314941392154 45816711893163517 260442760284933062 188521076238386018) (.w4 185707683763263698 205092547155790162 186829245610263418 71268570701078))) (.seq (.seq (.w4 185565219732915094 194575245108516246 282813363733826135 59464430066539266) (.w4 83955579152696618 190353253529097434 304069268613696298 243303160743234135)) (.seq (.w4 74030233886793 15138121457402602 107034551532716106 99152766811310206) (.seq (.w4 99297721977478638 45248474838403502 198096259136293450 186832252252788218) (.w4 6693743038497722 93135874148467018 0 0))))))))
def a14 : List (Nat × Nat) := [(2022,2687521584288112641371270870759817133464772639),(779,5756032722672384483359),(2178,628935503382550032707836715081),(380,1025091429482237513023389671454),(1852,42374030936451934256385820203240259657),(224,67100032081581084366151710),(1755,931005867666351573081392586793),(2180,2687520223158036445715528441471412097323180066),(1535,8417833883661234115745798243360841),(215,296747494138574378899364430618778262544398),(2182,2687520223158036443234509911649439862462103582),(1728,144474900589715786290544798),(661,78813595556714966010069318403367655630573460785830063921939029501205701777709896971160025415498811992521937357365259)]
noncomputable def s15 := ReplayFast.carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s14,ReplayFast.get4 s14 0) p14).1 a14 = true := by
  simp only [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : ReplayFast.Good4 f s14) : ReplayFast.Good4 f s15 := ReplayFast.splice4 h ok14

def p15 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 68337424458779221 190071787081763626 105207197531185682 304066575735657626) (.w4 266214315910305006 149680239686522266 27662927727793310 1760024182981306)) (.seq (.w4 25403148880248858 230879860384797870 33426177972443538 148692221099574114) (.w4 102248927304029374 254526984175295970 97326516768415414 12459741023633834))) (.seq (.seq (.w4 185284049526661614 266208191368074394 12596067580188058 50598165805073514) (.w4 107321141743125758 59047422986355606 188383950939949206 45670713062007306)) (.seq (.w4 147426610264346614 45389229470327234 185707683763262894 306919202716454334) (.w4 231022741314408393 359576810491918 148692220937703550 269163566992528574)))) (.seq (.seq (.seq (.w4 213152911249840906 186410022604314218 126453597680899254 130675047859427746) (.w4 274656443531731474 134061264543877270 188383061833747374 194577701867424746)) (.seq (.w4 45107746133053534 263671686620840854 57774390460094674 84654984415087374) (.w4 123784580318168342 149680239659125074 277327607325365406 26396351555502878))) (.seq (.seq (.w4 146586746340577226 271278907064391162 185284114006087734 30897816734209174) (.w4 55809236934000642 82121709624691470 123784580317644038 185707683763262862)) (.seq (.w4 143800343446752186 263391139548565633 105205660042726342 195282544507164882) (.seq (.w4 149680239659126206 197954541369136286 106051858784914086 32025816770612158) (.w4 130675112301233002 239051989363265526 32302292349028638 71758209025286)))))) (.seq (.seq (.seq (.seq (.w4 263673069603456258 83954410897479086 105207197633681618 185707683764049310) (.w4 107318088262814658 183741085781697034 292249467177468890 140248048939238046)) (.seq (.w4 304211552304565138 195134312358680970 45389229462979906 14993110388250030) (.w4 146443294598962574 227651847844764822 40743505296164026 26529229428038958))) (.seq (.seq (.w4 14990327190324074 100282240194515058 148270150248501314 204287222758839542) (.w4 99580811976842046 192886618381027654 194012587204740362 185711239915442334)) (.seq (.w4 90989343970104730 306605897907505574 251431290882722130 265228419157658958) (.w4 257060757052916138 302946263452812582 64388923542275326 191755044822387130)))) (.seq (.seq (.seq (.w4 29487740312297254 70375360627406 493566934451130 103380397544251402) (.w4 297878026136784106 188101389292999974 266911298852295926 194434503258084746)) (.seq (.w4 266208234312245698 195982929162998942 83959268474947918 40743715749532919) (.w4 244118092170595194 133912164723792510 134619464417745066 105062890918840446))) (.seq (.seq (.w4 89862408972077838 45537298590799114 257480620304700950 107316902749345198) (.w4 102392460743744910 83952688578368958 188801426120837930 94371351557740055)) (.seq (.w4 359271976469702 40885260519801618 186829460592987406 104922076158827838) (.seq (.w4 227791250716298502 81278929885928998 45536306328439230 47500283227735294) (.w4 93522889334658534 118578831009057358 115621956373255434 194008047461926554))))))) (.seq (.seq (.seq (.seq (.seq (.w4 188523614646768794 102392460743744910 68331119435385166 42574375773902118) (.w4 265783711152799746 253260230772851550 188523614675737470 107177535347826062)) (.seq (.w4 9184047779480426 219217287386230 288583205597806594 1478566142217082) (.w4 296185624206574442 106192226903460346 49893988771633786 194575245108513770))) (.seq (.seq (.w4 297876703132059982 306599180505912854 253260230804276063 186550897441184266) (.w4 215542987535357102 86070013102984058 83386994093137842 495113172747670)) (.seq (.w4 45249587186696202 92676565973533626 263395911112526434 280567306338376466) (.w4 45531075083045314 185286824132019038 105909527866184858 185711239991071978)))) (.seq (.seq (.seq (.w4 90989344057136538 297876703110957866 306599180505912854 86906844555412319) (.w4 231027417253909950 98735076970138538 105769907098819058 32581293361797538)) (.seq (.w4 33428321023098910 234125657370854246 106048620446291134 83389992211257834) (.w4 44967017033173474 92819201892877574 194010151828920494 304069277261829518))) (.seq (.seq (.w4 266208234312242410 83812299085517982 297872979404327450 306599180505912854) (.w4 59040910770406238 187960724819215198 306602380265985250 247069068693834066)) (.seq (.w4 148135159400304530 77617448665391251 221028584300937382 100279981179473414) (.seq (.w4 194857007806356286 193027351631962562 103236752549677922 95180580290368906) (.w4 293368881515399734 206533765438704178 224552682250765678 29484505963889770)))))) (.seq (.seq (.seq (.seq (.w4 105624415063842070 149680273936029066 102392271875413150 190209865955477838) (.w4 46516886144619878 31315330448135931 33151673763299542 231443785295397702)) (.seq (.w4 185711239996576922 14567078651991450 222158594320958626 290554913420939206) (.w4 145460167858259626 23714578367975314 5840796990243506 148133235342515558))) (.seq (.seq (.w4 105770980858596130 39759532333794190 634093969539226 126311906536390662) (.w4 29485407929041082 261985989282038606 195139380253366010 194716248817865878)) (.seq (.w4 304066575736182178 194575245108513770 192886609925835290 206992807242044782) (.w4 148235615497164985 281375740700727034 126318211641972978 30757992944994638)))) (.seq (.seq (.seq (.w4 142074539778153279 206112119821503398 100000769584729022 6692519110449334) (.w4 105910902196207946 194575245108519362 222617412933195038 288864671954437013)) (.seq (.w4 105067984930147194 224690628034106642 238065851993759674 95355964317436714) (.w4 99573317095327666 98025312131811922 44967150147405638 191619976828224782))) (.seq (.seq (.w4 195281122777957626 149680265429456266 185711239915441090 306599395156497818) (.w4 299390139102857554 119838295614096518 73959845796580758 195138194927197542)) (.seq (.w4 114774567998788758 230320663227501478 122373615018347955 10203637803322766) (.seq (.w4 118994274406957358 73961314762955266 99575000891984806 45529554639981138) (.w4 25404110938113130 114771432491261734 29766878681563322 68912786))))))))
def a15 : List (Nat × Nat) := [(596,34231779186566733332014135169958617122),(357,2843674446191249369861762977839212389079326750),(1341,328066266465286064340732240352748541067294),(1595,4421882244029259367276588732530719),(897,153542988070079809621434525),(1743,4421882244029259367266140754796573),(1470,328066266465288545359262062324983402143778),(876,62478746314886159473130406894465622041),(525,7003704784308355340812589973326535414939472158249279098522275976439390437963607232571514669997083202343765898808675694370824)]
noncomputable def s16 := ReplayFast.carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s15,ReplayFast.get4 s15 0) p15).1 a15 = true := by
  simp only [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : ReplayFast.Good4 f s15) : ReplayFast.Good4 f s16 := ReplayFast.splice4 h ok15

def p16 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 261990872701012021 224549886072266526 194856994896942474 266210712615979970) (.w4 90989344055956638 262653595765511458 217090777925616414 45530280524061018)) (.seq (.w4 33571592640601894 285494879269093378 122374400785318306 85929322755858206) (.w4 123500197689631150 185568032901630006 306602371773961622 83815112280841614))) (.seq (.seq (.w4 188101384996587858 73994154085521146 33152240623752381 32302090403513614) (.w4 105629268399692614 185568299077799126 306599395254015382 73999050428057938)) (.seq (.w4 198795436873816109 231021049018916346 257060679878115402 222301488055913362) (.w4 45530804510066434 33571592640601894 99996723519226386 245384523403689998)))) (.seq (.seq (.seq (.w4 194010177499103422 188527145109886106 83815112280841614 188801902862207514) (.w4 206960285745091810 94795255258122294 114356753441818070 187960647514000302)) (.seq (.w4 94507570704718707 102815845800806106 197251817039272818 149677529584567654) (.w4 195839339735094430 190493999516947906 116714107466091306 264801125628975402))) (.seq (.seq (.w4 153619660934152350 185427308261085474 106755121021261218 5285735820005638) (.w4 154881917326000298 156292238695403846 158967822934806890 161078958276940218)) (.seq (.w4 162767859678515694 164738240351638046 166287258963612246 167693375423058562) (.seq (.w4 168959991344468202 170648811141533902 150382896287518906 172897479998247706) (.w4 172340212264672750 32021268472990654 14855349227816606 189790269124447450)))))) (.seq (.seq (.seq (.seq (.w4 53130993949411970 45249918079665446 63123720705082622 80855209703836242) (.w4 39759729963895230 191755822174109878 173881177600499494 173178387834276806)) (.seq (.w4 30474418854239550 194009898524547902 150243215383268270 149678899628675238) (.w4 188382344684571586 185711239915443350 195841452906059162 194712872950502802))) (.seq (.seq (.w4 190353193400207898 174730911173773366 176982766921913202 179656865102500794) (.w4 181768004739994634 183175418279302198 217090644713084430 206960290033246730)) (.seq (.w4 194431402293400466 180536676277752706 168819713417482905 170508537509515902) (.w4 171915895214511490 173323240034472530 174449105583018550 175293504744133146)))) (.seq (.seq (.seq (.w4 176560116370444802 177967465485505002 179515547793822162 158686803244814770) (.w4 160234455915500754 249601056038525350 225539382230584694 247666465196676386)) (.seq (.w4 5842940178925805 31880243018796450 195133513553747570 105910906550949018) (.w4 266208526195827138 115232334202868894 232993267819022133 102245864792722806))) (.seq (.seq (.w4 59605841749286274 155449317005532030 152634485631684906 151931644296893446) (.w4 1201811447419938 46373017614880966 154887165771579814 120261556307558586)) (.seq (.w4 87609440842224718 182469394382260730 238767048310983930 63128973564381758) (.seq (.w4 80855209687059026 150523345951462794 150102434903167150 185427389881061534) (.w4 266210622314058626 102391339765535902 176279633549792014 83814347784787394))))))) (.seq (.seq (.seq (.seq (.seq (.w4 188801902661408158 206960290033243362 198656554777118774 306603243462792286) (.w4 10063483361006602 277608241374106746 185988158059387398 207243014687755194)) (.seq (.w4 25403148890742706 351858830543578 7530475713004806 243835736780900942) (.w4 280567306338372074 45531075083045314 100559020804611550 188805656446965786))) (.seq (.seq (.w4 149680252536034698 266214315985931202 83815150943802526 13165970092427602) (.w4 146019570158207642 140814280360134018 230043832334879634 102389733309880130)) (.seq (.w4 47359966648407490 193168093494973798 45389229484475786 61011069190997938) (.w4 195274667442767814 209528603137742218 29485541244083477 34693072966975490)))) (.seq (.seq (.seq (.w4 32587053144376491 186830035846759622 145031152167886142 30751963881736230) (.w4 14572723383900014 149397398801029290 231590012031932026 99574944938003238)) (.seq (.w4 95076894365517418 191619976828224782 86907200842303638 195282432940508426) (.w4 149680252536034698 266214315910302658 123218795825009822 231628000815813878))) (.seq (.seq (.w4 268318544927856205 118292511159944514 231589277487535398 306602371671594378) (.w4 83955673617336654 276766370993775042 188523885231806162 47395163905395550)) (.seq (.w4 199923875107375617 47365429952058858 188521136478686138 59464146578508778) (.seq (.w4 75086506103964995 191615535791409546 47399239930942750 206112467689080173) (.w4 225253406248081650 47367349847658646 98026196901759758 192745880892671370)))))) (.seq (.seq (.seq (.seq (.w4 257480620251485470 185707683763262894 83812299189849066 304065905715514798) (.w4 45537138470656438 55106764774378438 194013480416510818 302664598580988786)) (.seq (.w4 46515554734902734 188803101048116618 187821245862054226 206146681502242018) (.w4 8804934464376221 153619660934152494 155590015836950818 153338306219938134))) (.seq (.seq (.w4 152353182452355474 151508791881306554 160234241386418646 120127063437155858) (.w4 150241862427284874 149678899628675238 154887342038782342 245379605726298302)) (.seq (.w4 32021014859814178 265924392633303966 105910906550949266 266208655057551434) (.w4 33571592723043486 194429194763567118 196968343870346394 196999857073755858)))) (.seq (.seq (.seq (.w4 63122990677954757 161923408977793390 163612310379237894 165723432835945018) (.w4 167130854965581190 169945673453998750 172760517713269490 174163576156394310)) (.seq (.w4 175997583028065122 178671676913423266 181486521172825066 182753192929072174) (.w4 100140321639699542 180220167245734410 171634729498514322 188382344582337982))) (.seq (.seq (.w4 194712872950502550 49893975898527198 186832252310848782 11619555130934202) (.w4 194012380979336598 206113610305310158 123217116527269154 185283465650967798)) (.seq (.w4 52990801888580307 200345074052176174 234545924304340314 14852978485695762) (.seq (.w4 32021006452198742 265924392633303966 194293757096954810 188380360307971486) (.w4 169559225199823182 0 0 0))))))))
def a16 : List (Nat × Nat) := [(1756,34863530849462645517047550940895718107944850249517647513444116259441674181198304257641463521856716828),(1341,40047151668125740275968291058685124642),(298,23021260149395292448612026000040171294195559276555),(1645,34064753501385562039118788523985223710),(336,34064753503866580568940760758846300194),(1600,11450770056367529787550697461001867052897303811998709973270559),(1464,34064753531101261433219126806627033122),(1399,626186021666310404476887852024205000450124),(1204,7036098454350775479973349552030108362706593072094050624752495602565598830153763838430664398043121327602160593834650845195)]
noncomputable def s17 := ReplayFast.carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s16,ReplayFast.get4 s16 0) p16).1 a16 = true := by
  simp only [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : ReplayFast.Good4 f s16) : ReplayFast.Good4 f s17 := ReplayFast.splice4 h ok16

def p17 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 83107009440846545 194015189757528390 87610458822346214 33571592640599370) (.w4 185568312159698958 180642040422405358 182049488306902046 198656554883683390)) (.seq (.w4 245379605644383326 304065905654437154 180220167245734410 157982669107827134) (.w4 156430072787964278 6689757452898638 266210721114688754 154460838901651894))) (.seq (.seq (.w4 152212247396028694 150523345994322138 150102434903167150 157843031155740830) (.w4 273138615094644975 28083616721477137 120123142155075658 265928138027895338)) (.seq (.w4 6690960071789498 1202206616264078 273104839294911882 106054259535448090) (.w4 285486010192434366 188523528747417930 116608497493677450 188243458221217506)))) (.seq (.seq (.seq (.w4 304065905654437090 152530014747828746 265227791916406469 32439993213584198) (.w4 194434503292814230 265260919142948238 187257715814897805 1478544894530758)) (.seq (.w4 6690964367021450 76306709421454 104081777533223750 196822801496343570) (.w4 34976532277035970 120122193178597034 115053891045229290 29767488523665418))) (.seq (.seq (.w4 265223020426236142 63129098025632178 64389627954399546 186832252310848782) (.w4 33566936830641182 124341586087575586 11611047028793266 188242199810477298)) (.seq (.w4 123222738467886306 194009189723870454 194293765761471886 105910906550949270) (.seq (.w4 306599893470224834 83991034141285774 34692596472420833 46378665612607526) (.w4 15275942499256038 307622903137901966 66217609124057185 258046567917357858)))))) (.seq (.seq (.seq (.seq (.w4 105061379189576822 104920439689642682 46803652392456198 15271261166047170) (.w4 242287061729611838 53697401453221370 201893778951439058 29769215045468170)) (.seq (.w4 30477661555852114 188523807920950202 44826262464437646 45531616226117170) (.w4 45952196631921930 105208567625747598 237073675713710366 45812636168033514))) (.seq (.seq (.w4 12877611362878738 39758969688621458 194013450498932738 194151344646328478) (.w4 26397213687914946 194575245108510758 292665439020425347 106613051965119026)) (.seq (.w4 214977808493118182 146305554957009898 201889561379539434 31601254918199246) (.w4 105205780129323426 57778402056803754 53129817088132366 259175319720494334)))) (.seq (.seq (.seq (.w4 45670713062003946 103372984457696686 12318380680613498 263671686611279882) (.w4 185707683763263698 83953363095718890 201853252984182158 100002835533597622)) (.seq (.w4 288582591402806246 113090618514801558 149680243953965266 306599893577831582) (.w4 21041011512674642 209214714037994214 352618992836618 261990872632460422))) (.seq (.seq (.w4 304067812603528034 32158526856921795 194718310250644302 17634572101555618) (.w4 18653423071985766 42573105457332258 262828013270401750 40743741263517066)) (.seq (.w4 194575245108511550 140248100670840111 144468863697362686 104920594344910662) (.seq (.w4 45530542625332526 44826262347777290 256920809920599398 266211738843944594) (.w4 304067812686369950 104219312084916027 209214284410331178 64393343191549062))))))) (.seq (.seq (.seq (.seq (.seq (.w4 256920809782969614 266205197801690770 304067812686369950 18510160327120699) (.w4 33428355382845254 209211978227327090 194148793285941810 55804379261506714)) (.seq (.w4 256920809782969614 185711240022393258 24884630480033178 26529229184505633) (.w4 194716270233321818 104927813080293826 221735093327169310 288590227842728854))) (.seq (.seq (.w4 30752569305402234 255509367658580474 105062929740797586 251572785390098254) (.w4 86912174650363970 204286312125371758 90994927572032930 304069285860671962)) (.seq (.w4 194577701867424746 99573699364194642 194012587007214862 54782577542631582) (.w4 143595569023879230 105204478764850938 195274650262374214 146302286494111114)))) (.seq (.seq (.seq (.w4 22308091533825422 26108077792232550 279020143065760438 194997736634778758) (.w4 103236885673876878 25403466933275590 633973707833354 194151868703376214)) (.seq (.w4 53840754471896227 279863438502593698 130396519407097162 263393433055726526) (.w4 31878018453148782 104222877112278982 4293436170241130 11892388633059254))) (.seq (.seq (.w4 223564951518125382 185427295414326670 304066575736051102 194577701867427054) (.w4 92958573574687058 46094218275652878 149680239660172570 31912734534341790)) (.seq (.w4 39336465171553533 11470279461635174 351850200370090 29766882877840118) (.seq (.w4 82832007225480662 144470255198078018 284367441972629618 222298846523101302) (.w4 104219226361499590 207946406030154334 190215427853844614 266775767017914434)))))) (.seq (.seq (.seq (.seq (.w4 103231920596650522 83108323792454106 194012587007214862 194293761466504618) (.w4 149680269724554654 306602371773959106 83955849769196942 257066366293934555)) (.seq (.w4 209067220504741170 288583922880940922 280560326948095246 29769215045468170) (.w4 30477661555852114 107318088160316346 123080669670741210 103099489607030158))) (.seq (.seq (.w4 33008634213467679 4996182984824594 194015971400417402 185711239996576922) (.w4 7819770724849050 74242231414496558 57779003374373798 193304329715779122)) (.seq (.w4 194434503257956134 194575245108516078 190493926592943322 257060293208511938) (.w4 40647229220261290 57497773113939765 14996567698112614 21891630869186090)))) (.seq (.seq (.seq (.w4 186272626440342438 285493041215636458 32581293368083446 351845868831942) (.w4 234117831964689338 89862125511709886 47647484570701134 185286824271743834)) (.seq (.w4 194434769538061462 194575245108513730 190353189106423010 235949669941318950) (.w4 86907961108530718 194147874254425370 40647306448806338 194156708921677753))) (.seq (.seq (.w4 194575245108516246 221594883245050822 46803893078396338 44972149548976634) (.w4 45531251160058450 40043051956245834 34270710138737854 493575591232442)) (.seq (.w4 288590228032785598 40605920098328498 105207193209346610 194716248809739690) (.seq (.w4 185711239915443438 83953225548633498 86908175833699778 16681148604550426) (.w4 207765400021177742 1337244514059502 119841706046595582 37854346))))))))
def a17 : List (Nat × Nat) := [(1940,133595712046410936823988378),(1884,36224059315847873753165069848521465882),(186,253694215392584095992848311577044804092040714446413849),(596,4158295105149604741103367739744290),(2080,1570587220761009614049018391432586906524386689724153203178362514980881),(1676,4503011882746097503876036172521502),(1867,849314844715670936534673321228687883331938577489767107224060655968270),(1896,8356897516517362267382444834521116),(1982,2609485309813021224321819298995073750414123039),(118,328066267073800447852300762115855006375970),(35,1806534604596310556432764813136427920216170510),(1518,273906784330482494059445554981254960312024575858982929),(391,22016154500043352441165652896717499013740104007710),(288,5715336902769492696686478522834015024372463589878683672079199120478265348)]
noncomputable def s18 := ReplayFast.carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s17,ReplayFast.get4 s17 0) p17).1 a17 = true := by
  simp only [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : ReplayFast.Good4 f s17) : ReplayFast.Good4 f s18 := ReplayFast.splice4 h ok17

def p18 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 303227798782674049 55102495801936666 185568032901630834 306599893470221718) (.w4 188101591152139662 108584897288148198 16686671756855634 302938833160537631)) (.seq (.w4 2888355008552742 207939765920533338 285486010165560250 55102276492925974) (.w4 185568333549341978 306602371672118678 123080871531978126 83950420858705294))) (.seq (.seq (.w4 28085200354124226 103656894745477698 30476836944283154 224548365667339194) (.w4 191758596760340922 116322276733296422 252978815853595590 221739160835132246)) (.seq (.w4 20900541634647830 2330880899481734 83671213633503570 190491946538964418) (.w4 16683124179146018 195135738273535370 194716248809739410 266214315985936834)))) (.seq (.seq (.seq (.w4 16715138871399582 77196498964520581 133070076293487286 65516369707213310) (.w4 250169387620174906 99573166770948454 45107745926355594 45952196631923630)) (.seq (.w4 45389229461149906 185707683763262894 200628945489140407 67627105561019698) (.w4 127300878814874506 103375046020235614 84662406298803142 99573609192032542))) (.seq (.seq (.w4 4293479149799674 44967034173457686 45107758734837006 263673069602407706) (.w4 304066554260559278 83959268490155246 149680239686517210 62987410385638558)) (.seq (.w4 273385403873428742 120965909464293134 208924945529250302 263391122236309518) (.seq (.w4 223564569104555286 190353120349328778 4962984141458770 241963080572935262) (.w4 92823329312016126 208930842595499610 149680239686519726 262941156844835998)))))) (.seq (.seq (.seq (.seq (.w4 32304955361662126 207807244530682822 122515103914328482 120965909464293770) (.w4 107173583833333902 194293765761602954 100566214846125462 190353189106423010)) (.seq (.w4 1340611819014294 185711239996312914 237359908591867290 48064328375540610) (.w4 55522337210959102 194013579154490938 188098722113982622 194150970865816798))) (.seq (.seq (.w4 74808316695583619 194150683279165526 65375597821728531 120970247307992846) (.w4 102245873434037190 33566017867945150 252984347660320902 77341591478927706)) (.seq (.w4 194154707542805522 194716248809739690 83955849769196942 240635277317311274) (.w4 257340561273195069 77196872654331302 191615480083843666 194012587204740362)))) (.seq (.seq (.seq (.w4 100560210515398814 292214064703932746 94367812495278866 106053903108474966) (.w4 280560640641538822 108158458542361362 45248474791216398 57493035720967498)) (.seq (.w4 291544087541515878 86907759381513858 266210712513486246 195839283981784222) (.w4 187960656097249610 291580745025262882 12314571082370233 492721061560434))) (.seq (.seq (.w4 104217130213113866 89305377566300634 82410361697405894 45530276218604106) (.w4 102247166164010262 57633756029585002 77337038899846286 185568333549341094)) (.seq (.w4 105909527866447254 194575245108516078 90989339762166570 190353189104587994) (.seq (.w4 42863139272234278 194438183881867390 194575245108510758 238907906088403483) (.w4 241576476670888082 188380330130348766 63122762919381994 280561572551002818))))))) (.seq (.seq (.seq (.seq (.seq (.w4 261950608540767470 37084330528146246 262405062100976590 227786779822465034) (.w4 45529636244359874 185568299270215030 195980227622933910 117310509959678490)) (.seq (.w4 240598589962656910 107180954047021530 102246234359104475 186274615188327702) (.w4 207659145564588990 253258104846223210 33566043444412430 263395911054459830))) (.seq (.seq (.w4 194007686506023402 194293765761602958 149680265429456278 188523614748871618) (.w4 190350229774863146 257346346619699238 291543645093305742 306599180345612982)) (.seq (.w4 253264908061279195 205271963997768570 273102799194623254 193311721359082302) (.w4 194434503257956134 100562688714020254 187816731750766014 1342819552924898)))) (.seq (.seq (.seq (.w4 89726086791765390 205239224638965846 72084854737786 186832020152191242) (.w4 75092231196973574 118580411436304778 194434503186514906 103095950618987498)) (.seq (.w4 240598589962656910 257242301005890010 186837728168313785 280566447344913274) (.w4 92958491933083182 89863169175915086 185568299248453506 83671505756951958))) (.seq (.seq (.w4 257344237856426522 306599180345612982 257762065015020687 103374805759500702) (.w4 266205004374286634 86035031634285726 98734488553589690 99721072734442934)) (.seq (.w4 87751256438409618 57774119844775182 1486984303543922 105910614492515326) (.seq (.w4 266208234312242410 90989855157064862 291684253734737122 302840040341047718) (.w4 186837728168313785 280561920449383290 92959595739678326 67627105577273954)))))) (.seq (.seq (.seq (.seq (.w4 267052036368572830 188523799322105226 188098429961177898 16684734856369374) (.w4 267092417864599890 4159003899399385 102254497631764614 195134265197136762)) (.seq (.w4 187960656103675290 95775084278882719 233420647164484114 46938583126843174) (.w4 45811459103852990 57915248186033414 86907759425947238 188380360299058570))) (.seq (.seq (.w4 90989855075800302 222268920358442274 280563801588697682 36665352218416794) (.w4 29490132536986514 4158102005814462 33566936831819778 288582234935066758)) (.seq (.w4 117305068294447026 194153286080597202 194716248809739690 185711239915443438) (.seq (.w4 240598589775877530 257207116633801178 77341629233470886 285489149793602770) (.w4 106051399076085774 81418026489683750 89863701753039442 257205909951809410))))) (.seq (.seq (.seq (.w4 90994639744603358 185568299232987466 100559497553450390 98980982291759578) (.w4 100560210569139506 18085168937868039 18655145450866826 112100821827001870)) (.seq (.w4 66782014869143974 197955272698694546 201893779036905234 194577701757457806) (.w4 45531616380521258 45952196631921930 45107745926355594 149677529534633390))) (.seq (.seq (.w4 30473133404689566 194150601714113854 279858559430598707 194156215154313102) (.w4 149680239686519594 106051548565050526 286192863239151374 231451649391534006)) (.seq (.w4 46092513217939914 45389242301482254 100562688720444742 185707683763263698) (.seq (.w4 233842761004392499 55664629515750150 92819201848444158 208930842519478030) (.w4 104219771685506286 86481942 0 0))))))))
def a18 : List (Nat × Nat) := [(118,40047151742407280567824469726625079330),(462,859451978906052955003704210608750486771635633527661653029965451771921),(35,220524243725135565970796485978567861354513),(1942,1569466270521778459940619147944572781781388047102722072649),(1760,347128061431414245429271919337474663981086),(1828,23295369866545553391795008500991396492766771167262),(2071,190835669946741173385584736874802384347111437182943248),(134,28581687942014455485731705496233328657),(688,472488722188874297252683454717081163733853126934292126096235998125993428458389521),(1709,40047151668120601824717079373622296606),(1729,5687346132402864908091682881934556372605059234),(483,1563325810669998872081912576364391696321811955233354670096),(2060,190835669935590800786319398069354177450275668528218143),(659,31832557739311555452420001842644618871608006319522602723756254071602022400726124619472902)]
noncomputable def s19 := ReplayFast.carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s18,ReplayFast.get4 s18 0) p18).1 a18 = true := by
  simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : ReplayFast.Good4 f s18) : ReplayFast.Good4 f s19 := ReplayFast.splice4 h ok18

def p19 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 207946886888756413 492725121916798 108720072681398194 223570350209570082) (.w4 185568333549475210 105909527866447254 194575245108513770 286867036590246698)) (.seq (.w4 264525092312521826 222720560916792162 112942060137941946 64393205752077710) (.w4 76497230962690786 195274650262374146 285769826068009118 289992869908518214))) (.seq (.seq (.w4 32267517171141418 11901133216219138 222157353288928394 99574979276380310) (.w4 45393687634976698 194716235933883542 107315566973228450 100562873395125646)) (.seq (.w4 225218613795686938 52709516058105106 11758531782314070 187816731666877306) (.w4 92958814190507234 44971548403238158 190493943776217530 79026914088949186)))) (.seq (.seq (.seq (.w4 225252598704840262 90989339673434442 55808223251338458 194015189757528658) (.w4 188523717626889494 289995575603303718 306599180345612982 234545361805281735)) (.seq (.w4 55387170428359954 32581705757821382 105631480120016906 194713641800893282) (.w4 105910627336132002 55808223154080630 45531414386640210 107458993147289382))) (.seq (.seq (.w4 240599586208287882 83950421043120938 2604500649544135 291118804036026370) (.w4 107174335678585110 266208105387723206 83671505762587806 112947579099089434)) (.seq (.w4 280561572544841754 83950420981653554 107494177519378954 1483926407552529) (.seq (.w4 108158501412735998 273107991820569610 17100242721380526 495907662528646) (.w4 183038005191711550 72975224580017134 191760727064119738 194434503257956134)))))) (.seq (.seq (.seq (.seq (.w4 185711239991075266 90989339762300314 190353197694525490 16684734721889574) (.w4 98275765841627474 227790778223364534 105624414972610646 285493058298778706)) (.seq (.w4 33565901710623646 89305974566749110 194434503254674374 16684734721892402) (.w4 54647144451475794 120263716620011046 92260207694252538 280561572510239314))) (.seq (.seq (.w4 102112768102566854 283662753815532734 285486010165560250 190353266249891906) (.w4 90990233107895522 100564277946550602 185568333549339098 306602371672118678)) (.seq (.w4 83955849769196942 194151125567308251 4014199053651375 102253028753742558) (.w4 197949010523527986 201893778988670082 113369800160253354 57774201467242034)))) (.seq (.seq (.seq (.w4 45389229509248770 239044026321275338 105202649124768030 223565591429580950) (.w4 45670713062003946 194012552720487854 142184547835908254 146582632014749826)) (.seq (.w4 276627459951368794 191476589368382922 103372056833364062 134061264560921170) (.w4 306599893470088110 304067104016768398 32299384652237974 64394223723675650))) (.seq (.seq (.w4 99573536140101170 45249608661927182 45670713061999874 194147874255082926) (.w4 134093309379286410 17240512219251381 126452824510628882 59323980407702466)) (.seq (.w4 146586265348279242 237919990565505330 21468508067405678 639480006771410) (.seq (.w4 30050690091384842 130675803796996942 261990872703242186 184019886087667726) (.w4 32025026453249046 285494711971422150 11892388897167794 82122890920922850))))))) (.seq (.seq (.seq (.seq (.seq (.w4 84234425517148618 6404541467134266 44967034173456506 45952166485099790) (.w4 195281311756518650 194013450358951358 185286858489927054 149680265429456278)) (.seq (.w4 107318088155073474 194575245108519434 304063852660066642 140808589607996567) (.w4 224832593773269018 192746357854504322 74803763986765170 104222231708798938))) (.seq (.seq (.w4 262405229768280990 192743862227108026 209911692620270438 58618592046288982) (.w4 194856994896944186 191620028435993838 57774965985707814 44967742856955650)) (.seq (.w4 255515384956126458 100420752847605910 86908416463671258 304067103907580906) (.w4 300692423555227998 99577659443847514 194012587007214862 257488591705280670)))) (.seq (.seq (.seq (.w4 4122789588831382 300967490598149410 100142520617080478 77344426140965034) (.w4 194575532903172518 123225027741291934 83950421037490626 113371904692655466)) (.seq (.w4 195274650262375182 300726495591994762 100424433726854689 240036507530495762) (.w4 33848609479526526 222160557181305378 196405171596888370 32021006490471374))) (.seq (.seq (.w4 30477751504929686 300976239420050362 252981251159953370 237500213265763158) (.w4 34275924232575134 285486010165560250 300688794240745538 46374898723653318)) (.seq (.w4 72975379234360078 45529949767928058 190212601944675698 45389207984477510) (.seq (.w4 194012587204747614 185427295414324142 194856994896286874 306599893393281182) (.w4 83955849769196942 113373326162595246 24559333842394263 4996191597691706)))))) (.seq (.seq (.seq (.seq (.w4 7812178322858098 14710862250181474 75085728763024574 205268863135976358) (.w4 45530276403813778 122654479944582406 194008416789268050 107318088160711834)) (.seq (.w4 187820116175429006 83953234136208610 118292219152763302 16681152899521686) (.w4 95492148097032642 102249021600636710 4715730213475518 12181513212329998))) (.seq (.seq (.w4 86907759381515506 185568333549341986 188523807920428438 113373326261821962) (.w4 257482557278328034 124309997599131986 54683650412583150 74810537120564786)) (.seq (.w4 252979301172055282 4159003837795158 285486010165560250 108864057173934146) (.w4 257484966755112226 83950420872334486 195138448390036878 194716253112964250)))) (.seq (.seq (.seq (.w4 135004998902161858 131950730571093646 195274650262374726 194012565661094050) (.w4 194151563689660574 131985859060240202 11618335566794577 257057565913582482)) (.seq (.w4 131950082169052010 18648848961312626 29907624661549066 105491382798060378) (.w4 213575742174595374 137575101916055882 188386407621531022 186697634989544686))) (.seq (.seq (.w4 83530235689243786 195274650262374994 194572139770220706 137611746588169610) (.w4 77200660835278005 194151516356937578 45531616233329902 45952196631921930)) (.seq (.w4 105208567755770666 195274641672177950 194012565661094050 191723795844632734) (.seq (.w4 135181473790500622 237494638428883858 104075448009425402 18648849127640858) (.w4 2326662 0 0 0))))))))
def a19 : List (Nat × Nat) := [(875,4868285918326924507714066301059106),(1047,1667545984040991028157389819745604802860782011442941640715),(596,507604382325580259996543295522),(977,507613450523669018222904746057),(966,42374030936451934256385817999384625187),(17,19767609797170140643973554893174113011316208351329503560385183033411173398645441530663501286359468082675438460936)]
noncomputable def s20 := ReplayFast.carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s19,ReplayFast.get4 s19 0) p19).1 a19 = true := by
  simp only [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : ReplayFast.Good4 f s19) : ReplayFast.Good4 f s20 := ReplayFast.splice4 h ok19

def p20 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 11901030107643973 110979144132005546 194154187984542346 194716248818650030) (.w4 185005125817144558 92958573555029126 88173421623970574 45249608662451486)) (.seq (.w4 45670713061999874 83955514728322478 185707683763262874 111016050654645034) (.w4 213577859582332589 258714724264645870 191616643847489686 216390225834876091))) (.seq (.seq (.w4 188382975844752286 195274650262374994 100562602778629514 191652051542152638) (.w4 26952219049925905 11615097080578958 238483593259321850 105910906550951742)) (.seq (.w4 137469535958930574 211600877557713469 105063762932076354 220612771337279750) (.w4 191620608274796206 100560322089519642 49900796308165870 45389229509249618)))) (.seq (.seq (.seq (.w4 83955514728322478 185707683763262874 9503694339542854 300411369675889854) (.w4 45389229496142826 86626447515391406 188524383550376626 261983742959354782)) (.seq (.w4 194010864884583350 188383053157568346 194572139770220706 11618334565831838) (.w4 53839470316687218 224124985057151914 284087255403793242 184864336789178702))) (.seq (.seq (.w4 46094218326116678 45670713061999898 85360076451288510 85500667943783354) (.w4 149680278175286542 188524383354554670 194010864884583350 149820805348790106)) (.seq (.w4 83568551101535330 10767163059405509 298020692097044286 185005031400344434) (.seq (.w4 105488672558483758 241861618412388690 128290688392562814 300545269337363594) (.w4 105626090004220230 211185768981010866 18648848954622878 351845870403718)))))) (.seq (.seq (.seq (.seq (.w4 29907624688549902 105485391164415254 213575742168435238 138278819476739522) (.w4 88174620005567058 45812661702691598 45952183707305246 186692850477892874)) (.seq (.w4 306599893372834914 194575511329379722 185707683764049310 306637556038306754) (.w4 27940774682103841 93804629668496162 275672169060309030 64112452245591885))) (.seq (.seq (.w4 212592392246853658 32162366625880922 130393572882710726 194434503173545642) (.w4 194577701680518562 57774441984361366 195274650262374146 301257718620167366)) (.seq (.w4 3307367677365138 352618990338062 187395206541935438 194997732390933706) (.w4 141935180883365950 105490785587108730 71513638508138 149680239686524230)))) (.seq (.seq (.seq (.w4 276241784727082142 246400540796196445 209918805169866525 64393321631908642) (.w4 8945670883870466 213858131897027498 214844660120755870 266208083856268970)) (.seq (.w4 45530576820311450 191763952783525130 45952196631925998 208083557237200302) (.w4 29906731310972962 106193987796278550 35964568104932558 37515897414555038))) (.seq (.seq (.w4 105490785799176194 185707683790788202 194156644599272842 82829846839991979) (.w4 287458259202541226 20059475235248070 276199887245614158 141936997815881790)) (.seq (.w4 35961608928564822 198234789170321178 201893779036899714 194997732376120238) (.seq (.w4 106473663224941506 65521347450700842 83106949405018850 46374387582437722) (.w4 88173404443576038 147709953338836254 223570856976392498 304069010940433802))))))) (.seq (.seq (.seq (.seq (.seq (.w4 15411890176759182 918000140353986 36244286464792546 194153285812296570) (.w4 106477189399254430 103377623162232206 230885529914384326 3166625945551734)) (.seq (.w4 194434541763100682 143595852536943770 75653493226544970 276201652654776654) (.w4 194719628819501118 37507625225098662 45389229470320422 299001301662375110))) (.seq (.seq (.w4 196264455708942858 45249608717636930 286192837405902082 31180399593066106) (.w4 263671686611275882 185707683763263698 194155776978394430 71010581153423810)) (.seq (.w4 25829832520829542 293087157418396582 246223442206070450 14714040507767986) (.w4 223567438292647974 69314598184355434 46093621274674430 197531720199898394)))) (.seq (.seq (.seq (.w4 45249608717637066 149680239660172546 103374917352887454 44684184938419366) (.w4 194434541763100682 230880783923745946 12318380806964086 304067808455499718)) (.seq (.w4 104225319840093582 276345572563165518 305192694742061042 230883004328906362) (.w4 89446711910145990 147712405900692422 188383053208690994 71354724715474))) (.seq (.seq (.w4 55804379288640838 195274650262374426 259173752155084170 102815479672709570) (.w4 130393663115822378 105489948133359886 103377434293900686 56372559514536798)) (.seq (.w4 85922949118629106 147707234804501154 104082457403787002 14714620332147726) (.seq (.w4 194997732384640962 99573699387262514 44967171612542222 45249608842282234) (.w4 237075574145090818 45812636057934034 149680239660172562 103093446573495454)))))) (.seq (.seq (.seq (.seq (.w4 221069334877766954 104218161259286413 221598284722705806 26111208641463674) (.w4 105062929774481442 186266093850795186 232437232734110610 194713525808464298)) (.seq (.w4 304066575736182178 45389229462980390 195274633081980198 223568043817765726) (.w4 351876072543626 185568312067818422 185711239822773098 67240507140412826))) (.seq (.seq (.w4 67173532322043873 102815480586502194 46522886045896766 106471142076255090) (.w4 14144180037950862 352971245159410 201891163477574582 232431202744472982)) (.seq (.w4 214419595991257074 44826262330352098 288585374537811506 188384363066100714) (.w4 275635764703463782 45389229470325958 194997715306878382 223569546873734186)))) (.seq (.seq (.seq (.w4 306602285730829706 71566607614449054 82824602500272014 101263867898304090) (.w4 78047602640231126 101826822066476178 53129787023493434 237075574088860926)) (.seq (.w4 45812636106430058 214419595972773138 185707683763263698 194998883353695466) (.w4 304069268616582558 14991748908091563 86063355824904738 141943027736710118))) (.seq (.seq (.w4 102246766863653286 280841947934556362 143629700284223098 352618963474402) (.w4 263395911219086262 201893912266738630 105207197737228238 194856994896286874)) (.seq (.w4 266214315908994470 12597381786965402 57774441959326706 50596512233097622) (.seq (.w4 188384363077764350 45812636165676230 288585374707942674 71354695879658) (.w4 149680239686524230 299285644600644766 9134453885114 0))))))))
def a20 : List (Nat × Nat) := [(939,348491517616003047175268861623252457644062),(1838,5172611207062141289149067580137618),(1361,42374031008253061440709161615614672969),(2178,61963425576853059081609289),(1959,123940236549021325521797659950922747340952211746669046494691078076348175220762),(1958,2832475066949094008038003648943409070768144414),(1528,8397548992433667169155439746228254),(613,2297255818894287363834311224732941322991976478),(2126,37458796561942017073801340916709731454442470054282452765293158676389156702404349942718632516162797612)]
noncomputable def s21 := ReplayFast.carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s20,ReplayFast.get4 s20 0) p20).1 a20 = true := by
  simp only [s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : ReplayFast.Good4 f s20) : ReplayFast.Good4 f s21 := ReplayFast.splice4 h ok20

def p21 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 215401906629840881 297455031847950794 191758047146483006 37512293936993898) (.w4 237073701484300746 45812636123862250 194712881478829330 45389229494963138)) (.seq (.w4 105210629231023534 86345900123557498 32307665370947594 194013450498932738) (.w4 304069268672024734 306175013934110699 263671686585191378 50456552140349951))) (.seq (.seq (.w4 26107205803773838 78470094044336162 252844168757971882 255516003265741226) (.w4 266210910082632590 44826262332708250 304069268616580238 45107745926355234)) (.seq (.w4 84656809936886450 223567459562095894 18512647067473290 194434541763100682) (.w4 54397565974713498 241724403922965850 78609191119293330 46802123466809674)))) (.seq (.seq (.seq (.w4 146305962978904562 191476589348062706 12174168673818602 103374320237743246) (.w4 275637646077272074 194715969644862662 188523614748871618 35537201790258130)) (.seq (.w4 223569546873734186 84233149942138662 88173421623970574 45812635925284126) (.w4 45249608842282258 105207193339888898 142469433016651934 256776967040998278))) (.seq (.seq (.w4 22025594145048206 214836422375185702 12033800701019362 141796857077760802) (.w4 142500969765083706 194153285918858166 185711239996970410 353207396668826)) (.seq (.w4 30047473111204686 212556410085121302 144748719400616674 140534562127024206) (.seq (.w4 249601047345434250 105910893657522726 194577701681045954 32299449040307454) (.w4 191756754244929318 45952196631925998 208083557237202198 194716454969871306)))))) (.seq (.seq (.seq (.seq (.w4 57781120653530534 263391307051632118 263671686616124342 223567661668573490) (.w4 195274650262373938 194153032534922634 144047931166852751 106473835103979150)) (.seq (.w4 195274650262373994 263391307051639090 37515897420975030 194013450498932738) (.w4 301074474949611678 19357810715991166 149680239686519694 45530503835751582))) (.seq (.seq (.w4 134336546219820298 102949499807962510 103092025093324850 102392177283634334) (.w4 24559544513499035 266210892894246810 352619143697566 30047473111204686)) (.seq (.w4 8514890975976899 127297270819134914 133778642853236634 213851238706908034) (.w4 64107873945980614 132788433820648750 187397680254095082 35965981162146762)))) (.seq (.seq (.seq (.w4 194997732384383282 2046631621370306 55804379110507082 60166661441259334) (.w4 102394432002524414 46094218408957258 104225303686481178 37515897478256410)) (.seq (.w4 3307367729135618 105490742631792654 185707683790788202 101968859760661898) (.w4 307308408496000982 3316138046983034 194153526415007038 106477189399254430))) (.seq (.seq (.w4 71513383051786 149680239686524230 303746786489734302 194717408473842206) (.w4 102000639327409574 293086568997788965 352619061122818 33565906024989622)) (.seq (.w4 186130991445382334 27979613870954914 27936874636706849 194716235964809634) (.seq (.w4 185711239914657190 351875968079258 185568312067818422 31180399737902246) (.w4 64071213191725974 141092512500353926 104498055685537842 75085114471030698))))))) (.seq (.seq (.seq (.seq (.seq (.w4 129410850037768570 102811847081531326 30616079689908578 298997745561177018) (.w4 188386407613011342 194577701867424722 55804379092156474 102387890767463838)) (.seq (.w4 32307291875380090 1062353963778050 186830035846758490 274654871620881350) (.w4 45389229470325958 185707683763262894 24559535923560539 105912998211690634))) (.seq (.seq (.w4 21322749540893394 194434541763231758 185991635880875162 306319435324953774) (.w4 23715466442806670 100841376220251206 306317215792695518 24423711877827038)) (.seq (.w4 917913984243438 285207709364453826 62842430370024298 282814604939169874) (.w4 103091629987792982 194856711429098414 38632872209487082 55803936774095978)))) (.seq (.seq (.seq (.w4 46374546512611814 207239076233676030 351875956804546 33565906024989622) (.w4 186271728933737662 45530340808400510 232431202753512714 266205403770981258)) (.seq (.w4 149118921711490458 194997732489107910 286192837510235178 71354537942334) (.w4 149680239686524230 3172518678566046 102252834436513886 33569891996336330))) (.seq (.seq (.w4 191479290947638670 186830035846758430 307305990385898902 263398943369265242) (.w4 71354442255302 149680239686524230 278274224557200542 189228663653731146)) (.seq (.w4 917914189497722 12455321465981802 185284114003855438 188523614748871618) (.seq (.w4 45531684938254118 95352515294594314 194012587006690558 103374809958650014) (.w4 220292264605714302 95353649341991850 107176083483197866 303783928095251666)))))) (.seq (.seq (.seq (.seq (.w4 232431202602913750 194716240049938974 306599867808028070 12596067666042254) (.w4 45530542465418226 240457908259980554 45670713062004790 105207116031399406)) (.seq (.w4 195274641672177950 286192837322675970 33425164222792402 186271728933737662) (.w4 32299354608049470 194013450498932738 273488222129950878 127298477967482722))) (.seq (.seq (.w4 134340978652939110 257910572098194258 263398943369265242 3313174378125366) (.w4 304066575652558222 71354724715474 55804881799814470 45530228992706586)) (.seq (.w4 149680239660172554 212548894035481758 112801958064227042 109849035178188054) (.w4 279436115031296386 111822095807487106 19354641187277934 101967671222403542)))) (.seq (.seq (.seq (.w4 299004497230498974 194434503175247246 44971565569742062 45389229468484858) (.w4 195274667442768330 37512491540356294 194013450498932738 194719671898804382)) (.seq (.w4 144891291052710919 18514034222108574 105061280234410034 276620312930096938) (.w4 186832243633229906 306041504596958526 298296222739272810 142646556500629274))) (.seq (.seq (.w4 19498840260808210 12174168837528670 288585692593851258 232435678026472454) (.w4 185568333549472654 106473860799337878 4298431435055626 263671686616122262)) (.seq (.w4 57774441984366802 194012587007214862 3315240331579550 228490432879303687) (.seq (.w4 144049301131298958 196120900692020382 149680239686522830 102253672136676510) (.w4 1337613949010034 105207197558050798 171414954 0))))))))
def a21 : List (Nat × Nat) := [(2175,2698669227482909033063276875094341953566031889),(1841,280426735704869062967428317067159508631582),(381,560821732480775191964550776177833322070060),(1773,1304284516544371220127397241107575483825031497467127642453988658765854),(998,2525753217055570901074214524314240104328595729681750278155),(1904,3780229502335898970036700051211184630141304858),(724,1277592810854771615035027955759),(198,32155110164829003218843975398051279158398914215970),(109,386134031953680450604638853651757234822919519666978830),(1519,263414662470261498356279360764336313911378034202787866),(1323,12987084341976249229385),(23,2832475066948485496135510610243618199163912222),(1793,2832475066948485496130372158924847571754303518),(1623,7344307440995820716453819767509304078018329930032612048814273786911342603),(1307,4128619794971197788425912510588226871872546714234272195261615217723626532787582246923)]
noncomputable def s22 := ReplayFast.carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s21,ReplayFast.get4 s21 0) p21).1 a21 = true := by
  simp only [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : ReplayFast.Good4 f s21) : ReplayFast.Good4 f s22 := ReplayFast.splice4 h ok21

def p22 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 214419548727612525 185707683763263698 143906940190233711 204421989998727142) (.w4 76781244208058346 12321717976239018 57778663981653010 68610893562185650)) (.seq (.w4 103378009579128094 45248805702672326 45670713061999874 31180331053288366) (.w4 87330843732675510 194012587007214862 185711239829196958 192325308052903322))) (.seq (.seq (.w4 15413871071004978 77061662677205018 75089065721005982 185288829994732014) (.w4 45253040546452718 83107189832353026 84092043051862374 105204521766819230)) (.seq (.w4 103377846501056818 87330843700305862 1061490472060174 230599394725266678) (.w4 105489291087647898 230885529839539434 35966466336162678 263671686616128378)))) (.seq (.seq (.seq (.w4 185707683763263698 102245906796356106 109854180269818422 230885834712356010) (.w4 286190634105506682 247487970882292662 188383070432597390 4298431435055626)) (.seq (.w4 263671686616122262 185707683763263698 186168215748943046 214135926175505117) (.w4 111960977824088414 191760967779027914 194150601477527146 223567253542737310))) (.seq (.seq (.w4 63122226024744498 46094218275652878 149680239660172570 144012571739493534) (.w4 101826040416508930 12323688410089090 103096135232065450 125751117081518419)) (.seq (.w4 225675979235721786 89447832939340162 263393428723014658 103091999345281710) (.seq (.w4 37515820022175118 45530280512784166 104225234967004426 223569546873741750) (.w4 106473577289553290 105067021586244106 143487708410480206 105765869848825830)))))) (.seq (.seq (.seq (.seq (.w4 221739315339134634 74946984152859534 141089944188813658 112105125517921886) (.w4 185568032902681998 188523614647162262 32299384755264910 83108478386505510)) (.seq (.w4 93944169748432490 84098558516331774 84234618924892254 105207231855002894) (.w4 78072050813842 149680239686524230 261992191258858654 252975761026288566))) (.seq (.seq (.w4 194150833494229338 246824312471623082 12318462339911129 112485231165506106) (.w4 71426420782209942 12174159981513766 20627321501713122 212550972655338602)) (.seq (.w4 274791150760428758 112804174267354266 111958959314634982 194434503175247246) (.w4 194577701763487138 198230515477186374 104639235273195554 45389229491820814)))) (.seq (.seq (.seq (.w4 185707683763262894 252975761021175950 32024335139539174 102253316725475310) (.w4 105203886104975950 105910906550818218 39759326159380930 104225234838948090)) (.seq (.w4 252418365514129846 217941194337091678 106469295110162990 188523717729129986) (.w4 195274667442768330 35964568104930250 37515897414555038 105490742849503234))) (.seq (.seq (.w4 149681141520209514 253928228107130014 70441288397035966 20057379291078146) (.w4 194150786261782442 223567253536574382 45252769854985610 45389229507806466)) (.seq (.w4 104217478116084334 5841334013304323 6966533598937342 20480644150660230) (.seq (.w4 195138452692733038 194575245108516258 29906731309009810 276908728546664127) (.w4 105631733682998106 57352324148699218 187259223418145658 198234789023913166))))))) (.seq (.seq (.seq (.seq (.seq (.w4 191761478828362678 106054890886731370 194997732384773546 6403686892249538) (.w4 65514445468271178 88173421623970350 259174044116256030 303644311828365406)) (.seq (.w4 263671686816273578 185707683763263698 130923848073022418 30617647224133902) (.w4 103373865107920810 263393428801520502 303644311604496942 106473658935350442))) (.seq (.seq (.w4 80861733681431446 45530340611655170 45670713061999882 252412786538386862) (.w4 194013450538918194 133178529697173662 216531628827543510 185707683680554678)) (.seq (.w4 229513584159427642 50463333868834505 225674166872640426 229474499906706354) (.w4 201895265009997298 214991147046862 103372056723131318 285634770679436410)))) (.seq (.seq (.seq (.w4 106328270031356018 195140080305898038 266210708219171994 32299685225764250) (.w4 80861733681431594 44967248922871622 45670713061999866 45530040178777286)) (.seq (.w4 3310691970123018 186129428131286726 194013450538918194 230639484122632350) (.w4 278872761478616681 83108478378513554 44968494462469390 149680239660172538))) (.seq (.seq (.w4 279404728447210654 191762230459696910 286197720700622442 132509973959737690) (.w4 132795086716600890 110131145654737306 185286828605641898 263671686611277038)) (.seq (.w4 98025660006734034 44968494497596754 45952196631921914 194710416149650630) (.seq (.w4 45389229494963138 185707683763262894 252415896138877906 12183136656460123) (.w4 288585692593851258 194147466352986458 263671686611280394 185707683763263698)))))) (.seq (.seq (.seq (.seq (.w4 38915119197953222 293092345728533166 231020615064158658 1060073227357038) (.w4 297315711694210138 276619548395113254 33428162331744206 106330391703920934)) (.seq (.w4 19077014234274158 194154364065881466 304069290154988946 39758725041167758) (.w4 45389229509248618 45107745926355594 107321141797653422 37512491540349846))) (.seq (.seq (.w4 194719671971414018 223568735366219926 45812635885573354 149680239660172562) (.w4 74803930621645982 915251220383614 192465698702032946 185284114088664966)) (.seq (.w4 102388487768048902 102252328855475818 223568735196880566 45670713062003946) (.w4 195274650262373994 254564599411447178 14992869759059741 46523066424557594)))) (.seq (.seq (.seq (.w4 64394223650674062 194012587007214862 305649765097345182 129133828942273745) (.w4 192183184396984814 1063298832731086 357828853044406 214419724897551250)) (.seq (.w4 105488431939912630 194154454275003582 105910906550686874 64387463380802958) (.w4 45389229509248618 45107745926355594 107321141797653422 194998883353691030))) (.seq (.seq (.w4 306604665003377706 237080208388855198 84653700352907474 194012587007477014) (.w4 102395596069867678 106048916741723319 185286596431651078 3310605922014362)) (.seq (.w4 37512491540351946 194013450498932738 194719671898804382 52254486700171522) (.seq (.w4 139685794789001190 35115427368043495 106333316500226598 197672985992305262) (.w4 214419724863870406 9500147903433654 297352201814870898 0))))))))
def a22 : List (Nat × Nat) := [(1753,370269090070425791176540799113814897606670),(184,280424741720883662482569455124473029337116),(23,345761116570860045914352070181255806992414),(2112,414654682663652617093689583093747058411907603140001425885944238222128644190361346670188625035419877754484305380503106953923137373088974649933840)]
noncomputable def s23 := ReplayFast.carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s22,ReplayFast.get4 s22 0) p22).1 a22 = true := by
  simp only [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : ReplayFast.Good4 f s22) : ReplayFast.Good4 f s23 := ReplayFast.splice4 h ok22

def p23 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 64393325925310721 53129787023493902 82127619499033854 103374895727052038) (.w4 106187420759040010 71513534568910 77341192224054598 188383950939954374)) (.seq (.w4 45670713061998686 185707683763262894 191338656512254211 235532628573754826) (.w4 77342485000559634 45531616226120938 45670713061999882 45107745926355594))) (.seq (.seq (.w4 103379594477245870 32299354609229834 194013450498932738 297346304823988382) (.w4 100137645874023169 105486847268296298 247494975944854478 188383079022138766)) (.seq (.w4 223569546873734186 239044009140882190 195274641672177950 185707683680556426) (.w4 249606118768610282 191479703232909034 194150584467266878 45389229476481966)))) (.seq (.seq (.seq (.w4 194998883353695662 223569546873734186 194715982488343946 69567121861314430) (.w4 46235449767304182 125186745461703442 25403483892553846 14996713685454370)) (.seq (.w4 273529632989053150 263395911309004506 201893959426055378 49334264484534222) (.w4 102388582258775762 188380360307578010 64388485583019406 61011352668931466))) (.seq (.seq (.w4 239044026321274822 105202649124768030 32302528758877050 37512491540351946) (.w4 194717137940709378 45389229461151258 104081039987512750 3313359086622090)) (.seq (.w4 297313869343562950 50456436361037511 192464779792156446 105491412806868574) (.seq (.w4 263393437346629710 106330288569781734 12323685147681054 19498990666973530) (.w4 197529117265169466 194154458423566594 188523816510494122 194577701867424722)))))) (.seq (.seq (.seq (.seq (.w4 55804379115356282 45389229509248514 239043991960487598 195274641672177950) (.w4 288585374767451054 71354442255338 149680239686524230 74667359251567774)) (.seq (.w4 143200684377443934 143904887403513006 103376081226371054 109847888328298479) (.w4 42154303007688658 112804560832503362 143490251111074974 239186628046949158))) (.seq (.seq (.w4 19776862183426802 194154918171312598 80854986322682306 45389229509248618) (.w4 45107745926355594 32308060504263598 299844399609872386 107321691556356354)) (.seq (.w4 223568735366219926 45812635885573354 149680239660172562 189223036030915742) (.w4 200628400052313826 256777830375167594 105207197573513570 55803936774101202)))) (.seq (.seq (.seq (.w4 103373053185951014 45530340822813534 149680239660172554 235348646124000414) (.w4 201893912166079698 9506981074900942 103654583966960498 102394904426254250)) (.seq (.w4 45256381881062798 45530340626990338 104219264880542986 188383950939949206) (.w4 195274658852571494 12496119440283018 200625221752135381 256778899750453818))) (.seq (.seq (.w4 56794820213152478 197954542537086270 218078581694207478 80862966517798282) (.w4 57774201467242034 45389229509248770 44826262341092646 45107745926355594)) (.seq (.w4 107318002219682734 244991143036128122 71144404580896685 30473503912302842) (.seq (.w4 141797368183849530 235391959856254926 100424236229793538 197673234934733402) (.w4 240458440863978950 105207197652686442 42574466806647746 99573536140101414))))))) (.seq (.seq (.seq (.seq (.seq (.w4 44967248921953550 237074659315352826 45670713062003946 299844485275260334) (.w4 288591293276556242 259168185768152042 263671686592922186 185707683763263698)) (.seq (.w4 244953888612451947 107031240052640694 20618426619075154 195274658852571494) (.w4 71354707942598 106476983338474822 149680239686525450 12631290611569822))) (.seq (.seq (.w4 271277352333285709 105207193361123718 65515003956891806 26394748441036546) (.w4 106049779967270206 214419724896901898 263671686620845290 195274650262375182)) (.seq (.w4 194147749709678738 297317094593862854 149680239686519762 306596719413761182) (.w4 127297425553654231 16543310013471290 306175009462488758 45534330689620874)))) (.seq (.seq (.seq (.w4 195274633081980170 71354707938170 106477060465696070 149680239686525450) (.w4 133069651129472158 259174009990611302 34411601274437726 134334222570168690)) (.seq (.w4 105491391262563646 133778634354007930 46655102566468482 37507170142587742) (.w4 99573476025894074 44967463670318350 45249608842282234 32308060505965826))) (.seq (.seq (.w4 299844399609872386 239327374146341842 45952196631925998 149680239686522286) (.w4 297312005114107038 110131136942775494 191728451427964302 288590721948000082)) (.seq (.w4 239326454840364734 299844399376043718 259168185838018818 306599867700417934) (.seq (.w4 45530039980333266 45952196631921930 185707683763262894 188660520925961415) (.w4 46522766052368706 11755559654067714 147708506080086906 106189654308619110)))))) (.seq (.seq (.seq (.seq (.w4 232146931604987418 232434960915300894 194997732384377742 194577701681045954) (.w4 63122226046764594 103236907018028302 32307162975374266 306604171181099914)) (.seq (.w4 223569546873734186 102392190127248778 14707855932557799 144335436282528550) (.w4 201889346807859694 11754799477100034 32025816728404298 298997753969578086))) (.seq (.seq (.w4 105910906550949262 55808352173105602 105629444320068878 247487859209214386) (.w4 263671686616130058 185707683763263698 33426379731935499 185568303477883918)) (.seq (.w4 264482040708535702 277323446314535850 194009898598469694 194575245108513730) (.w4 304069268636765066 77902663386893238 291122794055926506 1199496356368486)))) (.seq (.seq (.seq (.w4 29907074905736078 105489956868918786 36524614674093386 299844399382728590) (.w4 89161582164381802 105910906550949262 44968876847866306 45531616202392826)) (.seq (.w4 45952196631921930 45107745926355594 103942544430667182 37515897463442382) (.w4 194013450498932738 285312795376816286 113082935103390262 306605897839741414))) (.seq (.seq (.w4 194013450434583950 89200292600418462 54823413123980893 126173466953719474) (.w4 11611201540528874 147704971217800058 185427295511053182 306599850526447006)) (.seq (.w4 45530228949844846 105626635551048970 71354680547762 149680239686524230) (.seq (.w4 194150086180148382 232294621803684290 194715973931572542 106054967305278886) (.w4 232290443636840042 277191118 0 0))))))))
def a23 : List (Nat × Nat) := [(609,410082289996672202972618833622150508564214319884148809),(1841,34231779186567035563469030579304153118),(259,38085369675467462434734114),(633,280426735704869062967428317067159508721698),(2027,2297255818894287363832800067516979179139178530),(1650,500953468121868775810515522589696121389084),(2114,83235614254859185863776926920510262494920309198261839855029526390820321902620)]
noncomputable def s24 := ReplayFast.carry4 6 s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s23,ReplayFast.get4 s23 0) p23).1 a23 = true := by
  simp only [s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : ReplayFast.Good4 f s23) : ReplayFast.Good4 f s24 := ReplayFast.splice4 h ok23

def p24 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 194997732384252169 37507625154716170 221134864376856578 201184546695222482) (.w4 26107854455767054 261990872830509906 194715973931570570 185711239822382502)) (.seq (.w4 75653749763184026 105483677570764902 66085465771409694 276483200396103666) (.w4 11755559566511618 306602272802799946 64388545560117306 45389229484475954))) (.seq (.seq (.w4 259175147978429870 223569546873734038 102392190127248778 141935181053759594) (.w4 66120714612574694 105202778189142493 46657602151452830 59180305096939999)) (.seq (.w4 26111208825493982 102246113864916318 103657624998183122 143623232067409106) (.w4 1760303183501162 185286858513391698 194997723786450070 2046631621364690)))) (.seq (.seq (.seq (.w4 49892068840636570 46374387582436914 231446023015040254 285349769598934214) (.w4 194150086180144430 194711292343165378 104216146732979618 306605330723709222)) (.seq (.w4 106051549553038954 32301270331235646 88177789808869378 223567459562358046) (.w4 5459245022516618 269442610819171425 36099627482415602 194856986222206478))) (.seq (.seq (.w4 194575245108516262 106611620630596470 212584695665460318 296325172017696802) (.w4 147563593829253702 239186387362188054 245521056087870118 11476146177507518)) (.seq (.w4 104216121052566858 298575490030182770 261990872617517586 32026512417295294) (.seq (.w4 285349769565118386 194434503172621614 105910910846047646 194577701867427054) (.w4 65514514192597578 45389229509249762 239044026321275338 195274641672177950)))))) (.seq (.seq (.seq (.seq (.w4 259175147978427310 223569546873734038 141939424355095946 98068124469234150) (.w4 287457116738097157 146302668791029086 301958442575535866 130402167238757318)) (.seq (.w4 31462866812473230 221735093345786902 283657385151765186 113091073792352182) (.w4 194150086180145890 105910906550949290 266214315985936834 71354443175322))) (.seq (.seq (.w4 72974352867990854 46374387582436690 88173404443576038 194012587007739166) (.w4 259171235337801886 282821124942628583 131100838159916502 149680239686522254)) (.seq (.w4 45530228949849246 28086072372856074 238066126738755662 917909687836118) (.w4 201895260702703646 105482977476543414 14567436097755502 232434960915306950)))) (.seq (.seq (.seq (.w4 194716248817737230 194577701680518566 45389229509249458 45107745926355594) (.w4 105626635467167150 106329068710599090 71513638509434 149680239686524230)) (.seq (.w4 11751921823847582 236232166031858886 236231805386853906 236232144509439450) (.w4 77201467208732158 36248182026345018 35961608716491126 218080776416204570))) (.seq (.seq (.w4 105207197633678262 103940388432056478 299568090193304442 144046239093825382) (.w4 223567425280347646 55808081481635210 126066990363641346 282675242030145121)) (.seq (.w4 80862966435616142 54116671749424690 201893886355113230 194012295046568146) (.seq (.w4 28359053000608591 54825882548899918 185711239996310826 54859499258582426) (.w4 70583782495815117 25825808122713902 130112673434116234 101831920145075674))))))) (.seq (.seq (.seq (.seq (.seq (.w4 194148501303922174 106473860799337898 54113996098051470 84660937293497830) (.w4 214419595833443606 107320373108872426 211520927368206 201891163477574578)) (.seq (.w4 103372043908088838 259175147978426086 55804413498950550 71513395234062) (.w4 195274633081986374 185707683790791178 37265913137534346 194151761168502269))) (.seq (.seq (.w4 71144211309038063 273524981624540750 37225669196188494 263391324207647722) (.w4 201895265181436870 11754245338634190 106473658935348090 63122415003305522)) (.seq (.w4 44967248921953550 45670713061999866 231446023069439406 247488769530993862) (.w4 263671686616130058 185707683763263698 7389523642976691 271274126724369322)))) (.seq (.seq (.seq (.w4 194151366082496154 185711239996576922 37263421927396762 104365310913351657) (.w4 212584725730362134 164316014856176366 193870947687273034 167130756181725814)) (.seq (.w4 168397367808168474 170086191900070402 171493541015130602 173041623323578834) (.w4 206255627625894326 157277280857823534 194856986271482886 266210618018960122))) (.seq (.seq (.w4 37512465711042950 65515004029501442 70018268445739374 45249608842282410) (.w4 155871542307652866 153338194548822326 151790026441298166 150241862427283658)) (.seq (.w4 194574158414024870 29765989548231542 201893723263931906 174730911271949714) (.seq (.w4 176701291945202546 178390232002270142 106470665262145210 198375006889903070) (.w4 191760864625628182 223562902602189258 185568131668841894 45530504001163722)))))) (.seq (.seq (.seq (.seq (.w4 149680239660172554 277292927422895262 160231445236746386 37233705218282130) (.w4 191761538955153834 187535883675178602 298577818084245926 261990872852005254)) (.seq (.w4 291115509793883006 87336323895467974 194856994896287118 194577701757455298) (.w4 88173421623970574 82127619500082462 105207231854740742 32307162975374266))) (.seq (.seq (.w4 247490118217434854 263671686616130058 185707683763263698 296042107903707571) (.w4 44971552571201910 45389229477528826 106051549464693642 195274667442768330)) (.seq (.w4 185707683763263698 242004276786660075 26254806737029798 19773645208095578) (.w4 1202429960194962 106052047598720210 265501286913213310 265932196618378558)))) (.seq (.seq (.seq (.w4 6692523268703078 247490118201966922 194716244522765194 306602371589412258) (.w4 65514445619404174 45389229509248770 239044026321275338 195274641672177950)) (.seq (.w4 32307162975374254 194013450498932738 87364692297584798 276478849570508821) (.w4 278452988372389970 194151366082498518 30891941070181522 223569546873734186))) (.seq (.seq (.w4 195274650262373938 103374809884068726 149680974096042934 278490225793504414) (.w4 191055081308229213 194156030504279582 99574000003913938 82127619499558158)) (.seq (.w4 197953236680901894 105206939894356022 283519618508494218 221172932838395818) (.seq (.w4 102247209335849010 283940238734073546 1201991954270234 298997844130862678) (.w4 242426167179412306 105489402818141502 203134350 0))))))))
def a24 : List (Nat × Nat) := [(252,22107498311539990798824648461157397032993162543132),(1655,308331543297308799210544690996086327953062120505065545),(441,34231779260848274288016151985737244706),(1629,49328512769016981089952533718791276813525899870232),(723,104501592761718803967296762063294152541848687321946756883610673180),(635,159214368220848433286183470857128576342537623788220064520831467544),(264,1015341712473539042100979559416120503797347779581376791505345568985026459880120348),(620,280426735096357160474389617276287904489506),(2017,209824632017700181542493924229798046657984420481168071949633814556),(1549,15410530459959051588412120762967043199463798312731697215555493220512787824865238519122059064707898953596909646053850209611059626570390032890499103476677352209080324)]
noncomputable def s25 := ReplayFast.carry4 6 s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s24,ReplayFast.get4 s24 0) p24).1 a24 = true := by
  simp only [s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : ReplayFast.Good4 f s24) : ReplayFast.Good4 f s25 := ReplayFast.splice4 h ok24

def p25 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 185427295330572341 194577701763487134 55803558770442298 45389229509248838) (.w4 195274641672177950 103374809843567546 35545482298720590 32307162975371594)) (.seq (.w4 223569546873735602 106473577289553290 101831919223415306 142498126677614438) (.w4 30472395914153558 218078899435937086 303644311568976770 103372039542735858))) (.seq (.seq (.w4 106477189315630478 55804379099636234 60166661441259010 103236907017503998) (.w4 32307162975374266 194013450498932738 102388419179516062 236095839676369330)) (.seq (.w4 54538897253669342 59463008386486170 188383053193088982 45389229468485002) (.w4 44826262326412702 185707683763262894 221172932696050526 46663129696632882)))) (.seq (.seq (.seq (.w4 237919080112526942 187679163887853446 291116119777151874 185568032901759986) (.w4 266214238682551702 55803043347502490 45389229509248838 45107745926355594)) (.seq (.w4 62142664280968110 31458056396671838 105910906550944654 298577761970232518) (.w4 201897283897851918 263393445893445114 71354721968070 46094218408959302))) (.seq (.seq (.w4 194013450435233050 209874843033604254 142645628711674222 223567425298698142) (.w4 64393068271310218 218390782724736770 95917080138686505 8943494374038122)) (.seq (.w4 106192149418937174 270715652004053542 99577723869399950 82127619499558158) (.seq (.w4 105626695540737286 105766887584111026 194856994745025406 37515734025309122) (.w4 285486010439240594 191760868943667722 188526599713262534 195274667442768330)))))) (.seq (.seq (.seq (.seq (.w4 259174022846546110 71354441079618 149680239686524230 39309206349354142) (.w4 85358006185034822 100842862367805578 225675000043079470 194997736671351958)) (.seq (.w4 225713671996115806 68895546808665181 185427565912983514 104503535962494106) (.w4 6263142771623899 194857007608168702 194575245108510910 212584244601979127))) (.seq (.seq (.w4 185568333378683178 266205163416524182 201149385051804830 194997732378219722) (.w4 8655684099675347 70727474934124050 277467126064679834 46663073826279506)) (.seq (.w4 142639731602036770 188523790698221570 64388614286803126 54116173511723258) (.w4 44967463670318350 105626635551048954 31458056373213618 105910906550944654)))) (.seq (.seq (.seq (.w4 201897120424336662 266205163331062726 2048186392974746 20626303432723330) (.w4 285486010439240594 187535827903521218 32308520236031294 223569546873734186)) (.seq (.w4 306602285730829706 262546516855524227 289708869277123666 102250327424041214) (.w4 77197521175120678 95917080246682034 187535866698603114 6692523519443526))) (.seq (.seq (.w4 39055308185468986 639480006771410 301251774248189958 29766882905754566) (.w4 261990872605860134 286189697701446526 87336878182302606 194434769546054494)) (.seq (.w4 105910910846047646 266214315985936834 39759485088372122 45389229509248838) (.seq (.w4 239044026321275338 195274641672177950 32307162975374254 194013450498932738) (.w4 39795421233483934 104219582680078677 232293574918081650 189928459858811626))))))) (.seq (.seq (.seq (.seq (.seq (.w4 185427295330571662 37507483677562266 263671686611278258 39766842406017234) (.w4 195274650262373714 103236868494004382 105525841087496530 52284365684280437)) (.seq (.w4 66361138312714030 194434795233020818 185707683764180378 66398835143412774) (.w4 293087359269801077 273524174068192970 106329197761858694 112105920056990586))) (.seq (.seq (.w4 75083864607886162 33287884182330254 106053735681033058 214419724863870450) (.w4 11754932601555894 194150519850729802 188383061833747374 14150055619928586)) (.seq (.w4 65515003843904554 44967248922871298 45670713061999866 263671686611278258) (.w4 39766842406017234 195274650262373714 103236868494004382 26111224727575750)))) (.seq (.seq (.seq (.w4 147003512836136286 201470067661020934 306181172656677086 105207197558968322) (.w4 194577701763225002 70499782427902 45389229477535046 88177789741894546)) (.seq (.w4 189931199845434654 223569538382501482 189966345692975262 54678346084851625) (.w4 139965715138420154 283657019944405846 112101358892950014 194577701757326734))) (.seq (.seq (.w4 223569546873733242 45530503827752742 44826262330344714 185707683763262894) (.w4 77200659576621970 238064722373444858 30900763050186006 239045662721901610)) (.seq (.w4 105202649124768030 278591754642983866 45389229461144682 32018738624531318) (.seq (.w4 259171316950701470 285486010439240594 191760868943667722 45678049032604614) (.w4 188525912273257366 195274667442768330 185707683763263698 266212679691968435)))))) (.seq (.seq (.seq (.seq (.w4 238029998639617182 252979107905604262 191760869021522754 31462866777478762) (.w4 45670292342901694 239050533211669610 32302292349028638 45529984126877818)) (.seq (.w4 45389242343424002 105207197634862406 188521097796326814 185707683763263698) (.w4 104787046573053359 7958074037441746 268175320570332214 119978723855632254))) (.seq (.seq (.w4 265502184490598830 185286824276204862 188101591152139662 120967425370164062) (.w4 104224293208954254 78501544136018 76359349643843406 31180330898099114)) (.seq (.w4 102247226364332894 84374785189159106 64530069075461730 55944846028506366) (.w4 124210057031393126 306599867623478666 188101591152139662 123080742685054234)))) (.seq (.seq (.seq (.w4 116461691210768834 302342435202602414 302415603123554150 263399286969147681) (.w4 304345920401481991 37512864986104750 119978724071506850 185565558882640166)) (.seq (.w4 105910910845916566 304389282398145962 55635600923107617 56936442319014622) (.w4 230886934293974354 33425164252152882 185563308534863038 187820129068717462))) (.seq (.seq (.w4 304067099715638498 122198531712159006 119137404403124154 201049551674084254) (.w4 196266117725231554 81137298836626058 46092899692382502 56085583588295958)) (.seq (.w4 100143353959745078 105064321140853130 107314695237083398 105204826674367326) (.seq (.w4 223567438292656650 188101320535643530 123080678260544794 195279190110446018) (.w4 53412722304650079 71144211309594338 197847760850062650 0))))))))
def a25 : List (Nat × Nat) := [(61,14061639740347127896795273626205410441250675021523023967756301),(76,2078273488174499105461506124862812482480959050935353679887),(1332,13577380161132121645129),(1797,5517216548290005702424113147256849),(1387,4178683982735233833431278146887714),(2113,174245509516928604303186826615017397534748),(2162,18818807396695571635413834984740343341670017130530),(2120,2596457948735790464450054125379618),(727,2297255813909641812340650868113285774357807132),(1405,11601346927756083707668626446752969020406555321545522915172376)]
noncomputable def s26 := ReplayFast.carry4 6 s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s25,ReplayFast.get4 s25 0) p25).1 a25 = true := by
  simp only [s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : ReplayFast.Good4 f s25) : ReplayFast.Good4 f s26 := ReplayFast.splice4 h ok25

def p26 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.w4 67492737624118773 106049358935824178 261990872852005714 194150872202024154) (.w4 205126141434830203 32159501784253358 194434503106298058 266208191368467870)) (.seq (.w4 65624801582847134 274092406871624282 208927153020142910 263398312011566446) (.seq (.w4 118155059364566174 33989135559005582 34552051971200770 37369464618419242) (.w4 194713495625736486 123078182808130982 29206265374774670 67524748003712398)))) (.seq (.seq (.w4 32722503470220225 298575726155071490 105905542185944022 15130381684509638) (.w4 19111052009479566 64248585627573701 80721180918745770 119980132674378574)) (.seq (.w4 124063151917302302 106046799148949794 106472477736506762 194575245108519434) (.seq (.w4 195277021157591190 74981073332802958 46656721743841045 232152742773720534) (.w4 124063160534376906 239049923360266862 84937589018662502 60308592978232806))))) (.seq (.seq (.seq (.w4 44967025584310050 57915248322872582 106188172332041826 207242997713537982) (.w4 33425164252152882 185565588954354878 105910910845916566 149680239686522094)) (.seq (.w4 190071718422582430 124203193665131742 102395879620023714 195277021151958306) (.seq (.w4 302060195824080270 77338941437707582 12041419884662218 188105009868505358) (.w4 123080742685054234 194150970907500994 237362777445340590 44967094314404270)))) (.seq (.seq (.w4 266347404013667606 104083170392345938 185711239954896266 187960656097252762) (.seq (.w4 194150683158451490 56086558507310175 119982344760793334 188101384839299642) (.w4 87193851263484471 227785319309575778 302234707693865046 187960656020966858))) (.seq (.w4 118158400865768738 97884620766025102 104925933141821030 1337128560954202) (.seq (.w4 195135699470188966 195173448080758174 124063877735980609 46094003719838066) (.w4 226237224189758850 74803987501097366 106051652559635762 33144191760798910)))))) (.seq (.seq (.seq (.seq (.w4 38210230236151826 107321463858857006 43144035455533942 298574596606067618) (.w4 255512601705251382 12174168660839618 185565984030395410 106473663148135830)) (.seq (.w4 194575245108519434 195277021217101018 118187460783052174 271134407049414009) (.seq (.w4 50033643938710054 55944296272697174 124069358352531458 187820099104080686) (.w4 108721129337328866 209875654706402702 63263977327238662 45811459121546934)))) (.seq (.seq (.w4 100143581386966586 67487411791792214 36099627750064670 266210712513481670) (.w4 188101385001964702 108727812307223850 28643869472132522 11614396885699778)) (.seq (.w4 306599773145596242 299386999487796622 73262197187085086 56083917069812162) (.seq (.w4 303789816567497118 231449892837196642 37789104590623918 352618963469214) (.w4 124204009775891382 2611745997390638 194716248809739658 266214315908994470))))) (.seq (.seq (.seq (.w4 188101385001964702 103380964588459238 11614396885830674 195276870729010370) (.w4 48486591428269454 204993384071765762 98593875623611066 53271735837854122)) (.seq (.w4 90426797741115822 45249458356947262 124202231528359166 56085583526042094) (.seq (.w4 260437993100609078 301255656996674282 32581675778905598 492592141239350) (.w4 263391122165271494 185427295330573590 306599867700415426 185707683763263698)))) (.seq (.seq (.w4 190353253529097434 11751921823714170 66639555179513130 11895635803573614) (.seq (.w4 194153324567923998 212146971582914 34551506545345474 100844665183247226) (.w4 96483204306372054 119985342483728150 29204126236089210 194013450428943278))) (.seq (.w4 46519476003213470 85922528121653094 97041498311952170 85077437408150814) (.seq (.w4 84378281156478214 190353253405623550 290272777025030438 187820103224593862) (.w4 175215842 0 0 0)))))))
def a26 : List (Nat × Nat) := [(1886,18818985820352175612095104501864308020437007482904),(1384,36224059348039452893871345894710067229),(135,21269960407060261480138094409830211618),(532,154166227988870099543614606741542710370929137557037090),(1815,1373270170844170952825081069377351708438579000100134338590),(221,1557169635748044161987527317963602630745921599636559380510),(839,34231779186561594880695356293728444446),(1337,34231779186561594880695356294600867873),(2160,34231779186561594880695365642194534433),(1758,38882515327229582495053144173995991051),(1336,7012929251599673358053630854588896872850183958229650828521990274190344203)]
noncomputable def s27 := ReplayFast.carry4 6 s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s26,ReplayFast.get4 s26 0) p26).1 a26 = true := by
  simp only [s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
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

def outDec (w : Nat) : Nat := (List.range 53).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
def outRef (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 34 then (if page < 17 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x27ee4fd89fa93f427e64fc89f893f027de4fb88500c8118fe31f46258c39184c2f845ba8b53150029d45380a6a14c8296c5208a1113de27944ae88db117822a042408290fb01c7838a06f00dc81b3434306320c6218bc31705f30bd815ac2a0053e0a7414e0259040a08100fe016982a7032804e000c0014 else 0x286e50d8a1a9434286650c8a189430285e50b8a16942c285650a8a149428284e5098a12942428465088a109420283e5078a0e941c28365068a0c9418282e5058a0a941428265048a089410281e5038a06940c28165028a049408280e5018a02940428065008a00940027fe4ff89fe93fc27f64fe89fc93f8) else (if page < 3 then 0x28ee51d8a3a947428e651c8a38947028de51b8a36946c28d651a8a34946828ce5198a32946428c65188a30946028be5178a2e945c28b65168a2c945828ae5158a2a945428a65148a289450289e5138a26944c28965128a249448288e5118a22944428865108a209440287e50f8a1e943c287650e8a1c9438 else 0x296e52d8a5a94b4296652c8a5894b0295e52b8a5694ac295652a8a5494a8294e5298a5294a429465288a5094a0293e5278a4e949c29365268a4c9498292e5258a4a949429265248a489490291e5238a46948c29165228a449488290e5218a42948429065208a40948028fe51f8a3e947c28f651e8a3c9478)) else (if page < 6 then (if page < 5 then 0x29ee53d8a7a94f429e653c8a7894f029de53b8a7694ec29d653a8a7494e829ce5398a7294e429c65388a7094e029be5378a6e94dc29b65368a6c94d829ae5358a6a94d429a65348a6894d0299e5338a6694cc29965328a6494c8298e5318a6294c429865308a6094c0297e52f8a5e94bc297652e8a5c94b8 else 0x2a6e54d8a9a95342a6654c8a9895302a5e54b8a96952c2a5654a8a9495282a4e5498a9295242a465488a9095202a3e5478a8e951c2a365468a8c95182a2e5458a8a95142a265448a8895102a1e5438a86950c2a165428a8495082a0e5418a8295042a065408a80950029fe53f8a7e94fc29f653e8a7c94f8) else (if page < 7 then 0x2aee55d8aba95742ae655c8ab895702ade55b8ab6956c2ad655a8ab495682ace5598ab295642ac65588ab095602abe5578aae955c2ab65568aac95582aae5558aaa95542aa65548aa895502a9e5538aa6954c2a965528aa495482a8e5518aa295442a865508aa095402a7e54f8a9e953c2a7654e8a9c9538 else 0x2b6e56d8ada95b42b6656c8ad895b02b5e56b8ad695ac2b5656a8ad495a82b4e5698ad295a42b465688ad095a02b3e5678ace959c2b365668acc95982b2e5658aca95942b265648ac895902b1e5638ac6958c2b165628ac495882b0e5618ac295842b065608ac095802afe55f8abe957c2af655e8abc9578))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x2bee57d8afa95f42be657c8af895f02bde57b8af695ec2bd657a8af495e82bce5798af295e42bc65788af095e02bbe5778aee95dc2bb65768aec95d82bae5758aea95d42ba65748ae895d02b9e5738ae695cc2b965728ae495c82b8e5718ae295c42b865708ae095c02b7e56f8ade95bc2b7656e8adc95b8 else 0x2c7058dcb1b16352c6858ccb1916312c6058bcb17162d2c5858acb1516292c50589cb1316252c48588cb1116212c40587cb0f161d2c38586cb0d16192c30585cb0b16152c28584cb0916112c20583cb07160d2c18582cb0516092c10581cb0316052c065808b0096002bfe57f8afe95fc2bf657e8afc95f8) else (if page < 11 then 0x2cf059dcb3b16752ce859ccb3916712ce059bcb37166d2cd859acb3516692cd0599cb3316652cc8598cb3116612cc0597cb2f165d2cb8596cb2d16592cb0595cb2b16552ca8594cb2916512ca0593cb27164d2c98592cb2516492c90591cb2316452c88590cb2116412c8058fcb1f163d2c7858ecb1d1639 else 0x2d705adcb5b16b52d685accb5916b12d605abcb5716ad2d585aacb5516a92d505a9cb5316a52d485a8cb5116a12d405a7cb4f169d2d385a6cb4d16992d305a5cb4b16952d285a4cb4916912d205a3cb47168d2d185a2cb4516892d105a1cb4316852d085a0cb4116812d0059fcb3f167d2cf859ecb3d1679)) else (if page < 14 then (if page < 13 then 0x2df45be4b7c16f72dec5bd4b7a16f32de45bc4b7816ef2ddc5bb4b7616eb2dd45ba4b7416e72dcc5b94b7216e32dc45b84b7016df2dbc5b74b6e16db2db45b64b6c16d72dac5b54b6a16d32da45b44b6816cf2d9c5b34b6616cb2d945b24b6416c72d8c5b14b6116c12d805afcb5f16bd2d785aecb5d16b9 else 0x2e765ce8b9c97382e6e5cd8b9a97342e665cc8b9897302e5c5cb4b96172b2e545ca4b9417272e4c5c94b9217232e445c84b90171f2e3c5c74b8e171b2e345c64b8c17172e2c5c54b8a17132e245c44b88170f2e1c5c34b86170b2e145c24b8417072e0c5c14b8217032e045c04b8016ff2dfc5bf4b7e16fb) else (if page < 15 then 0x2ef65de8bbc97782eee5dd8bba97742ee65dc8bb897702ede5db8bb6976c2ed65da8bb497682ece5d98bb297642ec65d88bb097602ebe5d78bae975c2eb65d68bac97582eae5d58baa97542ea65d48ba897502e9e5d38ba6974c2e965d28ba497482e8e5d18ba297442e865d08ba097402e7e5cf8b9e973c else (if page < 16 then 0x2f765ee8bdc97b82f6e5ed8bda97b42f665ec8bd897b02f5e5eb8bd697ac2f565ea8bd497a82f4e5e98bd297a42f465e88bd097a02f3e5e78bce979c2f365e68bcc97982f2e5e58bca97942f265e48bc897902f1e5e38bc6978c2f165e28bc497882f0e5e18bc297842f065e08bc097802efe5df8bbe977c else 0x2ff65fe8bfc97f82fee5fd8bfa97f42fe65fc8bf897f02fde5fb8bf697ec2fd65fa8bf497e82fce5f98bf297e42fc65f88bf097e02fbe5f78bee97dc2fb65f68bec97d82fae5f58bea97d42fa65f48be897d02f9e5f38be697cc2f965f28be497c82f8e5f18be297c42f865f08be097c02f7e5ef8bde97bc))))) else (if page < 25 then (if page < 21 then (if page < 19 then (if page < 18 then 0x307660e8c1c9838306e60d8c1a9834306660c8c189830305e60b8c16982c305660a8c149828304e6098c12982430466088c109820303e6078c0e981c30366068c0c9818302e6058c0a981430266048c089810301e6038c06980c30166028c049808300e6018c02980430066008c0098002ffe5ff8bfe97fc else 0x30f661e8c3c987830ee61d8c3a987430e661c8c38987030de61b8c36986c30d661a8c34986830ce6198c32986430c66188c30986030be6178c2e985c30b66168c2c985830ae6158c2a985430a66148c289850309e6138c26984c30966128c249848308e6118c22984430866108c209840307e60f8c1e983c) else (if page < 20 then 0x317a62f0c5d98b9317062dcc5b18b5316862ccc5918b1316062bcc5718ad315862acc5518a93150629cc5318a53148628cc5118a13140627cc4f189d31366268c4c9898312e6258c4a989431266248c489890311e6238c46988c31166228c449888310e6218c42988431066208c40988030fe61f8c3e987c else 0x31fa63f0c7d98fa31f263e0c7b98f631ea63d0c7998f231e263c0c7798ee31da63b0c7598ea31d263a0c7398e631ca6390c7198e231c26380c6f98de31ba6370c6d98da31b26360c6b98d631aa6350c6998d231a26340c6798ce319a6330c6598ca31926320c6398c6318a6310c6198c231826300c5f98be)) else (if page < 23 then (if page < 22 then 0x327a64f0c9d993a327264e0c9b9936326a64d0c999932326264c0c97992e325a64b0c95992a325264a0c939926324a6490c91992232426480c8f991e323a6470c8d991a32326460c8b9916322a6450c89991232226440c87990e321a6430c85990a32126420c839906320a6410c81990232026400c7f98fe else 0x32fa65f0cbd997a32f265e0cbb997632ea65d0cb9997232e265c0cb7996e32da65b0cb5996a32d265a0cb3996632ca6590cb1996232c26580caf995e32ba6570cad995a32b26560cab995632aa6550ca9995232a26540ca7994e329a6530ca5994a32926520ca39946328a6510ca1994232826500c9f993e) else (if page < 24 then 0x337a66f0cdd99ba337266e0cdb99b6336a66d0cd999b2336266c0cd799ae335a66b0cd599aa335266a0cd399a6334a6690cd199a233426680ccf999e333a6670ccd999a33326660ccb9996332a6650cc9999233226640cc7998e331a6630cc5998a33126620cc39986330a6610cc1998233026600cbf997e else 0x33fa67f0cfd99fa33f267e0cfb99f633ea67d0cf999f233e267c0cf799ee33da67b0cf599ea33d267a0cf399e633ca6790cf199e233c26780cef99de33ba6770ced99da33b26760ceb99d633aa6750ce999d233a26740ce799ce339a6730ce599ca33926720ce399c6338a6710ce199c233826700cdf99be))) else (if page < 29 then (if page < 27 then (if page < 26 then 0x347a68f0d1d9a3a347268e0d1b9a36346a68d0d199a32346268c0d179a2e345a68b0d159a2a345268a0d139a26344a6890d119a2234426880d0f9a1e343a6870d0d9a1a34326860d0b9a16342a6850d099a1234226840d079a0e341a6830d059a0a34126820d039a06340a6810d019a0234026800cff99fe else 0x34fa69f0d3d9a7a34f269e0d3b9a7634ea69d0d399a7234e269c0d379a6e34da69b0d359a6a34d269a0d339a6634ca6990d319a6234c26980d2f9a5e34ba6970d2d9a5a34b26960d2b9a5634aa6950d299a5234a26940d279a4e349a6930d259a4a34926920d239a46348a6910d219a4234826900d1f9a3e) else (if page < 28 then 0x357a6af0d5d9aba35726ae0d5b9ab6356a6ad0d599ab235626ac0d579aae355a6ab0d559aaa35526aa0d539aa6354a6a90d519aa235426a80d4f9a9e353a6a70d4d9a9a35326a60d4b9a96352a6a50d499a9235226a40d479a8e351a6a30d459a8a35126a20d439a86350a6a10d419a8235026a00d3f9a7e else 0x35fa6bf0d7d9afa35f26be0d7b9af635ea6bd0d799af235e26bc0d779aee35da6bb0d759aea35d26ba0d739ae635ca6b90d719ae235c26b80d6f9ade35ba6b70d6d9ada35b26b60d6b9ad635aa6b50d699ad235a26b40d679ace359a6b30d659aca35926b20d639ac6358a6b10d619ac235826b00d5f9abe)) else (if page < 31 then (if page < 30 then 0x367a6cf0d9d9b3a36726ce0d9b9b36366a6cd0d999b3236626cc0d979b2e365a6cb0d959b2a36526ca0d939b26364a6c90d919b2236426c80d8f9b1e363a6c70d8d9b1a36326c60d8b9b16362a6c50d899b1236226c40d879b0e361a6c30d859b0a36126c20d839b06360a6c10d819b0236026c00d7f9afe else 0x36fa6df0dbd9b7a36f26de0dbb9b7636ea6dd0db99b7236e26dc0db79b6e36da6db0db59b6a36d26da0db39b6636ca6d90db19b6236c26d80daf9b5e36ba6d70dad9b5a36b26d60dab9b5636aa6d50da99b5236a26d40da79b4e369a6d30da59b4a36926d20da39b46368a6d10da19b4236826d00d9f9b3e) else (if page < 32 then 0x377a6ef0ddd9bba37726ee0ddb9bb6376a6ed0dd99bb237626ec0dd79bae375a6eb0dd59baa37526ea0dd39ba6374a6e90dd19ba237426e80dcf9b9e373a6e70dcd9b9a37326e60dcb9b96372a6e50dc99b9237226e40dc79b8e371a6e30dc59b8a37126e20dc39b86370a6e10dc19b8237026e00dbf9b7e else (if page < 33 then 0x37fc6ff4dfe1bfb37f46fe4dfc1bf737ec6fd4dfa1bf337e46fc4df81bef37dc6fb4df61beb37d46fa4df41be737cc6f94df21be337c46f84df01bdf37bc6f74dee1bdb37b46f64dec1bd737aa6f50de99bd237a26f40de79bce379a6f30de59bca37926f20de39bc6378a6f10de19bc237826f00ddf9bbe else 0x387e70f8e1e9c3c387670e8e1c9c38386e70d8e1a9c34386670c8e189c30385e70b8e169c2c385670a8e149c28384e7098e129c2438467088e109c20383e7078e0e9c1c38367068e0c9c18382e7058e0a9c1438267048e089c10381e7038e069c0c38167028e049c08380e7014e021c0338047004e001bff)))))) else (if page < 51 then (if page < 42 then (if page < 38 then (if page < 36 then (if page < 35 then 0x38fe71f8e3e9c7c38f671e8e3c9c7838ee71d8e3a9c7438e671c8e389c7038de71b8e369c6c38d671a8e349c6838ce7198e329c6438c67188e309c6038be7178e2e9c5c38b67168e2c9c5838ae7158e2a9c5438a67148e289c50389e7138e269c4c38967128e249c48388e7118e229c4438867108e209c40 else 0x397e72f8e5e9cbc397672e8e5c9cb8396e72d8e5a9cb4396672c8e589cb0395e72b8e569cac395672a8e549ca8394e7298e529ca439467288e509ca0393e7278e4e9c9c39367268e4c9c98392e7258e4a9c9439267248e489c90391e7238e469c8c39167228e449c88390e7218e429c8439067208e409c80) else (if page < 37 then 0x39fe73f8e7e9cfc39f673e8e7c9cf839ee73d8e7a9cf439e673c8e789cf039de73b8e769cec39d673a8e749ce839ce7398e729ce439c67388e709ce039be7378e6e9cdc39b67368e6c9cd839ae7358e6a9cd439a67348e689cd0399e7338e669ccc39967328e649cc8398e7318e629cc439867308e609cc0 else 0x3a8074fce9f1d3d3a7874ece9d1d393a7074d8e9a9d343a6674c8e989d303a5e74b8e969d2c3a5674a8e949d283a4e7498e929d243a467488e909d203a3e7478e8e9d1c3a367468e8c9d183a2e7458e8a9d143a267448e889d103a1e7438e869d0c3a167428e849d083a0e7418e829d043a067408e809d00)) else (if page < 40 then (if page < 39 then 0x3b0275fcebf1d7d3af875ecebd1d793af075dcebb1d753ae875cceb91d713ae075bceb71d6d3ad875aceb51d693ad0759ceb31d653ac8758ceb11d613ac0757ceaf1d5d3ab8756cead1d593ab0755ceab1d553aa8754cea91d513aa0753cea71d4d3a98752cea51d493a90751cea31d453a88750cea11d41 else 0x3b847704ee01dbf3b7c76f4ede1dbb3b7476e4edc1db73b6c76d4eda1db33b6476c4ed81daf3b5c76b4ed61dab3b5476a4ed41da73b4c7694ed21da33b447684ed01d9f3b3c7674ece1d9b3b347664ecb9d963b2a7650ec99d923b227640ec79d8e3b1a7630ec59d8a3b127620ec39d863b0a7610ec19d82) else (if page < 41 then 0x3c047804f001dff3bfc77f4efe1dfb3bf477e4efc1df73bec77d4efa1df33be477c4ef81def3bdc77b4ef61deb3bd477a4ef41de73bcc7794ef21de33bc47784ef01ddf3bbc7774eee1ddb3bb47764eec1dd73bac7754eea1dd33ba47744ee81dcf3b9c7734ee61dcb3b947724ee41dc73b8c7714ee21dc3 else 0x3c847904f201e3f3c7c78f4f1e1e3b3c7478e4f1c1e373c6c78d4f1a1e333c6478c4f181e2f3c5c78b4f161e2b3c5478a4f141e273c4c7894f121e233c447884f101e1f3c3c7874f0e1e1b3c347864f0c1e173c2c7854f0a1e133c247844f081e0f3c1c7834f061e0b3c147824f041e073c0c7814f021e03))) else (if page < 46 then (if page < 44 then (if page < 43 then 0x3d047a04f401e7f3cfc79f4f3e1e7b3cf479e4f3c1e773cec79d4f3a1e733ce479c4f381e6f3cdc79b4f361e6b3cd479a4f341e673ccc7994f321e633cc47984f301e5f3cbc7974f2e1e5b3cb47964f2c1e573cac7954f2a1e533ca47944f281e4f3c9c7934f261e4b3c947924f241e473c8c7914f221e43 else 0x3d867b08f609ec03d7e7af8f5e9ebc3d767ae8f5c9eb83d6e7ad8f5a9eb43d667ac8f589eb03d5e7ab8f569eac3d567aa8f549ea83d4e7a98f529ea43d467a88f509ea03d3e7a78f4e9e9c3d367a68f4c9e983d2e7a58f4a9e943d267a48f489e903d1e7a38f469e8c3d167a28f449e883d0e7a18f429e84) else (if page < 45 then 0x3e067c08f809f003dfe7bf8f7e9efc3df67be8f7c9ef83dee7bd8f7a9ef43de67bc8f789ef03dde7bb8f769eec3dd67ba8f749ee83dce7b98f729ee43dc67b88f709ee03dbe7b78f6e9edc3db67b68f6c9ed83dae7b58f6a9ed43da67b48f689ed03d9e7b38f669ecc3d967b28f649ec83d8e7b18f629ec4 else 0x3e887d0cfa11f413e807cfcf9f1f3d3e787cecf9d1f393e707cdcf9b1f353e667cc8f989f303e5e7cb8f969f2c3e567ca8f949f283e4e7c98f929f243e467c88f909f203e3e7c78f8e9f1c3e367c68f8c9f183e2e7c58f8a9f143e267c48f889f103e1e7c38f869f0c3e167c28f849f083e0e7c18f829f04)) else (if page < 48 then (if page < 47 then 0x3f087e0cfc11f813f007dfcfbf1f7d3ef87decfbd1f793ef07ddcfbb1f753ee87dccfb91f713ee07dbcfb71f6d3ed87dacfb51f693ed07d9cfb31f653ec87d8cfb11f613ec07d7cfaf1f5d3eb87d6cfad1f593eb07d5cfab1f553ea87d4cfa91f513ea07d3cfa71f4d3e987d2cfa51f493e907d1cfa31f45 else 0x3f887f0cfe11fc13f807efcfdf1fbd3f787eecfdd1fb93f707edcfdb1fb53f687eccfd91fb13f607ebcfd71fad3f587eacfd51fa93f507e9cfd31fa53f487e8cfd11fa13f407e7cfcf1f9d3f387e6cfcd1f993f307e5cfcb1f953f287e4cfc91f913f207e3cfc71f8d3f187e2cfc51f893f107e1cfc31f85) else (if page < 49 then 0x4008800d001200140007ffcfff1ffd3ff87fecffd1ff93ff07fdcffb1ff53fe87fccff91ff13fe07fbcff71fed3fd87facff51fe93fd07f9cff31fe53fc87f8cff11fe13fc07f7cfef1fdd3fb87f6cfed1fd93fb07f5cfeb1fd53fa87f4cfe91fd13fa07f3cfe71fcd3f987f2cfe51fc93f907f1cfe31fc5 else (if page < 50 then 0x4088810d0212041408080fd01f203d407880ed01d2039407080dd01b2035406880cd0192031406080bd017202d405880ad01520294050809d01320254048808d01120214040807d00f201d4038806d00d20194030805d00b20154028804d00920114020803d007200d4018802d00520094010801d0032005 else 0x410a8211041a0824102820103fa07e40fa81f103da07a40f281e103ba07640ea81d1039a07240e281c1037a06e40da81b1035a06a40d0819d033206540c8818d031206140c0817d02f205d40b8816d02d205940b0815d02b205540a8814d029205140a0813d027204d4098812d02520494090811d0232045))))) else (if page < 60 then (if page < 55 then (if page < 53 then (if page < 52 then 0x418a8311061a0c24182830105fa0be417a82f105da0ba417282e105ba0b6416a82d1059a0b2416282c1057a0ae415a82b1055a0aa415282a1053a0a6414a8291051a0a24142828104fa09e413a827104da09a4132826104ba096412a8251049a09241228241047a08e411a8231045a08a41128221043a086 else 0x420a8411081a1024202840107fa0fe41fa83f107da0fa41f283e107ba0f641ea83d1079a0f241e283c1077a0ee41da83b1075a0ea41d283a1073a0e641ca8391071a0e241c2838106fa0de41ba837106da0da41b2836106ba0d641aa8351069a0d241a28341067a0ce419a8331065a0ca41928321063a0c6) else (if page < 54 then 0x428a85110a1a1424282850109fa13e427a84f109da13a427284e109ba136426a84d1099a132426284c1097a12e425a84b1095a12a425284a1093a126424a8491091a1224242848108fa11e423a847108da11a4232846108ba116422a8451089a11242228441087a10e421a8431085a10a42128421083a106 else 0x430a86110c1a182430286010bfa17e42fa85f10bda17a42f285e10bba17642ea85d10b9a17242e285c10b7a16e42da85b10b5a16a42d285a10b3a16642ca85910b1a16242c285810afa15e42ba85710ada15a42b285610aba15642aa85510a9a15242a285410a7a14e429a85310a5a14a429285210a3a146)) else (if page < 57 then (if page < 56 then 0x438a87110e1a1c2438287010dfa1be437a86f10dda1ba437286e10dba1b6436a86d10d9a1b2436286c10d7a1ae435a86b10d5a1aa435286a10d3a1a6434a86910d1a1a2434286810cfa19e433a86710cda19a433286610cba196432a86510c9a192432286410c7a18e431a86310c5a18a431286210c3a186 else 0x440c881510222034404880510021ff43fc87f50fe21fb43f487e50fc21f743ec87d50fa21f343e487c50f821ef43dc87b50f621eb43d487a50f421e743cc87950f1a1e243c287810efa1de43ba87710eda1da43b287610eba1d643aa87510e9a1d243a287410e7a1ce439a87310e5a1ca439287210e3a1c6) else (if page < 58 then 0x448c8915122224344848905120223f447c88f511e223b447488e511c2237446c88d511a2233446488c5118222f445c88b5116222b445488a51142227444c8895112222344448885110221f443c887510e221b4434886510c2217442c885510a221344248845108220f441c8835106220b441488251042207 else (if page < 59 then 0x450c8a15142228345048a05140227f44fc89f513e227b44f489e513c227744ec89d513a227344e489c5138226f44dc89b5136226b44d489a5134226744cc8995132226344c48985130225f44bc897512e225b44b4896512c225744ac895512a225344a48945128224f449c8935126224b449489251242247 else 0x458e8b19162a2c445868b09160a2c0457e8af915ea2bc45768ae915ca2b8456e8ad915aa2b445668ac9158a2b0455e8ab9156a2ac45568aa9154a2a8454e8a99152a2a345448a85150229f453c8a7514e229b45348a6514c2297452c8a5514a229345248a45148228f451c8a35146228b45148a251442287)))) else (if page < 64 then (if page < 62 then (if page < 61 then 0x461a8c31185a30a46108c1d183230546088c0d181230146008bfd17f22fc45f68be917ca2f845ee8bd917aa2f445e28bc1177a2ee45da8bb1175a2ea45d28ba117322e545c68b89170a2e045be8b7916ea2dc45b68b6916ca2d845ae8b5916aa2d445a68b49168a2d0459e8b39166a2cc45968b29164a2c8 else 0x46a68d491a8a350469e8d391a6a34c46948d251a42347468c8d151a2234346848d051a0233f467c8cf519da33a46728ce119ba336466a8cd1199a33246628cc1197a32e465a8cb1195a32a46528ca1193a32546488c89190a320463e8c7918ea31c46368c6918ca317462c8c5518a231346248c45188230f) else (if page < 63 then 0x473a8e711cda39a47328e611cba396472a8e511c9a39247228e411c7a38e471a8e311c5a38a47128e211c3a386470a8e111c1a38247028e011bfa37e46fa8df11bda37a46f28de11bba37646ea8dd11b9a37246e28dc11b7a36e46da8da91b4a36746cc8d951b2236246be8d751ae235b46b28d611ab2354 else 0x47d08f9d1f323e447c68f851f023df47bc8f751ee23db47b48f651ec23d647aa8f4d1e923d0479c8f351e623cb47948f211e3a3c6478a8f111e123c147808efd1df23bd47788eed1dd23b947708edd1db23b547688ecd1d8a3b0475e8eb91d623aa47528ea11d3a3a6474a8e911d1a3a247428e811cfa39e)) else (if page < 66 then (if page < 65 then 0x485690a9214a428484e9099212a42448469089210a420483e907920ea41c4836906920ca418482e905920aa41448269049208a410481e9039206a40c48169029204a408480e9019202a40448069009200a40047fe8ff91fea3fc47f68fe91fca3f847ee8fd91faa3f447e68fc91f7a3ee47da8fb11f5a3e9 else 0x4aa6ab3d31426305122af5d587276d4cd4a04952027e35a7eb11d5bfa4e54f709af5267abf154b49a1928fa5e65696b1355b92ccf4968929922c245448a6913d227244d4896912522424464888910d2212440487e90f921ea43c487690e921ca438486e90d921aa434486690c9218a430485e90b9216a42c) else (if page < 67 then 0x5572ae552cd2bf64c6c9f15417a88f59d6b3dd52bad20581c96f1666a9ce5932990153bac1c4e5ca9213f7ac6e59029f1d5712c0a4d94aa3966facd4498aadd96552a324ca0a1d92742aeb4d7cb41160f25165764b03d55f2d2b5920b511614a9e24c44afd55ed2c59584e98e55b6ad134c34986d546275d else (if page < 68 then 0x5a54a7cd400a59757a29b392a0aa2258309e456812cfb544aaefd4f7250649ee970958bab2c4b7a9c6d5c9a9e55552949d2c0278e5854a28131baab258c2b4f1505abe850caa201468a8254d3aaded3b5254059a2af795cd2c504d10aaa16112c05568cb0596272a3155f497915cb2b895076abd530fab7a else 0x14f92b98)))))))
  (v >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := outDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet) i)
noncomputable def outRhs (i : Nat) : Nat :=
  let r := outRef i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r)
  else if r<9402 then prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet) (r-5054)) else get4 s27 (r-9402)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg1 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg2 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg3 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg4 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg5 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg6 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg7 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg8 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg9 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg10 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg11 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg12 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg13 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg14 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg15 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg16 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg17 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg18 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg19 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg20 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg21 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg22 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg23 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg24 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg25 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg26 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg27 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg28 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg29 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg30 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg31 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg32 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg33 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg34 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg35 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg36 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg37 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg38 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg39 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg40 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg41 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg42 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg43 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg44 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg45 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg46 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg47 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg48 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg49 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg50 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg51 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg52 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg53 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg54 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg55 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg56 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg57 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg58 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg59 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg60 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg61 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg62 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg63 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg65 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg66 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg67 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg68 : ∀ i : Fin 2, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outEq (i : Nat) (hi : i<4354) : wantedMask i=outRhs i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  unfold OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2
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
