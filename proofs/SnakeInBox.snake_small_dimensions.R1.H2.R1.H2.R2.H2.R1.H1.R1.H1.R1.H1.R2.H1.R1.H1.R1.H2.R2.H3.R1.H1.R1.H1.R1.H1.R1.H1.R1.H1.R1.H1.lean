import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  let v : Nat := (if page < 16 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x424108041c104040c0ff03d40ef03ac0e903a00e703980e403680d503500d303480d103400ce032c0c803100bb02cc0b202c40b002b80ad02b00a7026809502500930248091024008b0228089021807901b806a0190063018005f017805d011404300fc03b006c01a00640180058014 else 0x7101c206f81bd06b01a606941a4068c1a206741970648191063c18e063418b0618184060417705d416e05ac16a0598164055c15105301450508141050013f04f813d04ec13a04e413804dc13504d013304c012f04b812d04b012704981250490123048011d046c11a043410c042c10a) else (if page < 3 then 0x99c2650990263098825f096c25a0960252092824108f423c08ec23a08e423808d423308c823108c020e083020b0820204080c202080420007fc1fe07f41fb07e81f907e01f707d81f507d01f207c41f007b41ea07941e307881e107781db07681d8075c1cf07381ca07241c8071c1c6 else 0xb642d70b582d50b4c2d20b442d00b3c2ce0b342cc0b2c2c90b202c70b182c50b102c10afc2bd0af02b80adc2b60ad42b30ac82b10ac02af0ab82ad0ab02ab0aa82a90aa02a60a942a40a8c2a20a842a00a7c29e0a7429a0a5c2960a502930a1828009e027009bc26e09b026a09a4268)) else (if page < 6 then (if page < 5 then 0xf3c3cb0f283c90f103c30f083c10f003b80e7839d0e7039b0e643980e583950e503770dcc36e0da83690da03620d8435f0d783400cfc33e0cf43290c9c3260c943240c583140c183050c103030c083010c002fe0bf42fc0be82f90be02f10bb82ed0bac2e90b942e40b882df0b702db else 0x12d84b512d04b312c84af12b84a911f847c11ec47911e047511d047311b846a11a4466118846111784581154451113444c112c44711184451110443110844010f8439108041e107441c106c4160ff03fa0fe43f80fdc3f60fd03f30fc83f10fc03e90f9c3e10f783dc0f683d90f583d2) else (if page < 7 then 0x158055f157855d154854e1534546150454014fc53e14f453c14ec53a14e453814dc52d14a4528148c5221484520147c51e147451c146c51914605171458515144c512143c50e143450c142c50a1424508141c506141050313b84ed13b04eb13a84e913a04e713984e313844dd12e04b7 else 0x17fc5fe17f45fc17ec5fa17e45f817c85f017bc5d517445cd17205c717145c4170c5c216fc5bb16d85b516d05b316c85b116b45ac16ac5aa16a05a7166c591164058f163858c161c5861614584160c582160458015fc57e15f457c15e056d15b056a15a4568159c56615945641588561))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x1aa06a71a9069d1a586951a506921a446891a1c6861a0c6821a0067c19cc66c19a8668199c6661994664198c6621984660197c65e197465c196c65a1964658195c65619506531948651193464b192864818f463c18ec63318c863118c062f18b86271898625183860d18306021804600 else 0x1cf473b1ce072a1ca47271c987251c907231c887211c7c71e1c7071b1c687191c607171c587151c507131c487111c3070b1c287091c207071c006fa1bc46f01bbc6ee1bb46eb1b9c6e61b946e41b706d81b406cc1b2c6c71b186c51b006bf1af46bc1aec6ba1ae46b81adc6b21ac46ab) else (if page < 11 then 0x1f707da1f647d71f587d51f4c7d21f447d01f3c7ce1f347cc1f2c7ca1f247c81f1c7c61f147c41f0c7c21ef87bd1ef07bb1ee47ae1e587951e507921e447901e3878a1e247881e1c7861e107831dfc77e1de47781dd07701d8875c1d587541d3c74c1d2c74a1d187441d087401cfc73e else 0x2260892223c88e223488b2224888221c883220487521d087321c887121c086f2160854214c8522144850213c848211884520d082b20a882920a0827209882520908232088821208081f206881520408041ff47fc1fec7f91fe07f71fd87f51fd07f31fc87f11fc07ee1fb47ec1fac7ea)) else (if page < 14 then (if page < 13 then 0x257095b256895925549532548951254094f253894d24f893d24bc92e24b492c24ac92a247891d246c91a24649172454914244c91223e88f923e08f723c08ed23ac8e923908e323788db23648d8235c8d623548d423488cf23388cd23308cb22f88bc22ec8ba22dc8b622ac8aa22a48a8 else 0x281ca0627b89ed27b09eb27a09e4278c9e227849e0277c9de27749dc276c9d8275c9d627549d427409ce27089b926e09b626d49b026b49aa26a49a5268099f267899d267099b266899726589952650993262498725f097b25e497525cc97225c497025b896d25b096b25a8966258895d) else (if page < 15 then 0x29e4a7829d4a7429cca7229c4a7029bca6e29b0a6b29a8a6929a0a672990a632988a612980a5f2970a5b2968a59294ca502938a4c2928a432908a3f28f8a3d28f0a3b28e8a3928e0a3728d8a3528c8a3128c0a2f28b8a2c28a8a2928a0a27288ca122844a10283ca0e2834a0c2828a08 else 0x5059415504d3fe4fed3f74fd53f34fc13ed4fb13eb4fa93e84f9d0a141b506b4199061416d052414104b410103940750153fe8ff23f50fcc3ea0fa03dd0f6c3ce4f313bf4ef53a90e963744dc935a4d6133e8cf231bcb262c78a8f2a38a8d2a2ca882a1ca862a14a832a00a7f29f8a7c)))) else (if page < 24 then (if page < 20 then (if page < 18 then (if page < 17 then 0x53294c953154c252fd4b652d54af526d49a52614975259491523d48e52354875211482520548051fd47e51f547c51ed47a51e547451b946951a1467519946551914635189461518145b51694595161457515944d513144b51294495121447511944450f943d50f143b50e942a50a5427 else 0x5595564558d55e55615575551553554154f55395455511543550553e54dd52d54a95285499520547d51e54755125445510543d50d543150b5429504540d50154014ff53f94fd53f14fb53e94f953e14f753d94f453cd4f253c54f053954e4538d4e253854e0535d4d653554d153414cd) else (if page < 19 then 0x5c7570d5c2d7065c116f95bc16e25b856da5b616d55b356cb5b296b15ac16ad5a896945a3968259fd67e59a1661597964f590d64058fd63d58ed63958a9629584960d582d60356f95bb56d55b456cd5b156a55a85695594564d5915629587560d57955e157355c557055b156b55a9566 else 0x6019805600d80160017fe5fd57f25fc57ef5fb97ed5f8d7e15f817d35f397cd5f317c65f157c35f057c05ef57ba5ec17ae5ea57a85e9d7a65e957a15e817995e497915e157805dfd77c5de976a5d9d7635d897615d617565d5174e5d2d74a5d197445cfd7345ccd7315cc172d5cb1726)) else (if page < 22 then (if page < 21 then 0x65cd9616551948651993a64e591a6455914644d911644190a642590664058f963718da63618d763598d363358cc63298c962fd8bd62cd8b262a58a862998a5629189c6265898624588e621588161f987161b986d61a5861617d858615d852614584b611583260c182b60a18266055811 else 0x6ba5ae56b8dae26b85adc6b61ad66b51ad26b41ac96ae1ab76ad1aac6aa9aa36a85a9f6a75a996a55a8b6a29a8969e9a7869d5a7469cda7169b9a6b69a9a68699da4f692da426901a3868b5a1c6841a0d68259ff67e99f467c59e5677d9d166d99af669999f663198365f597865dd974) else (if page < 23 then 0x7051c066ffdbf56fd1bec6fadbea6f6dbd76f45bcf6f35bcb6f1dbc66f15bc16f01bb86ed1baf6eadba46e7db9d6e59b936e35b8b6e21b7c6dcdb716da9b646d8db626d79b5d6d5db566d55b516d35b4a6d25b456d01b3a6ccdb2e6c91b1f6c5db156c49b086c01af96be1af56bcdaec else 0x77e9def77b9dec77adde97791de27781ddf7775dda775ddd6772ddb376b5da67695da37685d9e7641d8575e5d6b74e5d3874c1d2e748dd0873c9cee737dcd7734dcc57305cc072f9cb872d1ca5728dc9c724dc91723dc8b71e1c7771b1c68719dc667195c647151c3d70bdc2c70adc18))) else (if page < 28 then (if page < 26 then (if page < 25 then 0x7eb5fab7ea1fa07e79f9d7e71f987e3df8b7e21f837e05f747d2df4a7d15f447ce1f317cc1f2f7c75f147c2df0a7c25f087bfdeed7ba5ee67b7dedb7af5eba7ad9eb57acde9c7a49e847a05e7779c5e697981e5a7911e4278fde2e78a9e287885e20787de197859e147815e04780de02 else 0x8276094824e091824208d822e08a820207781d206b819a0628176050812a046811203880de03680d603480ce03280be029808601e807601b8066018805e015803e00b802600780160017ff5ffb7fe9ff77fd9fed7fa1fe77f95fe07f61fcf7f35fc87f19fbd7eddfb67ed1fb37ec5faf) else (if page < 27 then 0x884e211883e20e882e20688161fb87da1ea87a61e7879a1e3872e1c086c61aa86861a0867a199865618f863a187861a17985c617085be16e85b616c8596163857615c856e158853e14e852214784ea13984d6116843a10b84260fc83ee0db830a0c082f60bc82da0b082a60a3828609e else 0x8c623178c563148c4a3118c3e30e8c3630c8c2e30a8c163018bee2fa8bae2e88b8a2e18b7a2da8b5e2cf8b3a2bc8aee2b58abe2a98aa229a8a662988a5e2948a4a2908a3e28e8a2a27c89ee26d89b226b899e265897625c896e2568952250893e23d88da23088be22e88b6229889e218)) else (if page < 30 then (if page < 29 then 0x94e2524946e50293fa4fb93e64f8937e4d8928247591d247391a6462916e457913644b912a4479106422905e3e58f463bb8eaa3a88e8a39f8e763958e4638b8e223878e0637c8dee37a8dca36f8dba3688d9e3638d8a3618d8235f8d5634b8d1a3438cfe33e8cee33a8cca3308cbe325 else 0x9b066be9af26b89ade6b69ad66b49ace6b19ac26af9aba6ad9ab26ab9aaa6a99a966a39a8669e9a7669a9a4a68e9a3668c9a2a68399ea67999ca6619962657995a655993e64e991a63f98f663998da626987e61d987261b986a61598225de973a5af968659c961a58195be558955a53c) else (if page < 31 then 0x9cea7399ce27379cd67319cb67299c9e7269c967209c7a71d9c7271b9c6a7199c627169c5670e9c3670c9c267089c1e7069c167039c0a7019c026fb9bea6f79bda6f59bce6f19bc26ee9bb66ea9ba66e69b926e19b666d89b5e6d59b4e6d19b426cf9b366ca9b266c89b1e6c59b126c2 else (if page < 32 then 0x9f227c79f1a7c59f127c39f067bb9ede7b59ed27b39ec67b09eba7ab9eaa7a89e9e7a69e8e7a19e7e79e9e727969e567949e4e7909e3a78c9e2e78a9e227879e1a7859e1277e9df677c9de67779dda7759dce7719dae76a9da275a9d627569d4a7519d427479d127429d0273d9cf273b else 0xa14a824a05a8059fb67ec9fae7ea9fa67e79f967e49f8e7dd9f6e7da9f667d89f5e7d69f567d49f4a7d19f3e7ce9f367cc9f2a7c9))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def rhs (i : Nat) : Nat :=
  let r := refAt i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r) else prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket) (r-5054))

noncomputable def seedValue (i : Nat) : Nat := rhs (if i<2078 then i else 0)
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
theorem inPg0 : ∀ i : Fin 64, refAt (0+i.val)<10323 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg1 : ∀ i : Fin 64, refAt (64+i.val)<10323 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg2 : ∀ i : Fin 64, refAt (128+i.val)<10323 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg3 : ∀ i : Fin 64, refAt (192+i.val)<10323 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg4 : ∀ i : Fin 64, refAt (256+i.val)<10323 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg5 : ∀ i : Fin 64, refAt (320+i.val)<10323 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg6 : ∀ i : Fin 64, refAt (384+i.val)<10323 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg7 : ∀ i : Fin 64, refAt (448+i.val)<10323 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg8 : ∀ i : Fin 64, refAt (512+i.val)<10323 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg9 : ∀ i : Fin 64, refAt (576+i.val)<10323 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg10 : ∀ i : Fin 64, refAt (640+i.val)<10323 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg11 : ∀ i : Fin 64, refAt (704+i.val)<10323 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg12 : ∀ i : Fin 64, refAt (768+i.val)<10323 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg13 : ∀ i : Fin 64, refAt (832+i.val)<10323 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg14 : ∀ i : Fin 64, refAt (896+i.val)<10323 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg15 : ∀ i : Fin 64, refAt (960+i.val)<10323 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg16 : ∀ i : Fin 64, refAt (1024+i.val)<10323 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg17 : ∀ i : Fin 64, refAt (1088+i.val)<10323 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg18 : ∀ i : Fin 64, refAt (1152+i.val)<10323 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg19 : ∀ i : Fin 64, refAt (1216+i.val)<10323 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg20 : ∀ i : Fin 64, refAt (1280+i.val)<10323 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg21 : ∀ i : Fin 64, refAt (1344+i.val)<10323 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg22 : ∀ i : Fin 64, refAt (1408+i.val)<10323 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg23 : ∀ i : Fin 64, refAt (1472+i.val)<10323 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg24 : ∀ i : Fin 64, refAt (1536+i.val)<10323 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg25 : ∀ i : Fin 64, refAt (1600+i.val)<10323 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg26 : ∀ i : Fin 64, refAt (1664+i.val)<10323 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg27 : ∀ i : Fin 64, refAt (1728+i.val)<10323 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg28 : ∀ i : Fin 64, refAt (1792+i.val)<10323 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg29 : ∀ i : Fin 64, refAt (1856+i.val)<10323 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg30 : ∀ i : Fin 64, refAt (1920+i.val)<10323 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg31 : ∀ i : Fin 64, refAt (1984+i.val)<10323 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg32 : ∀ i : Fin 30, refAt (2048+i.val)<10323 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inEq (i : Nat) (hi : i<2078) : refAt i<10323 := by
  by_cases he0_16 : i<1024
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
          · have h := inPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
  · by_cases he16_24 : i<1536
    · by_cases he16_20 : i<1280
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
          · have h := inPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
    · by_cases he24_28 : i<1792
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
      · by_cases he28_30 : i<1920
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedOk (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 5269, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket) j))) (i : Nat) (iok : i<2078) : Sat f (rhs i) := by
  have e := inEq i iok
  unfold rhs
  split
  · exact hr _ (by assumption)
  · exact hi _ (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem seedInit (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 5269, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket) j))) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  split
  · exact seedOk f hr hi _ (by assumption)
  · exact seedOk f hr hi 0 (by decide)

def p0 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 138419509810372473 252838240660987994 68611396133654810 127019442326013626) (.w4 60591243884596734 213291922151906266 224410248197637010 162907849747144486)) (.seq (.w4 292526999296871502 41592323980202194 129411898238246586 47499183911796738) (.w4 277886185813253686 292104906953527242 260720511514517590 48769867039182766))) (.seq (.seq (.w4 135890924983754858 289290191675138122 137298072366817178 292426239496228702) (.w4 4293925821813329 10207735142358994 143767448289222702 132646352201781246)) (.seq (.w4 47500253127442754 44684215088644110 140531117455773618 180919856175030319) (.w4 135323370845308214 252838744194882018 126878288288484778 61152287737580206)))) (.seq (.seq (.seq (.w4 210056978566024194 47507206909141110 492926977377486 292104906953531098) (.w4 48769867009953374 142224137855508586 136308305520435290 141512813975376190)) (.seq (.w4 140394520310915150 137298072366817178 289293863872958302 291436442681151406) (.w4 190914151513787809 126314895928528422 123782570348321554 138982712939974590))) (.seq (.seq (.w4 205267699157638114 123082649632838342 126877150106291586 61433779886819230) (.w4 227363390371466242 150522903667480278 156575247074136250 141516331428286538)) (.seq (.w4 140535257799270478 138419509802639258 76921689691197094 289290191815642966) (.seq (.w4 272397951147024470 32158909347205830 137852917469611922 63406479784740538) (.w4 194294796404328538 142501064355285070 141935953980360498 145034394963218074)))))) (.seq (.seq (.seq (.seq (.w4 152778500168290658 290979075908767662 284645858994360086 131945619561324426) (.w4 289290191615888162 283522080635035734 29172177281290070 24137357596624466)) (.seq (.w4 140105103816983514 132371937954434894 75507808064571474 60732476152415938) (.w4 141938458056132294 94085903755972422 145034403553677026 284082810114740002))) (.seq (.seq (.w4 76916097681264958 112247035667615638 291401185414158162 52706950760337286) (.w4 272398149857907786 140104970682172378 141800675387707262 50317893496407402)) (.seq (.w4 139263822881819114 102675958572453610 136452723884362374 141234495663050762) (.w4 135890924983750970 271280178461483082 283518730651634806 76917261617401930)))) (.seq (.seq (.seq (.w4 289290191815642966 253296454471196758 24700268885508785 52427714447216510) (.w4 138698283148054462 88878449100001134 260860059380420470 283520096390286182)) (.seq (.w4 94509420930371478 53129864330022758 141656699538179562 133638582848163554) (.w4 42435155210477610 268180238433980286 6408973953994710 211125582890082))) (.seq (.seq (.w4 134054079058478594 144612092399131894 284082810114740250 260720511511629718) (.w4 260896407708045230 154044896974014541 61152292032546914 76916797744940738)) (.seq (.w4 141519273577847827 284650445875126350 136306604808412702 100281870796397586) (.seq (.w4 291265125009792890 284087448681254810 271947728985984830 24845585049520870) (.w4 211117006849522 55663362470903822 140105503274113006 88884625448439630))))))) (.seq (.seq (.seq (.seq (.seq (.w4 129412447767695214 112246425748311858 138136905056589650 141520433098989658) (.w4 141379682729402446 144612058052759626 137293644117905430 140394331470372730)) (.seq (.w4 100141828179599390 260441824059658094 143064018582968446 155026528997412842) (.w4 78463531581118550 113790187179806398 60591807530207650 60454342724617930))) (.seq (.seq (.w4 154041491136251590 134760816101889926 140394331347423470 137293644131147806) (.w4 150562073838165882 50737477534423769 70392387404238 223280126211198830)) (.seq (.w4 137857594795825778 77196894185918294 151088159950049290 248757829416849610) (.w4 241298738284924862 152493378759626934 61152412306972538 284083261100852934)))) (.seq (.seq (.seq (.w4 137152734831775582 33573489903902114 238485319868944270 38918560697224986) (.w4 494129594172934 4011132234825750 59180816236478558 144471217302605718)) (.seq (.w4 211884959638556462 248757829361932078 241298738284924862 152493378759626934) (.w4 61011567485198202 138423989330579738 64712205800509246 234539937061340677))) (.seq (.seq (.w4 241720912030014894 258609384833620554 258323863916973934 140389860273227410) (.w4 64671270415304870 111963043767980030 220188127943135158 136308851164385202)) (.seq (.w4 86773313924698030 61011567485193178 138423989330579738 29169819321438014) (.seq (.w4 137860395040179794 64250728839188310 140108750380274690 241718635717271382) (.w4 139263367614110282 111963043705720854 75508920316135322 64670737824550474)))))) (.seq (.seq (.seq (.seq (.w4 141519428083190762 220188127854926750 136308851164385202 283520324020408546) (.w4 236834678049279838 171633496781163665 775763485988846 16396941770031954)) (.seq (.w4 144893657465684834 113789676179099674 141794825608562378 141515704357296242) (.w4 154041834733509534 137293644255531234 266916010518978426 138134822166627155))) (.seq (.seq (.w4 157562286340509518 144050057262730854 128706737455175558 141794825608562378) (.w4 154044772491401330 124911884768452490 208786037540458382 138419509680082862)) (.seq (.w4 283520311130919094 65378788040875426 71709119787079335 261142616654808866) (.w4 38779403725636558 140111327270731786 138985496053482322 248757829452111022)))) (.seq (.seq (.seq (.w4 136308851144724414 61152743008968570 284083261100852934 107314308536274782) (.w4 241298738221879214 1337008550746699 241861615067529678 199636185338546654)) (.seq (.w4 241157592699309850 137852574080110130 113086787542913174 130258728318998594) (.w4 131944670466215830 155591759575584558 170930174395094830 220188127943135158))) (.seq (.seq (.w4 136308851164385202 103380337550626734 75508920341301146 109143784144834122) (.w4 152071557065934522 64673065768787850 775668093001122 238906037572803290)) (.seq (.w4 218499505612854650 141796436358929586 113790419151296626 64670737824549850) (.seq (.w4 248757829277912694 152071557151657902 283519860161322890 236795009828196274) (.w4 3734986338180514 5445067407374 0 0))))))))
def a0 : List (Nat × Nat) := [(2059,20463297861372616075079434178283951269123755073546),(872,152334099125940578019901624),(1069,129206307414092),(459,7527127354521101631561),(212,4219246325456851761369015512424495),(1666,7626701055691597878648365547790383),(1449,1025080548854726601823820701841),(1682,7527127345725008609353),(758,4219246335433257082061428525441071),(1267,1309783180368398220989894320136)]
noncomputable def s1 := ReplayFast.carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s0,ReplayFast.get4 s0 0) p0).1 a0 = true := by
  simp only [s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : ReplayFast.Good4 f s0) : ReplayFast.Good4 f s1 := ReplayFast.splice4 h ok0

def p1 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 138984955033617225 35114216169603882 263957435207057874 133496897295683958) (.w4 153056693793394710 141517916284458886 150525463404419998 84939727951040290)) (.seq (.w4 61154366515644270 284083261100852934 236795009731333982 141379459395292790) (.w4 138669001215646410 133630943220931282 136309473847086838 141237661051064502))) (.seq (.seq (.w4 61011567461601518 154039025749789726 137293644255531234 130259771883063086) (.w4 241298738343907222 283240876265082971 228065454344048286 152634481349172414)) (.seq (.w4 141516760976396542 83389210345020318 113368541774024506 139263367651594390) (.w4 208788236655729378 140389619753619638 154039042930183330 137293644255531234)))) (.seq (.seq (.seq (.w4 152493378736949038 266916010518978426 52854204924727539 4011020566332834) (.w4 113368541695639646 139263367651594390 144471316147935970 141514961382215470)) (.seq (.w4 141377526661323678 141234229380586186 128707905846055150 152071557066458826) (.w4 64673065768787850 140107981560254071 171637448156974694 52848582623564006))) (.seq (.seq (.w4 4011132235481102 59180816092044446 153056693785661046 141514961382217606) (.w4 141377526661323678 141234229380586186 61154366702031086 284083261100852934)) (.seq (.w4 236795009731333982 157422037336038818 171633518357322886 50737477362847974) (.seq (.w4 3307453382983702 111963043697987594 59182087447709386 136308851144724414) (.w4 138140246600254094 141237661051063926 284083261100855534 141379459392409438)))))) (.seq (.seq (.seq (.seq (.w4 256958695774952138 139260657581232013 66081059145325558 110414669275404394) (.w4 13444637186525162 23018419964812458 130256761178623894 153194729832779578)) (.seq (.w4 155730779148849406 111960831802677038 152493378864353206 113793623188381562) (.w4 61011567485192290 154039060110577050 137293644255531234 110415815002398114))) (.seq (.seq (.w4 261142595217327906 153195842137431198 73682446935331070 122516087511385802) (.w4 248757829498244974 141377526661320986 152071015983946442 138423972151103406)) (.seq (.w4 64289993476345662 144045749410143441 138105806335447054 140107255651573750) (.w4 38777823271131646 352734973855190 53691353955237902 144468661786707454)))) (.seq (.seq (.seq (.w4 211884959638556462 122513845538589090 141519428083189394 220188127854926750) (.w4 136308851164385202 283520324020408546 266917316185231198 259456227848127987)) (.seq (.w4 136730865970257910 138980131676162466 150525463404420270 107315416639672098) (.w4 101124101133766458 141516219810516378 284083261100858270 153060670925901662))) (.seq (.seq (.w4 241298738221879214 77902405919546786 71543477574910 138141711181094902) (.w4 211884959638555450 171633324975787758 220188127766578674 248757829384605878)) (.seq (.w4 152071557151657902 141374996922441610 153095348628036298 5844735582605125) (.seq (.w4 249036151929114302 144893657376556574 61011567471299694 171633475299643118) (.w4 248757829312775666 153056294254743834 241298738284924862 141234710403682486))))))) (.seq (.seq (.seq (.seq (.seq (.w4 137293644255006958 143201271698530186 53550616493884214 144893915169227618) (.w4 220188127908794394 136308851164385202 283520324020408546 134483339642867550)) (.seq (.w4 216775588538551706 218500648018315422 109568393291041402 138698983162839938) (.w4 261145584514571474 100701888558862958 234121087613210078 171636644992192210))) (.seq (.seq (.w4 54255489334055142 352734973855198 70375187349518 3448190874746982) (.w4 144471427838312542 134760317795897358 150944373102024582 61153795366523082)) (.seq (.w4 60589969138452166 61574534573393590 141794825665842926 141515704357296242) (.w4 154041834733509534 137293644255531234 266916010518978426 26536878712850667)))) (.seq (.seq (.seq (.w4 139826893039927638 65521171487461206 107315416604543806 22733289944715110) (.w4 80294815199593062 248757829383036078 241298738284924862 152493378759626934)) (.seq (.w4 61011567429099386 138423989330579738 220222723798273854 138978306498435017) (.w4 131667241336114878 45535782291445834 40884272590160266 29626149684838418))) (.seq (.seq (.w4 16395975381943082 139266271060890286 220188084855048974 84937619104665326) (.w4 170927545911546058 211884989692184262 143908722697509578 136308683570876414)) (.seq (.w4 283519842980400990 152110186085687178 12459346024927033 131525674965605970) (.seq (.w4 141234731879438158 114632550492475706 136308851070539290 260720511603642206) (.w4 23124472463692002 277892323559539450 492763753546394 181340599494705154)))))) (.seq (.seq (.seq (.seq (.w4 78179883357376326 133637914089951054 142643833404067846 137295825956837278) (.w4 114632550492475638 138419479613478426 273249790200448246 139259807097622406)) (.seq (.w4 141238721906936606 137153323245310266 80998656190029218 181340255907813238) (.w4 101825958685773638 144333963204955982 212731008069734766 152774733545803418))) (.seq (.seq (.w4 61152528336490414 114351058347822266 99859688421789558 103937089988266782) (.w4 152071144878181574 138423989315899574 31041293184900514 138982588387369006)) (.seq (.w4 101826285180362302 209913977656640250 134197385016316086 273249790200448246) (.w4 140388700633366586 140531117455777658 133637221319020770 119838527659380590)))) (.seq (.seq (.seq (.w4 141511551172285110 255794536218558562 139260562957737758 156579108100180810) (.w4 212729062498439530 152774733545803418 199076675586428262 140389868861722806)) (.seq (.w4 141238026123150582 273246474484912442 211180841578372514 130117986451918614) (.w4 156579108053782454 209913977727029610 155167391053713214 199076675586428262))) (.seq (.seq (.w4 136308851081285530 202494206903390046 138703771995936957 144328963712421742) (.w4 150525149862238110 141234731879436126 139264385570640186 200307313831122554)) (.seq (.w4 133355747662169450 43981021443461110 775514330562566 142503095961845874) (.seq (.w4 150525149862238110 141234731879436126 266913287508922682 102816678917480531) (.w4 260334991016658586 0 0 0))))))))
def a1 : List (Nat × Nat) := [(1080,112157904175177),(1941,7526789537816381759519),(722,505137266479415196415345254431),(1438,6085228018966443609820489144729647),(624,3345514722955294796924256021348686335152971824),(2068,2274832558916220214508046731234177315430957073),(1849,517469807911522896151238083898435423494463221839570764758101895085354947014244771759913533504)]
noncomputable def s2 := ReplayFast.carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s1,ReplayFast.get4 s1 0) p1).1 a1 = true := by
  simp only [s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : ReplayFast.Good4 f s1) : ReplayFast.Good4 f s2 := ReplayFast.splice4 h ok1

def p2 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 290415756686072301 84235842935786758 138980763038849142 50600175879659602) (.w4 144471436474257270 206255271247154990 126877493695940974 128708017363553334)) (.seq (.w4 60591244792628938 132649242636127410 41730029210504986 3307333171085726) (.w4 3588816705094150 24703713564630466 209354820034822150 209913977727029202))) (.seq (.seq (.w4 152774733479219382 141375095722282926 266916985486515442 46662777600646595) (.w4 51303055914899618 144049206661677706 199076666995968262 44692706110934818)) (.seq (.w4 212448432817314 4011042084946018 212729062498442342 138419913460485786) (.w4 155167391053713214 152074812726513562 22490959294701142 22451948103470413)))) (.seq (.seq (.seq (.w4 132363816353730262 3307333133992230 280286514164207386 156856709187175586) (.w4 131525674843838270 120687058579560270 150524819134023370 132649367133687586)) (.seq (.w4 141238026123150582 273246474484912442 126144155026000714 102812517190404646) (.w4 135323422362636158 169667604454510314 157001320642843466 142500196677128546))) (.seq (.seq (.w4 152774557454766038 126878000550317998 251290992385269334 114632550492477262) (.w4 249600321580635674 136308851067524838 140390285477482334 30896892219465122)) (.seq (.w4 29208562925896490 144893653180154334 244988991285432346 169666410349268925) (.seq (.w4 6833243575877882 142505359405420366 209913977727029206 61152528334262078) (.w4 136308851125062842 141372170835791710 140531117455777010 137151785770619106)))))) (.seq (.seq (.seq (.seq (.w4 141760939582102978 284364302171315194 139259807051487226 88180349493252022) (.w4 101686913490946546 206258969077685214 137295825956837278 68473523417846006)) (.seq (.w4 199076675586426926 136308851081285530 266912742047944542 290694577262468547) (.w4 268320056896979106 276760384667844786 209351753689538398 152774557454766038))) (.seq (.seq (.w4 70442602639199658 74946743483173770 206252986165037154 137149956124117794) (.w4 68473072385725122 136310332810135242 150525149868396366 260720511600758622)) (.seq (.w4 152071144837287854 130118612536368546 20900180722651062 65658223893093834) (.w4 137854695833801410 103375875129677646 114632550499026842 150523384639067674)))) (.seq (.seq (.seq (.w4 138136905113866018 209179775548989306 21185310716268146 74944716281152106) (.w4 114491804495054926 112240343932536930 169100277896650618 137295825962995414)) (.seq (.w4 199076675586426778 136308851081285530 271942300149157726 221872656966681278) (.w4 141515777234771166 21744588346298222 142503095725785682 137295825956837278))) (.seq (.seq (.w4 120687131597672694 60589969187342026 152071144878181554 133634469420667062) (.w4 138661682591371066 237354472269225354 139264793522802614 13161242302677058)) (.seq (.w4 133635405724320930 155167391056076682 61152743052740506 114351058347822266) (.seq (.w4 199076688511174610 71995181852331926 283519885906745166 137294060733667046) (.w4 284505056937578678 290694577262465735 70165036154421410 146022387700666026))))))) (.seq (.seq (.seq (.seq (.seq (.w4 6267145526774826 223561515410851034 284083016267144626 109990700294017342) (.w4 123078431874549858 103936784888039098 260720511658298566 112240343969893154)) (.seq (.w4 136310552010755926 169104538577079990 150525149862238110 141234731879436126) (.w4 266913287508922682 76915015288263367 71990650687655738 283523850185673506))) (.seq (.seq (.w4 75509852435322702 140532457460795082 138419479613477090 55527249786539926) (.w4 24844489579628166 89869461257789510 134336885557235582 95215419983859534)) (.seq (.w4 212729139747822270 155167391053713050 123078431874550446 103937403363329722) (.w4 260720511658298566 283519482206030606 206257195258939398 150522933678247834)))) (.seq (.seq (.seq (.w4 240915541226622754 3312177847009857 1767767739532694 137152932311269970) (.w4 240876276741507366 140106375357861742 209353308467174850 209913977727029202)) (.seq (.w4 155167391053713214 114632550518294426 136308851070539290 260720511603642206) (.w4 218045734922031330 129414741352190094 141797175166439190 284227907123748118))) (.seq (.seq (.w4 138979543228153906 82404301378228086 240876023227685886 212731008187699086) (.w4 152774733545803418 126876935398428590 114632550548573502 136308851070539290)) (.seq (.w4 260720511603642206 211430244040642786 141657803439543310 10907299273445302) (.seq (.w4 70392520581190 3307453512617862 1627107590603742 169100140307226198) (.w4 209355666274190498 209913977727029202 155167391053713214 123078431874551142)))))) (.seq (.seq (.seq (.seq (.w4 140532457460532922 140389868861722806 268039187527700402 188910055470471870) (.w4 496904223000022 139822976272110802 137853639039328038 132789971478581078)) (.seq (.w4 246225095867174838 165443680193546038 156575247095368138 141234731874064286) (.w4 123078616582000954 260720511579391674 252138561474727662 209914248269336378))) (.seq (.seq (.w4 114632550492475198 150523384639067674 252174540295048994 112240494223362125) (.w4 252135460291415894 240877371851086814 283519954771316462 68472978017556302)) (.seq (.w4 199076675586426978 136308851081285530 286902111475306334 285349499077857206) (.w4 209913977727029070 155167391053713214 199076675586426778 136308851081285530)))) (.seq (.seq (.seq (.w4 285388587548741470 285350414893257409 68472978020960050 140532457460795082) (.w4 138419479613477090 286613069955768239 141238966645096450 140532788189008186)) (.seq (.w4 137293644131143906 56928865026543510 30196164874017522 168818935954870126) (.w4 133634297567580082 144893640327890826 212729491946410010 155167391053713050))) (.seq (.seq (.w4 199076675586426778 138137871483342626 209911898888150958 138419913406615450) (.w4 242672089554816830 144893640188953034 98735930562940954 39196161715412786)) (.seq (.w4 59321781468332054 131525674819981246 137293644131145550 140531117455773942) (.seq (.w4 132508629547684066 283911454997942038 30188683045309890 259880527668385806) (.w4 131525674903215994 8756492441422 0 0))))))))
def a2 : List (Nat × Nat) := [(1740,85405231439039755114234907675356012549),(997,112157904175168),(1200,14758300569914454450315),(2027,61661083518046700535504943),(1199,277689521352077662903814298247459047202844),(1274,505126991717050382103825834031),(482,1272637119401027310986872455178),(2038,7528753579906003119865782159943940302139943995626531207146671560538544837418782310406)]
noncomputable def s3 := ReplayFast.carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s2,ReplayFast.get4 s2 0) p2).1 a2 = true := by
  simp only [s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : ReplayFast.Good4 f s2) : ReplayFast.Good4 f s3 := ReplayFast.splice4 h ok2

def p3 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 155167391053717465 61154022952995894 152071144878181562 140389868861722806) (.w4 168788189523283686 141379562475553382 140389696998672550 145878450657759062)) (.seq (.w4 140532788233572406 137293644131143906 261279149295965163 141514265532499850) (.w4 141374885136110270 132509819411438518 131525674903215994 141234731879438158))) (.seq (.seq (.w4 114632550534680890 150523384639067674 138138129179545378 29173319719788462) (.w4 6826036647493634 179374135857585278 144890268877262678 209913977727029274)) (.seq (.w4 152774733479219382 152071144837287854 285388587542974358 8796971343086397) (.w4 144890273145487554 15803258202427418 201611384844781018 169770792025522962)))) (.seq (.seq (.seq (.w4 131944082009821222 56928757577123638 203019979647942826 88035531676910354) (.w4 132089531030769374 203156843044735102 138136943706705014 155312488055640070)) (.seq (.w4 212729066793408230 155167391053713050 103936784851863970 138980252009041094) (.w4 137295825964047190 199076675586426778 136308851081285530 286019961817730910))) (.seq (.seq (.w4 77906925162399398 141517031486459582 71571801083548654 203155593252638542) (.w4 139267258902315866 212731008046538670 152774733545803418 61152528336490414)) (.seq (.w4 152071144878181562 140389868861722806 170226309947432354 166425784521530726) (.seq (.w4 133355747522973462 136872221924721438 254813797795431490 145034403553546238) (.w4 209351800815558522 114632550541103058 199076666995969450 7671221889732338)))))) (.seq (.seq (.seq (.seq (.w4 16819317444510406 211662433878018 137854554098040930 267471611660278910) (.w4 212733421823000926 155167391053713050 209914123749887894 138419913406615450)) (.seq (.w4 141483338665889598 191197674120748958 30473907670421438 70882205696858) (.w4 283520079338864734 209913977727031014 155167391053713214 114632550541102242))) (.seq (.seq (.w4 150523384639067674 137152966761058082 228671379740499886 285635453584867441) (.w4 135886372449878882 262412977804480434 23011255935242094 209355666353098454)) (.seq (.w4 209913977727029202 155167391053713214 199076675586428262 136308851081285530) (.w4 285349443216805726 236621880794091382 22592685599821086 86773313907131022)))) (.seq (.seq (.seq (.w4 140532457460795082 138419479613477090 91130342502797206 166425801643594938) (.w4 27659239476367206 213992646101762822 6264138939569762 133918942406705166)) (.seq (.w4 70165036149968710 65656316867579562 138136943706705014 283520062025570658) (.w4 156715932926287754 142643833404068202 137295825956837278 75510397835612406))) (.seq (.seq (.w4 123077414017107658 92959260796323514 140532457461189514 138419479613477090) (.w4 266917354839805846 37930572162304595 88739077452271542 139543627182052538)) (.seq (.w4 284082887491786078 60589969226666350 115056068638739634 133493615968196122) (.seq (.w4 493768790967226 261283388669631922 282530613100216838 137152966718718562) (.w4 209913977727033262 152774733479219382 152071144837287854 37899443429773158))))))) (.seq (.seq (.seq (.seq (.seq (.w4 168535614186655458 136024318078028250 156997072762634802 114632550541103466) (.w4 199076666995968262 1763292506296098 267471611687928762 70989380525754)) (.seq (.w4 18233478478233694 21471089124245510 285349443216804434 150525149862238110) (.w4 141234731879436126 138701435617218874 192501845282721502 136871534633491529))) (.seq (.seq (.w4 141514252675128602 132927161321194902 142503095852799326 199076675586428262) (.w4 33565944784162594 3307333142781626 211662674136942 92957766304333922)) (.seq (.w4 212733421823004566 138419913460485786 155167391053713214 192501845245104026) (.w4 139545542701945465 30051544746102718 283523446365422434 142503095869706598)))) (.seq (.seq (.seq (.w4 199076666995969450 38914940005322530 21470913276477454 131525674841868882) (.w4 137293644131145550 140531117455773942 192467223499837666 59888119055228322)) (.seq (.w4 191196742112840954 30333256048512450 126881140290945890 199076675586428066) (.w4 18233478478237474 21471089124245510 285349443216804434 150525149862238110))) (.seq (.seq (.w4 141234731879436126 136871848268599610 122766249147047194 134053306046418314) (.w4 262127749160830018 15698103493136262 3588820985775186 33574337289067954)) (.seq (.w4 285349443172631138 212729500536086394 152774733545803418 60591244830379950) (.seq (.w4 152071144878181554 134619631839154358 122766983586451350 26392602081430922) (.w4 156719845620122390 114351058386751850 150523384639067674 92996579789573922)))))) (.seq (.seq (.seq (.seq (.w4 59747391164321713 137295714429240970 199076675586428066 136308851081285530) (.w4 141341497253105502 59181941494060342 113790449267974010 140532457460795082)) (.seq (.w4 138419479613477090 116886724463529878 280983566028702318 211116992955470) (.w4 131525674756015454 155167391053715278 140107981566578198 141517418040991662))) (.seq (.seq (.w4 13726082056918326 61153911349514162 206259441581755578 150522933678247834) (.w4 266912931024670498 259875339347854683 120691048600765038 140532457460795082)) (.seq (.w4 138419479613477090 52706671519567766 21885850052133970 141371225857137642) (.w4 206257195392505146 114632550534680382 150523384639067674 140389752899571490)))) (.seq (.seq (.seq (.w4 133073125789865310 38598728408959570 137853540454696486 169240882068524806) (.w4 250165135525877082 223141098226126770 144188393690828734 206255571776642938)) (.seq (.w4 155167391053713214 61154022952996002 114773296608119994 150523384639067674) (.w4 140389752899571490 266914477215780658 20767401806957139 54680661062523430))) (.seq (.seq (.w4 492604877768246 211387561738338 135323302206182178 192322942659399542) (.w4 141378441467333738 144189725141047494 283520092095320074 212731008069603682)) (.seq (.w4 152774733545803418 120685868890263470 108582470573952266 140532457460926162) (.seq (.w4 138419479613477090 192462838337965974 250204215507095478 166424547551940913) (.w4 137152773441918690 3449247696356418 75338094 0))))))))
def a3 : List (Nat × Nat) := [(1274,34759015660898586330374149),(1442,1318475478874021721791446063841285),(625,71454118234990015358200327617719181451),(2027,112157904175163),(1367,918805250604687436),(1357,918805250202017868),(155,76473450340066374306897961),(660,61659976578272847725035561),(1777,61661452380876080864133180),(574,19542186413040543054889782410781034141155228780560017267759835599926041380258565712152625244274309299335629897733)]
noncomputable def s4 := ReplayFast.carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s3,ReplayFast.get4 s3 0) p3).1 a3 = true := by
  simp only [s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : ReplayFast.Good4 f s3) : ReplayFast.Good4 f s4 := ReplayFast.splice4 h ok3

def p4 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 156856713354873081 209913977727029210 120687131597672694 60591244761565390) (.w4 141656459010706610 13727735664547166 250165212909211570 61153911258025830)) (.seq (.w4 206259441581755578 150522933678247834 266912931024670498 121388963705684359) (.w4 116891248089270907 13725983428120342 492587667358222 24559454097702914))) (.seq (.seq (.w4 250165212819038002 283520079162314598 131525674857206118 141234731879438158) (.w4 114632550541103418 199076666995969450 136308851081285530 141656459151085406)) (.seq (.w4 266914477215782238 135882579859901011 267475782284285666 280983157858566670) (.w4 156856713363917434 131525674844098514 141234731879438158 114632550541103418)))) (.seq (.seq (.seq (.w4 199076666995969450 136308851081285530 192462838337965918 37226206161735606) (.w4 37409133066652242 15834447290368429 139260185091938855 82404537603134826)) (.seq (.w4 159669586173299962 493343827626710 136586872891841062 131525674844100414) (.w4 96198808623845622 199076675586428438 140106375387483614 140532676592869294))) (.seq (.seq (.w4 136308851067523298 192462838337965918 37229169689169846 266912930982331422) (.w4 128004467378521119 141375057027204038 141799829243890974 136729306888340510)) (.seq (.w4 61154366547365222 124908805330635962 140532676663119758 136308851067523298) (.seq (.w4 141656459149381470 92998125980685662 139544602104110029 283516638836100942) (.w4 61154310731273958 152071144878181562 140108393885012150 192462838337970094)))))) (.seq (.seq (.seq (.seq (.w4 140388481491079102 89863637330068511 81983154170699138 33007268233416558) (.w4 191055459118550762 145034158785105850 114632550546868910 199076688511175186)) (.seq (.w4 72277352598409110 206257195394207630 150522933678247834 288834385047654178) (.w4 116886802937775510 89865101954978234 95211661893110582 133351272126290898))) (.seq (.seq (.w4 152774557454766106 126877781506985902 140389155867003410 285349533347679710) (.w4 191196192352573262 199076675586428066 152071144884871034 138419479613476670)) (.seq (.w4 9082826221526434 110831530269933578 189081771257827078 276765143758737278) (.w4 144611924686740190 212729071026245658 141234731947069082 140389228902814010)))) (.seq (.seq (.seq (.w4 136594440625524190 61153911349514162 206259441581755578 150522933678247834) (.w4 116886725488217890 17386252204219810 18508493864899978 24981662245257226)) (.seq (.w4 144471290285982374 142641793237585934 209913977727029210 152774733479219382) (.w4 152071144837287854 266912888211836822 276761239532110715 135322477360779086))) (.seq (.seq (.w4 94368632850681702 31317069867584890 116886725537238966 131525674857206118) (.w4 155167391053715278 123078431874551318 140391719972177594 206259497361411550)) (.seq (.w4 150522933678247834 136594384789376802 89723057707785634 281130840433823622) (.seq (.w4 276765809211278410 141234731874064286 114632550518296890 283519482206033434) (.w4 209918672058648582 137294060733667046 192462739553194166 181524321135952762))))))) (.seq (.seq (.seq (.seq (.seq (.w4 20762436807102325 156856709187178198 199076675586428262 136308851081285530) (.w4 156609958887755614 82440065519913617 95354087294437405 211745084307245714)) (.seq (.w4 263813596595683534 138138111912379126 91272365133859630 110838415050870646) (.w4 276765809240641358 144045775052804450 152774557454766086 96196321850757038))) (.seq (.seq (.w4 124908805270605334 209918672058648582 191196192352572766 199076675586428066) (.w4 152071144884871034 138419479613476670 266912716262019002 127863094233435563)) (.seq (.w4 139266365558562830 276769039103233534 123079088968375006 131525674838462158) (.w4 96198808623845622 128708073195114006 140106375239765910 141374975514189742)))) (.seq (.seq (.seq (.w4 114632550534681914 140532676661417498 136308851067523298 280247280958771038) (.w4 206114202910000290 12604820759974582 101124135382090998 81982574205405478)) (.seq (.w4 142503095838248814 141234731874064286 140389327658488122 285349533347679710) (.w4 191196192352573262 199076675586428066 152071144884871034 138419479613476670))) (.seq (.seq (.w4 288731771822251426 191196192352575406 199076675586428066 21611650642679526) (.w4 123078874331025302 209913977727033210 152774733479219382 152071144837287854)) (.seq (.w4 145876684355640738 95211820947278394 138136930859292254 82406049504239630) (.seq (.w4 96198817226756414 61154366549067874 114491804464254138 140106375239767578) (.w4 140532676592869294 136308851067523298 123078870024523614 13308459865448314)))))) (.seq (.seq (.seq (.seq (.w4 98026647917629294 123078874331024786 283519838735634354 209913977727031014) (.w4 155167391053713214 199076675586428066 136308851081285530 285349533411118942)) (.seq (.w4 288450288319045026 212728783151374098 138419913460485786 155167391053713214) (.w4 141797303889498010 287984767621731642 179937128856097542 137152996822948694))) (.seq (.seq (.w4 38781770391295982 492591950136874 280986602445144770 22311133275163354) (.w4 212733365995638798 152774733545803418 113788348981383086 140532457460795082)) (.seq (.w4 138419479613477090 285349533411118834 134339767480292702 135883536663813538) (.w4 353357748572394 280983157881241614 144471432120175310 150525149862238110)))) (.seq (.seq (.seq (.w4 141234731879436126 140108810500772154 191196205289512878 179976208869166826) (.w4 137154762011774821 492592195765326 139549794629780162 134339806133686002)) (.seq (.w4 168681810575433402 146865403979435726 114632550541102346 246224554594211354) (.w4 209913977727033210 152774733479219382 152071144837287854 34274853838101922))) (.seq (.seq (.w4 18508162998804278 70383776891358 24559454097842178 142782530725416958) (.w4 281025725536734926 9927269314397325 17809075648004374 287042686958378846)) (.seq (.w4 17100165367797498 38773455070626006 144046062776419478 140390002011475978) (.seq (.w4 276764370529097054 133353917977005782 117449916008961018 199076675586428262) (.w4 283523184468889378 150525149862238110 1244594638686 0))))))))
def a4 : List (Nat × Nat) := [(670,1247920940187292678527592603817),(1673,87400148464811094132080387528669298696),(1367,112158844018764),(2052,20462405725383615850147867054825984015410124808197),(585,8965456469798874415280269753933882),(648,330781302989620587844844857085486101998016527084240924),(1358,139101912064076),(158,918797553486102573),(1749,918838235550851148),(1278,918838235550548012),(991,918838239912943692),(1996,3445677490639920511581884661871041422307704837),(289,392122170384763546173405804870170460658656903937892358)]
noncomputable def s5 := ReplayFast.carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s4,ReplayFast.get4 s4 0) p4).1 a4 = true := by
  simp only [s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : ReplayFast.Good4 f s4) : ReplayFast.Good4 f s5 := ReplayFast.splice4 h ok4

def p5 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 155167391053710469 97464917748158362 266917354842558334 43707251635553415) (.w4 133212501793771270 108582328975167562 134338259921602258 168681810575433402)) (.seq (.w4 146865403979435726 114632550541102346 246224554594211354 209913977727033210) (.w4 152774733479219382 152071144837287854 140108428208574286 137116473617358766))) (.seq (.seq (.w4 100705449086754370 15695204305014510 139543966373838858 168681810575433402) (.w4 246224554634841806 142503095860399850 141234731874064286 117449117056569658)) (.seq (.w4 140391719972439754 140106375387483614 140532676592869294 136308851067523298) (.w4 266914481558196062 272538161247198039 281127400167507026 209351117863590986)))) (.seq (.seq (.seq (.w4 141793992507330514 82406049321524922 206254601035520854 140388580510338958) (.w4 137295825956837278 259876507581092086 146865403936051898 114632550541102346)) (.seq (.w4 150523384639067674 22311210622848802 279681255808769914 7248266422982542) (.w4 34269580562599766 285072439187145234 22309797573755386 133349743046106810))) (.seq (.seq (.w4 212729071026114558 155167391053713050 141798893016516506 246222750710699322) (.w4 140110464048629766 114632550518300590 140532788193465882 137293644131143906)) (.seq (.w4 138662584534507386 63543459347371190 254806410353508366 212729062498443062) (.seq (.w4 155167391053713050 139265618226121070 89865153490127142 124907022822476290) (.w4 145033492982729234 246221208817179602 199076675586427566 285349533347684218)))))) (.seq (.seq (.seq (.seq (.w4 152071144888276710 137293644117905590 281268188173278626 82406049432928870) (.w4 81982492596308474 115056068648308190 31881282626064410 114632550518299478)) (.seq (.w4 140106375387485722 140532788258611118 138419479613477090 135885624050552638) (.w4 146864360266604530 152774557454766442 117448026189795246 140389134351796486))) (.seq (.seq (.w4 139826798651970874 82409446705272686 284082131477793006 81982492606533462) (.w4 72272512083627886 246224425810335566 199076675586427566 136308851081285530)) (.seq (.w4 283524378468487006 4298687886368162 138704493516230470 209349421342329370) (.w4 140389134351796190 195418269708128118 89863036210581822 115056068648307202)))) (.seq (.seq (.seq (.w4 101124101127082010 31881282469038738 246226530219527646 199076675586427566) (.w4 283524378468486946 131525674973077178 137293644131145550 140531117455773942)) (.seq (.w4 245485580896506082 80435690183788898 192459492559357718 90145103890161338) (.w4 138980771802712722 191196205339575178 285349533396699142 84938009917067158))) (.seq (.seq (.w4 152777035509730186 141234083318271174 155169487047562778 283520263900958618) (.w4 136308683564846910 186551768265498018 137007955733840318 2042229299814378)) (.seq (.w4 101122967150858098 134197573990158346 164737457709223662 74549930691030) (.seq (.w4 50040129295163242 144752610882425286 117168264815644694 146582472950222754) (.w4 41878255940505438 88596914074488690 243233755198066594 37929794769848138))))))) (.seq (.seq (.seq (.seq (.seq (.w4 52003689635319578 41878226796486710 139686065455832498 141091138218561302) (.w4 143485440774704386 38745418723430470 186555063464822266 243268929854443378)) (.seq (.w4 164737419989549806 59184260774432498 117027518791356330 164772638728851438) (.w4 173888960141791029 54959911230446326 55240806413701354 39903680006393018))) (.seq (.seq (.w4 140671786238153346 140812162859340362 147707565402819842 144330690341441302) (.w4 147145203886264334 143486089363001286 189613609648590918 195132594224825290)) (.seq (.w4 65939810536849498 15133525655095738 2463015582373046 39758351197865038) (.w4 143908374805546098 142360309668188166 138556862725165010 274794976542429166)))) (.seq (.seq (.seq (.w4 153619106784121423 266772038837016746 164878170493747438 201608455799247442) (.w4 34129620591253390 144189952852952118 142219340246224906 192603605896335310)) (.seq (.w4 143486166618017626 166387676347306054 137432015053589934 124063938009042446) (.w4 141097507698052178 58478232501162406 47922392669029078 139123149816926114))) (.seq (.seq (.w4 15697923081306542 44263389685155294 7670474471965902 211129855180978) (.w4 3448190874615822 143908469415550386 81983944343883470 51725405818782446)) (.seq (.w4 25790925480333382 14144592197517314 87613332108022966 138556862615981878) (.seq (.w4 78886143299095066 89724411734985046 133353243560185874 81983811127021550) (.w4 71155881577166 186547972473684698 144752769553073094 254208126783787034)))))) (.seq (.seq (.seq (.seq (.w4 201614820940777598 138001179790346034 142219567879491578 138280460104699854) (.w4 4718792657801198 633514133094402 2047287444603334 152912816563749838)) (.seq (.w4 16818750518268442 143904556437275038 134197531050840070 133916099025768306) (.w4 2047287444610466 39763316322403734 143904526388101698 143486205282291718))) (.seq (.seq (.w4 103937582656495010 159669753677155874 58480732264402374 242280743728123698) (.w4 33042220776361714 274231190167166009 264518302005007970 4717482562228050)) (.seq (.w4 38492894918672402 142078654304551850 192603605896204234 146582339822227290) (.seq (.w4 96019159798714350 92397079621996050 158967204426352634 33007044892623822) (.w4 132928020319242846 142356457100738990 33992190224175066 146582472970276722))))) (.seq (.seq (.seq (.w4 70025269350400455 137995299973564542 136305307623559590 143486089363001290) (.w4 274229286382440518 64812682213001158 142219391787403258 146582472970016098)) (.seq (.w4 92822633571321943 96055210612426982 133915815510477490 20482280476543559) (.w4 211121280713122 260575522020066910 160090677609830146 144893661770223622))) (.seq (.seq (.w4 254285602625097670 80152832340331073 96337742151616194 279157112869850846) (.w4 95494425332354502 100701394593455058 90986788377402426 140952788654164054)) (.seq (.w4 15977795910566674 138278651873660834 81983682278002718 33992190177249998) (.seq (.w4 143484276836470642 212303657618870342 10344534166013206 8374926383058694) (.w4 71850690690879314 30771182 0 0))))))))
def a5 : List (Nat × Nat) := [(983,13691150412),(2042,190831924670365048369960558170238095728280184249647109),(975,39880896793751272705497972180062429189),(1728,177361812041827699740526695879811600431452119791443973),(1170,2642892867479863023218603681808468827080753157),(367,2230315468516805536430013545297425384259977221),(645,39097254164671894392792307019312233529575584563205),(241,60453006113523983442059269),(533,279062615291672915776871808081209984270341),(657,17357428467914920445130802198491569601194428121222),(656,73610990209825047041429451770699202694),(113,1256786290058015753400183541700837993095729913165227753477),(234,2903933338274122876022355847232524446558421476320738273247133446009053641450145343671431971569669)]
noncomputable def s6 := ReplayFast.carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s5,ReplayFast.get4 s5 0) p5).1 a5 = true := by
  simp only [s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : ReplayFast.Good4 f s5) : ReplayFast.Good4 f s6 := ReplayFast.splice4 h ok5

def p6 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 144049211059012521 142500815224901702 9218458092244950 493932012699970) (.w4 117733288140185010 197529611270032294 147004779942711702 137397750912192598)) (.seq (.w4 134055303197300322 205127666060298814 104501126390811658 61155736639441126) (.w4 96195922331502274 95634050447379114 142641788931739426 64110356333401442))) (.seq (.seq (.w4 133914690216333030 137016107499716786 3274593795510342 214137700085728850) (.w4 100561821083697194 33005387128441646 137016107499718238 144330539915215302)) (.seq (.w4 138558615071166194 143486093615106242 170541853571451215 93383624978142537) (.w4 197533687289679586 104500417793560478 96055210612426498 142360309624933042)))) (.seq (.seq (.seq (.w4 146582322642358302 100420284727234542 166149462393331106 14567813970597194) (.w4 70392366826518 170369212917155114 44684253488283750 42017860658331694)) (.seq (.w4 135325874785814182 279157019539079406 132365787561004874 144330690332134182) (.w4 142641793235095494 9222602726379362 494030801928514 138419793133510066))) (.seq (.seq (.w4 222122006778286062 34132970713843366 137720151551836398 144048858814941178) (.w4 142641793231425606 9647099074678766 267902362635144274 59885362647204770)) (.seq (.w4 189652035554051730 144049206672556078 142219340248191046 26111182941786062) (.seq (.w4 267471611687928754 189680227809297134 85644055352512701 86908901664035386) (.w4 65656956837758674 170368517251074866 15699031182872258 3588808100872606)))))) (.seq (.seq (.seq (.seq (.w4 51721832540078174 38915266390986626 137016107499716870 133492185698733986) (.w4 144328701766601038 142078564113256226 133775456023809882 81983682347206430)) (.seq (.w4 139086381842500302 252979825329507110 54958966533981354 493932028298774) (.w4 144612165311733170 97322475075866646 143486166624437906 137962113903562822))) (.seq (.seq (.w4 60596385830083130 235385044943962114 71425544763934150 54958966436076278) (.w4 44263638800729622 142219653786570750 141091138186315550 146582472972371350)) (.seq (.w4 92401408008097630 158967204426352634 93383427397059534 184441162282768382) (.w4 20478908877833670 235383464320369130 133353179135018390 134197625534353350)))) (.seq (.seq (.seq (.w4 59184200605436186 139123235765686186 266913025513951302 114634453157845539) (.w4 65096175893549902 87616269965005130 117168986442893782 148412189147860210)) (.seq (.w4 90848606464708374 192603322432818978 64110399287922522 90884203151691614) (.w4 150808055060171953 147145517428967226 62703857657743695 64110399393433274))) (.seq (.seq (.w4 33990841698652747 140672146930863986 138280460098799950 138419793134946078) (.w4 89723212290035694 253823141922151170 260157492943327654 289154023949538966)) (.seq (.w4 32025189606038550 44263638798370330 83813355715362830 116605237628831378) (.seq (.w4 148130735674559742 84239485072903958 81982557021475494 144893657474863094) (.w4 142500776566657094 90885457265496046 141091138138342933 135885616381497250))))))) (.seq (.seq (.seq (.seq (.seq (.w4 83848832031068174 133351340828330333 69040111329249483 267898660377921694) (.w4 52989487633601774 48625281129716714 4011127940513802 142360129272880990)) (.seq (.w4 29625432604217306 138560354649702414 108545565070397510 177968461891569362) (.w4 58199244399643558 37510846479666266 147004466291344222 64110356333401442))) (.seq (.seq (.w4 138419793139535778 184155585483933303 39758351197864038 142782530723447922) (.w4 136594452471975918 214137609754707630 7674589245673146 136869047872454978)) (.seq (.w4 217512998936289211 267898660321430338 192603412708263534 137997284319236126) (.w4 40996943663927366 234265699106751766 132509819230031622 183170307116310458)))) (.seq (.seq (.seq (.w4 48625281308362094 353078562325882 3588808100741142 1759319539384434) (.w4 177967220632919902 27796498108976962 58196121840452402 144330694636539898)) (.seq (.w4 134619833710612490 142360309668187854 64110283323019218 38914819629449358) (.w4 267471611703527758 33992374814052150 138419793139535714 247913206857369207))) (.seq (.seq (.w4 60595664250407882 127019442341086930 130396678295197070 165019010987921226) (.w4 30470591925653314 281123981271568106 138557081689719862 140810535094259570)) (.seq (.w4 134619567421853686 38915872016635234 83810623908283598 137016107499718190) (.seq (.w4 138419698653138826 194431445179467383 247915122466690542 63123952660319234) (.w4 61433771296885950 176699792956001802 222303038475538010 284786424536432686)))))) (.seq (.seq (.seq (.seq (.w4 206959143135026814 40463241268761062 3307436203114502 144471436419862522) (.w4 147004466398040086 142219567876739158 29066386725475682 111256560133148538)) (.seq (.w4 30333131394453418 143486093615107954 229057294313033758 140674912927030718) (.w4 143486089363001122 229089602180157510 85077686582317981 30051708008466634))) (.seq (.seq (.w4 30473972037258498 81699037683975978 143486093615107954 85358749255108987) (.w4 15699031297564094 211116983521766 3307436206391298 493485513187166)) (.seq (.w4 144330690341445042 141092907768811214 30333131426169698 266912870899847238) (.seq (.w4 118437393316878527 140675295340600346 107174880959465882 105344593669981882) (.w4 247353585478996154 138562858494134714 134338152564723490 111256560133148538))))) (.seq (.seq (.seq (.w4 137713601626574762 139121500602958686 222897376030822470 123781204550947769) (.w4 247352185344036134 133352930022070462 276764701238302050 30333131394453418)) (.seq (.w4 138419793033891706 196404985828708334 146440657418264038 73256102770312890) (.w4 286616106317187186 137715027754682590 30470591925788390 142219718203346666))) (.seq (.seq (.w4 146582472970016098 59892247477290782 286297674280148414 8945156428075746) (.w4 38632442701226078 142216256594576454 286367432197345054 287034397447620149)) (.seq (.w4 170120817896919778 144045332595677937 266913072764620810 84657518483898839) (.seq (.w4 64956439140178970 98728381150988730 252555980634266486 55107318924648246) (.w4 70469698782278 286334665710174678 253155897370546202 0))))))))
def a6 : List (Nat × Nat) := [(1211,7991781952979370420216944401670154),(1170,181107275652850725387148210635506196618402844864790667),(645,582594486544592629386786867777414858276869),(595,940906066275645431885137977403),(562,129363770377216413790453900),(1264,3646400533638703555895148725769261216388227077),(413,16991974992360876701956591118162835336821846835205),(1627,23112626341948919743441753986507732735649114103813),(1583,15804359905453170328002896851294459532261026168837),(567,176616628794102140596624727011741527083333898285219845),(2034,1282446672663851042261115916743559507926679557),(1208,495223168433321066212675256325),(117,10425579470649146816149456517562378),(1798,3111676221520362890201622000185269090741835830021747006936614658811569070569999794181)]
noncomputable def s7 := ReplayFast.carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s6,ReplayFast.get4 s6 0) p6).1 a6 = true := by
  simp only [s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : ReplayFast.Good4 f s6) : ReplayFast.Good4 f s7 := ReplayFast.splice4 h ok6

def p7 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 143486342715481113 138417289164164790 253160003288109042 89721997899270813) (.w4 90850152704706918 38496666161716234 81988033155236538 143626831103463306)) (.seq (.w4 61434852535144430 90848786854251166 146582365543407290 95670686562455390) (.w4 165019650894529833 52566897197650594 492591947253090 27233466376585930))) (.seq (.seq (.w4 139405445075895050 37795723072309918 145034386373414902 143626831103463406) (.w4 276762098485628658 247914378446603422 64952934355240694 267476559581612566)) (.seq (.w4 38913921973158590 192603412625163338 143626831103463258 252520844710711278) (.w4 252590434996129518 274796523882224185 52006713411176242 267473132341628726)))) (.seq (.seq (.seq (.w4 139120693059847638 38916520428109838 39336130378007626 139965934054345434) (.w4 144471432029477914 142219391793827854 143486342715479394 143626831027048142)) (.seq (.w4 253160003288108830 143486140789752925 39375695510442054 33711548498641709) (.w4 98728548649599930 29344949737037622 211116970017470 152912498758583402))) (.seq (.seq (.w4 144330690341444634 143486205282816022 132508728429580358 164987246352731854) (.w4 188800760312823962 41589291471798418 242280494720286738 186133787536987802)) (.seq (.w4 179237551702871730 106611948175168090 60589346368719258 247348719286291378) (.seq (.w4 55103689603877066 24559866431604026 143908469167816706 142219567879491610) (.w4 134619627554149730 64532208015838990 22733332889142950 21607450098206994)))))) (.seq (.seq (.seq (.seq (.w4 146585818642190134 179268754645520222 273982619094553409 148416003188525085) (.w4 73400340572213362 60590072224352146 139965611956313706 137010438202921958)) (.seq (.w4 22729806726106978 136311982095270502 146582314064352610 64532208015839214) (.w4 234793040654962526 256783869071529062 73397170853187706 146580677609457554))) (.seq (.seq (.w4 64532208015839314 100845503733472839 154605184127797646 164036249408179274) (.w4 112523111764267290 60449390595345454 147004702740121274 170648278498349142)) (.seq (.w4 146582314106818338 81561753354833758 119564091122223546 125048464780102730) (.seq (.w4 116045191152470362 61433779909233598 95915538308859578 147006184376832010) (.w4 143486342715478102 117026204482342606 154005646415040350 60870808477965130))))) (.seq (.seq (.seq (.w4 78885945724962490 154009498949587878 60870808465773418 84233970282464954) (.w4 192603434047966198 133353149072346970 179268758935637246 117590305479135685)) (.seq (.w4 196824721222209306 150804034949024402 154039369393836378 109708361941586806) (.w4 144752915691538102 147006184376832022 138419793134686294 97746281047724018))) (.seq (.seq (.w4 100700586237988166 184550191095028230 16818750633084314 282530561563492354) (.w4 110693257080311818 170930960369519522 160089943313289118 139120044557409710)) (.seq (.w4 87754104053503670 84233953193429466 60590072233659326 267471611705106118) (.seq (.w4 192603412601443302 146582314064482386 117027316942966766 143626831027052218) (.w4 208366551536208602 89159163920978794 161498125524733750 138280460098802226))))))) (.seq (.seq (.seq (.seq (.seq (.w4 138419810319405126 206963093598736370 41730024692188306 35817791917326338) (.w4 21187204930798546 138278922508111870 146582472972242802 56617868568629086)) (.seq (.w4 44546552801464114 139688483482567842 34411400415481746 142219653786701550) (.w4 160090432751603546 146582472972242802 282777884164689758 142216505588647154))) (.seq (.seq (.w4 138419793139535774 56476482555547634 21468447979671346 182333591850781678) (.w4 203581005383926770 144893661784769946 140667173407231694 143626831103463282)) (.seq (.w4 212306728688127982 43284687050839278 108864641283063986 267475722001252366) (.w4 21465922381094586 107457038942669886 136308649325697478 192603631666270158)))) (.seq (.seq (.seq (.w4 138418891199680582 141057612807606258 253824237159781618 143486218166537970) (.w4 253859627763961926 120267182536202641 140247623834078058 14148380428540974)) (.seq (.w4 19914971056771342 282530608805118530 136168010501128794 146582339698887934) (.w4 41733044150275934 227225251326106671 93522928137341434 130120309968013954))) (.seq (.seq (.w4 136308683566549774 138419793134687586 148833989320708082 26671577292245635) (.w4 129554846314106610 136023218459447206 14566950686097982 492682177216514)) (.seq (.w4 21462881687641950 253824121223056002 1762790002069510 143626831103463282) (.seq (.w4 197497627830456302 72136022392771958 122659748987899974 229335407548500842) (.w4 89020432208693890 12456631502184222 134482729758163918 234401750785793070)))))) (.seq (.seq (.seq (.seq (.w4 120548017657941806 128848355414969658 109426874086264346 90567513758174222) (.w4 61433771477108838 161500513601523614 81562376150522354 136308322735163706)) (.seq (.w4 192603601601236938 143486342715478102 138418891189587686 282674708256493554) (.w4 497634241744754 279158402356285142 263530996521439146 137720022702823018))) (.seq (.seq (.w4 264097936455176346 86627108889632154 96338150222401050 140668994421065830) (.w4 142361185926844910 83109582262177746 136310135353184046 143626831103463258)) (.seq (.w4 32022968100818926 130115774517419454 137719558836916138 96337716572917926) (.seq (.w4 105064123729512146 138279072824365242 117027316952404038 149995150909181790) (.w4 233698063362362381 234400823171027110 146582314054391138 113544347583582046))))) (.seq (.seq (.seq (.w4 150662687586982673 128847028219875822 245770766613417542 25408071022742134) (.w4 19914971073151266 20342410498347546 24980906574152158 492682146808130)) (.seq (.w4 21466695618598086 139120044485312554 100983410780606290 134477743265352506) (.w4 145034394963611654 192603605896204230 133353149072346970 143626831075938022))) (.seq (.seq (.w4 259734497595984186 192606406159699198 138419793134685986 113540585192099826) (.w4 276768729959567177 141093844017811158 115901361322527954 139119061005176330)) (.seq (.w4 140668968651524754 225818705491856654 144472033447318390 117027316942966866) (.seq (.w4 136310135353182522 143626831103463258 161469118344531950 113509360758492690) (.w4 263289146974215382 0 0 0))))))))
def a7 : List (Nat × Nat) := [(679,2118826716610095692262431604137244513905541125),(279,5753848182308565407583339626456741829016944645),(1946,89395491567271615929399633976556109963),(1798,3509245616618490084454598384779269),(1937,735043977830147882222789104134973499252878),(1437,304924075015412391020368510663700647927813),(849,8985704198040290957232808697683973),(1746,328071417730926546324539849808131612885130),(1273,4888526232227138097052244536066053),(1899,4928811817102832303496558933811973513108668554),(1969,4888523756347059602852888403378181),(1480,72846414487206513401266181),(1446,4178607219873553204803198548844549),(252,609828208689829794611503693861286154739717),(1295,5152242105384385898855914996350981),(672,25613652666697494608030896005189635994820446350462550561783813),(189,792318198727647836831958302752),(1876,25613431991826783326116105640434189289784622588878213373640842),(590,72844680493281728189587461),(1845,695579532199965500251006717865673088057482),(143,5172611193763219259479770475405317),(1870,12806820216837610019110857213152754494063770035181118816395269)]
noncomputable def s8 := ReplayFast.carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s7,ReplayFast.get4 s7 0) p7).1 a7 = true := by
  simp only [s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : ReplayFast.Good4 f s7) : ReplayFast.Good4 f s8 := ReplayFast.splice4 h ok7

def p8 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 234400823142980921 146582314054391138 20200208431910750 121248518132636987) (.w4 139123708259799650 267475674710744406 24989079653780462 141094295166980834)) (.seq (.w4 97885893212049298 20203863440427714 138280460098801690 117027377081946182) (.w4 20233550263029598 257344078771199057 288300747043832790 274932450904048326))) (.seq (.seq (.w4 140249213002256202 96900747973036762 144471432124894954 142219567887618070) (.w4 146582472973946830 160092988389265246 153338945195580834 144756287159472406)) (.seq (.w4 131945744120090646 48907949125243334 3448074958603642 39760073622097050) (.w4 57914453825617922 144471436419993594 143486205282684942 149995146629550066)))) (.seq (.seq (.seq (.w4 252694175377855877 41730024806221126 142641793235095498 61826654501405914) (.w4 234965937759259530 133632814876430670 117027291109072582 277220203999858526)) (.seq (.w4 149963505699200445 149995863873622014 95211185157642701 125048464828341154) (.w4 110694804220874942 106331873432766454 112523111764265010 60589363547670198))) (.seq (.seq (.w4 277185066817882486 147004509272739142 234963773112389718 138419698653138778) (.w4 263253631823843314 119422138081051198 156293582973900366 127018828231939286)) (.seq (.w4 60450241017222006 85218398239786714 147145530247678322 203581004414684414) (.seq (.w4 146582472923875774 119455012856860510 206643949604377253 136869065209744910) (.w4 34412044723359634 138561621679342578 139125219911075226 142219391793827858)))))) (.seq (.seq (.seq (.seq (.w4 141093427456316770 143486162239554722 160093276147224646 233698196676188451) (.w4 125893662798813971 61435631079593174 147145530284776210 61153975703473787)) (.seq (.w4 163895696580611350 147006184376832010 143626831103463258 282954439591563246) (.w4 91130437866426094 144753620096847714 133353243558744086 143626831075938022))) (.seq (.seq (.w4 86031191997485510 208082225626548634 136871487525292390 127021310696822358) (.w4 130400724049267378 154323425735282130 133497537289851178 147145452900915490)) (.seq (.w4 148552711887851214 141095463279726710 134200365743803714 138277118506114362) (.seq (.w4 136310135268511814 175260267036872542 61433762749423018 130540873188183562) (.w4 148552931033030078 147004655372932686 263253498577882910 234961853286124866))))) (.seq (.seq (.seq (.w4 138419698653138778 134197355002007538 200911154985473615 133349386655829686) (.w4 140670691003272934 136310135263664662 143626831103463406 68753744245326399)) (.seq (.w4 196122541351573478 54680691135680262 49611659055400470 170081269710134718) (.w4 140249212874064578 97885893212049934 107740017101966018 137014303696029478))) (.seq (.seq (.w4 117025757964468798 144612178203315998 192603412625166358 143626831103463258) (.w4 105590838014709742 60590720863112106 147002391857268418 61153911352623679)) (.seq (.w4 154042551918334882 146582691903378282 128112284986314834 174872357432005010) (.seq (.w4 60872895819877270 233699527993132754 147145517466587698 37758817462193966) (.w4 135179661135905130 140949430211511786 215543593209892454 38774503089833494))))))) (.seq (.seq (.seq (.seq (.seq (.w4 633342569416234 25264185351929866 140249161334325962 134336889810784782) (.w4 144752919986376694 83109784123674646 192606406209898278 137715800750231330)) (.seq (.w4 143486252521295942 51580678211931707 271132397087556798 38774503089833494) (.w4 351863048963626 27374199570236110 143908469282247182 145034403553808398))) (.seq (.seq (.w4 59181091083849514 143626831103463334 61715266643791854 84236731946832154) (.w4 175187058187766582 197527571208015401 119278949225929586 60730092445305198)) (.seq (.w4 136730943289099974 60873892341257831 20235504403022398 101128705100549969) (.seq (.w4 20201166263750382 27378786701477270 107599795005361274 140811952477116870) (.w4 234402468066429242 140671339543467362 143626831103463406 44684515737376199))))) (.seq (.seq (.seq (.w4 216951084062543698 197527571096080946 119278949225924954 60730092445305198) (.w4 192603412633552582 140811952475017050 146582472972241210 278980317031239518)) (.seq (.w4 175187371686035794 72129837605786997 271170446229576178 75229536974869877) (.w4 82122895072102074 42753081706356250 132787686490310541 135465826428718090))) (.seq (.seq (.w4 175152015567815870 138279068581826338 64389937231892198 138419698653138742) (.w4 42753721663164402 165580238592477593 139121496266836314 64391470508737726)) (.seq (.w4 146582472972242742 84199633147465566 175291047916407142 267899794223993394) (.seq (.w4 192603412609436794 64391470532857938 138419793134161718 105592212413681650) (.w4 106330078100525230 60589372169458550 134197681318988150 129693317227779527)))))) (.seq (.seq (.seq (.seq (.w4 128290344747598602 192603412579421186 134197578289844306 128044105595293486) (.w4 225816506361908153 96195948101048818 105770465481919154 84094555621492942)) (.seq (.w4 133353260741891526 234400823165128422 146582314054391138 100702051771158366) (.w4 231867809345543614 181625811172526258 185709143896954294 104360483507342890))) (.seq (.seq (.w4 69738232354639438 111817809308222014 163895937133382718 147006291700549958) (.w4 64389937231892566 136310135353184046 33991176614121306 87613332158877538)) (.seq (.w4 32022969318312946 143484581780721482 196157257538277446 24841319893763149) (.seq (.w4 97324227514270466 138557034446001606 88878427836059538 140812283182649046) (.w4 146582296875174202 128181046372536158 236370473676115165 155871984701477146))))) (.seq (.seq (.seq (.w4 147146921865187338 143626831103463258 100705795995308014 140249135731901382) (.w4 84233953253329366 60591734391245006 60453612623824586 147145745081108166)) (.seq (.w4 234400251928317646 146582314054391138 236372990545694558 148941433239179450) (.w4 100705809981709246 140249152850297798 84238913792444886 192603412569197230))) (.seq (.seq (.w4 146582314064482386 64391496298074094 83565866699525982 272681119281646521) (.w4 132506310302436286 266352132952328059 60590415859354838 71709128406665082)) (.seq (.w4 154321205101664530 147002812883210582 138278742164314630 143486252521295942) (.seq (.w4 54543233952484058 71680900537606 50322549284478934 288865058503328718) (.w4 267093670 0 0 0))))))))
def a8 : List (Nat × Nat) := [(1870,76773763257057060596097029),(806,7748553984747821778786607358418949),(1669,4908939873752114968283265843216522),(1065,2832515887539282693450723327359555782878306309),(848,4888570799277588812261768971821061),(590,8892172911775339929605),(194,5030483277902932125091535723405317),(1433,7040623870801849489036013423534733120973526926393431746679985740826329198),(143,545853130475251212051194512550987989860428),(1244,20771520191047498700689134400567484421),(1926,329432215601547686279483140028477033496711),(303,12806734356674791023318072725933150183060715096684732421898245),(798,190835213216305994681569859345041284851758687326437381),(910,347127230663872307969627305493812840890373),(1679,77076658794747372977938437),(1393,347127231252064666587471908030886655713285),(593,42373929596198997372505209083102388229),(2037,29842794136780965689076697011647513685466785089277787763296345267495072636185794586935301)]
noncomputable def s9 := ReplayFast.carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s8,ReplayFast.get4 s8 0) p8).1 a8 = true := by
  simp only [s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : ReplayFast.Good4 f s8) : ReplayFast.Good4 f s9 := ReplayFast.splice4 h ok8

def p9 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 139123201313546197 132788180597280594 225257559419981714 73819752771029026) (.w4 233696787802949330 132507328219124274 142219391793303542 147146921871085518)) (.seq (.w4 140811952475017050 236372904572553530 143626831103463406 201473989019076935) (.w4 288867906158925262 134197681369716758 108584188634927010 136311389322546766))) (.seq (.seq (.w4 60872599500690786 143486342715478510 267898192227405910 81560456229593047) (.w4 278453065769099222 234402197554925054 170928215910715086 233696474285542066)) (.seq (.w4 138419793134686294 192603412623724530 154039064405384939 86063544810932598) (.w4 133352844069112250 266772592887766999 38496679011090998 16960372751926742)))) (.seq (.seq (.seq (.w4 56787582994284546 260583905796228702 144187341410992742 50036598913961994) (.w4 138419793135472546 154009456050900978 137995454730934322 58344234024108090)) (.seq (.w4 88883899408123038 139126465580571890 160094255317458902 60871607377010410) (.w4 161500565133532214 142219391736287994 133352990159082850 137009909989707494))) (.seq (.seq (.w4 143626831100579910 210336386748092550 62706116769939514 58344233817153382) (.w4 267896392548680862 136308537649863522 81983806951722954 143486162347165074)) (.seq (.w4 286792200039108678 273948293541464421 19915099901857658 38492903660389430) (.seq (.w4 492583372522054 57070801780146182 137719584745392110 58483884654396006) (.w4 144893661770223346 133352990201417506 139123304400752358 143486252521295942)))))) (.seq (.seq (.seq (.seq (.w4 21743995830830175 137009218426052374 39344084689296830 140812102823776210) (.w4 138419793139535774 244394850117455858 39339085171330962 138419793139535774)) (.seq (.w4 160092988379697138 134336902756467807 143626831103463450 144749557135613911) (.w4 252942507208937494 132788167590478442 137995299974485394 56650942937632522))) (.seq (.seq (.w4 260724372702826910 353589687816082 134900084629111922 143908379004830814) (.w4 142078916298346502 145174939223265226 139123892840892190 143486252521295942)) (.seq (.w4 203577861514232927 71851700016582454 134197264661679954 139123892840892190) (.seq (.w4 143486252521295942 145173985789903859 84655448460035870 50454443432252819) (.w4 138419793139535774 137963488313282546 182470175891461978 20478028409541694))))) (.seq (.seq (.seq (.w4 57350532947706338 140668659504711254 247912236129523090 84796185774196470) (.w4 96902899910510950 144471311974468066 133352990201417506 160091394882342630)) (.seq (.w4 143626831103463282 137959008640110574 143485891617036122 266385264227586118) (.w4 53240392113002329 4293921511116582 137999766690923218 184582256359315306))) (.seq (.seq (.w4 156434694173431806 16959316189970758 53415591410860242 634630853952854) (.w4 107741992662007822 57070801780801538 44548257879756598 143767482610553918)) (.seq (.w4 144330694636539898 142078912003248138 136167950367526858 50455590051840978) (.seq (.w4 60872642450231750 60589402392955242 64108427842750822 146582339828256462) (.w4 266913025518800734 56506103775003847 137712609514689298 135322481738846122))))))) (.seq (.seq (.seq (.seq (.seq (.w4 43003478262880618 144893661770223618 136166021861936846 50455590051840978) (.w4 138419793135472542 43035372723572722 143484590351257397 119455326384623686)) (.seq (.w4 57913478658590277 97891674278396602 146582472976175122 171810174568828766) (.w4 84235885857019673 50458034015110342 138279072824364958 81981543449562830))) (.seq (.seq (.w4 139120207715697618 143486252521295942 245659855499661766 158653831787384526) (.w4 137013556482998830 89165645055333490 286760129513851354 71122514282074)) (.seq (.w4 40041028765548554 104923064033936494 35537266040442618 143908327455133470) (.w4 142078654304948226 138280460104830926 64110356338249798 160091394956398430)))) (.seq (.seq (.seq (.w4 35574078322672735 62701851906609289 276763042289651794 133632910411108242) (.w4 79308145304474630 286756276860160358 152912498721489598 143908198714378066)) (.seq (.w4 192603588710699014 143486342715478102 143626831026654926 276763042349943066) (.w4 133632910411108242 147143614691742726 133353149072346970 81983970110015262))) (.seq (.seq (.w4 105593913160960358 55524222898474758 24845357163027902 286756912590294838) (.w4 96900747973434682 143766572194139882 144612173908348922 138417276291583982)) (.seq (.w4 266909847258337266 58617166287117463 107458525069770846 87752394721267454) (.seq (.w4 34551429463609250 138000011534208914 150664319712435514 156433899580360522) (.w4 144471432217169218 147146921870954274 64110356328812378 184159296481855770)))))) (.seq (.seq (.seq (.seq (.w4 138419793139532894 60590669240799218 78574123752692886 225959082061662126) (.w4 141093908492126190 107879440314995554 61434316801902642 84233974577694402)) (.seq (.w4 81981543449562830 62699751677169566 243128772245523670 257481084035993686) (.w4 143486342715477794 143626831104773886 277749729383648934 78746702887985002))) (.seq (.seq (.w4 160093031246659970 143483069993127838 134619790754910278 210369364517226687) (.w4 281975733490225057 210336387604351166 140674977310246646 146582472877872242)) (.seq (.w4 78782694765956958 633668742225737 277747183521955854 87612370134834622) (.seq (.w4 275496036617362198 81981543448776522 184159296374640338 62704970019439574) (.w4 146579294805231290 138419836104675310 12316932448161778 71429259710369590))))) (.seq (.seq (.seq (.w4 156012108031794838 136307747270105854 62704970019442522 146579294805231290) (.w4 275533196680564574 149959790413156169 141094582892299886 60874291732876946)) (.seq (.w4 87758411886434666 133349146288918434 115618348562058982 147148463776796862) (.w4 44969847461842098 60589402340790098 39341748091034774 143626831103463406))) (.seq (.seq (.w4 234723353728455110 56787892374802901 173740697810174262 135323134536912714) (.w4 274515457056509630 234683943064766262 144893661667860118 133352990201417506)) (.seq (.w4 137994479650801438 257481083987892058 143483069993127838 160093276147224646) (.seq (.w4 8797830576119447 139682212797547510 187536905982250914 256498125084366046) (.w4 230529914 0 0 0))))))))
def a9 : List (Nat × Nat) := [(593,5172598813153384005174584239087621),(1736,39880369327290041088446818553962930181),(1978,21559758637303920446778418234398018695273740632069),(2037,11364045632550604791813),(478,14093884492696275918895),(1380,583964755671776180628565174497080270479436),(1295,628935803879871353256319000581),(1892,65468576302188910241081500469911740421),(1498,975558715858461780393118015627),(1220,5152200037186039319834365767696389),(1745,1483636042727671506487736569951799885158508262799122153548),(279,628944873480196447789682417669),(252,1483636042727671506487736569949324005079937502249323905100),(848,89395491589559977872748501467225243787),(1308,4787161234695712128532752110608389),(1306,10953085550496858120817458539290629),(1829,10953130130845935686248311819231237),(1727,5152316411711051663429041122074629),(1494,975558715858461781493569282187),(1957,42207776015022143043592927072345399301),(1758,225441687241432981596831902883713143077166933902345545412514843670923677925008427499111760124263965688224274036510948990039367117861262061291251745259913228)]
noncomputable def s10 := ReplayFast.carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s9,ReplayFast.get4 s9 0) p9).1 a9 = true := by
  simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : ReplayFast.Good4 f s9) : ReplayFast.Good4 f s10 := ReplayFast.splice4 h ok9

def p10 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 137013406025325433 142500866770145282 146582314106818518 143626831026655214) (.w4 99292967437404442 48907953544994210 55240969692975018 215403507553122)) (.seq (.w4 280278813548941082 247488146993906018 144471432203931398 142360309670809614) (.w4 150803747164721106 114353699903443282 137994479703232290 257481083987892058))) (.seq (.seq (.w4 87473234709647262 68329951362358718 84796194419706742 73819404712085434) (.w4 140250411225908946 39340506850991766 143626831026654926 32866286116051835)) (.seq (.w4 195274938050873498 149957556972228426 141091017881748858 187960647332597806) (.w4 12458559815098190 144471432113626978 142501051454132238 81983682355205474)))) (.seq (.seq (.seq (.w4 243128772245522842 138278742091436118 62704970019439870 184159296572556986) (.w4 267896839265259974 84796194408045810 73819404712085434 180357687692299802)) (.seq (.w4 143486342843273106 135039576558732382 143626831197442158 52573593258595547) (.w4 211121310859938 11894059428683470 136026985175260886 107741292821024674))) (.seq (.seq (.w4 247490994468884278 68331201019840562 60870829934184170 267896396881267058) (.w4 260718866668391174 144471432247316370 133492009583185614 243128772245522842)) (.seq (.w4 138278742091436118 62704970019439870 184159296572556986 138419793139532894) (.seq (.w4 257310733864472562 24559746186412034 97891674277613482 137994479800879810) (.w4 257481083987892058 144471432162250654 143626831103463406 257522564760277446)))))) (.seq (.seq (.seq (.seq (.w4 56788948825608829 57917528759934978 137715813673009850 263258223095123882) (.w4 134336889811307226 60591781620290666 257483734155201446 136308653520258142)) (.seq (.w4 146582314106818506 134197573999726430 137430988630688863 107598777232984242) (.w4 281546180953575206 146582348421206006 267898187937288030 192043366128452363))) (.seq (.seq (.w4 140810535111691886 138280460098798346 143486252521295942 27412742832853022) (.w4 217657172384618309 120545526492993579 217653740725016330 136979403903537182)) (.seq (.w4 217654603896004018 138280460098801570 143486252521295942 171384882638001931) (.w4 171352189287470857 134901012225134450 43417710721040618 39758454313124098)))) (.seq (.seq (.seq (.w4 492591947259326 25126832150347778 137712381850747586 97750936789258154) (.w4 134336889811307214 142501042863673338 138419793139535830 273913307791822834)) (.seq (.w4 61433762712979294 124067103342661130 211748310947794518 144045865165852338) (.w4 138280460104306466 44688200694697702 7248313521864750 212792010276866))) (.seq (.seq (.w4 142360150885335138 138419793139535774 287073365781975026 197528962736524609) (.w4 66642381279004510 130116946991711930 133498267421444878 136022784690164746)) (.seq (.w4 282671625727311966 267897990276644910 107034139202097054 136308666390482850) (.seq (.w4 143486218165227466 145174788856550754 132649255411975966 138419818913533694) (.w4 129414753214107634 256498275412938666 103233071638711834 61152313501616022))))))) (.seq (.seq (.seq (.seq (.seq (.w4 84796928826083010 280282889293077346 142501051451639190 147989590103101158) (.w4 140668483353908234 143626831103463406 107842225423977230 60875000390817930)) (.seq (.w4 60590076535311538 147145203922572294 133353149072346970 81983970110015262) (.w4 221064610370227966 492944385969993 139119069775071162 147989517144758410))) (.seq (.seq (.w4 39339098133303070 146582472972240118 221071585438142302 7670539057430821) (.w4 277887216841981966 142219627883995154 12597368983457778 222018740752588222)) (.seq (.w4 95915100199131238 95212722819209383 279050182181721710 186130682142854697) (.w4 197531101743089670 104219410915987006 139122089049523898 140673864987910162)))) (.seq (.seq (.seq (.w4 147145530348212002 143626831103463258 145174814614032366 97325481620605210) (.w4 351952374695006 40039860545847382 107176263994117942 267900554456142962)) (.seq (.w4 142360305375318010 135042093419007954 221067792977170526 279016273413216241) (.w4 100984759326152870 12315232726093682 107598102795059246 221032363879238622))) (.seq (.seq (.w4 144049206778598410 138280460098801674 143486252521295942 39338629938745038) (.w4 124767675909245646 72274380548674426 247917600694801522 104219410915987006)) (.seq (.w4 136307339282417338 138279072834327906 143486252521295942 39340300632395806) (.seq (.w4 34278398261236843 143486007795453530 184194571028074566 175152084380094377) (.w4 227226295163887634 143626831103463406 110978494470389818 289013248025759658)))))) (.seq (.seq (.seq (.seq (.w4 139686237138518630 227224778884713230 177685230244007842 137716986171166170) (.w4 147002486350353578 64110356329598670 2046201913346330 108159729942204274)) (.seq (.w4 138280460202741310 143486252521295942 289008737084870434 288867085829345098) (.w4 136027384662396834 138279072824365458 143486252521295942 110276636684681274))) (.seq (.seq (.w4 177687429321133986 88599856212678970 89865166281445218 134477592942545678) (.w4 273953168532768606 114356775057559002 66641956047096722 147146921865187354)) (.seq (.w4 145174814614032218 132646283294607134 139123300060959754 138419793096545386) (.seq (.w4 280249033190477810 137009308604761494 168399931996835746 204564711856479474) (.w4 84094727437360826 60590072233658714 142360309666878474 133352990159081426))))) (.seq (.seq (.seq (.w4 183877774187759390 143626831103462094 42016094340616174 246646526541766330) (.w4 133353243558742362 66678768251373342 60591133152452345 136307296223562086)) (.seq (.w4 81984060304201058 104924545745880158 351953376317278 180499945684272242) (.w4 143908460696899526 119419678105963015 137012199139641878 186830173523215030))) (.seq (.seq (.w4 34271405934838374 136308412937080722 97325584702051682 138418521840488518) (.w4 40039826210623474 142080002915897594 90322674889723910 137016390968475737)) (.seq (.w4 136311754420588246 138280460104568782 3593189096099910 134901549107838986) (.seq (.w4 143908460696899526 148972506278429367 225115949958765654 24422251428519358) (.w4 180500577047088038 97358127710932850 0 0))))))))
def a10 : List (Nat × Nat) := [(279,76775497250999990905364485),(1546,1563326559598578690241531114012525376384881456050817032304),(1217,6490846479926721241573466025746461),(2052,37220716638880391945176646877255557125),(1982,5999247586632302219242335947046954213825527954),(1306,584364524956091885942844841989),(473,4772729738916904179563161970494129936693731333),(173,22016500182017518449925705005629988357153426235397),(691,7040596909209275985263377586569191830288938157777829822618344849376796677)]
noncomputable def s11 := ReplayFast.carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s10,ReplayFast.get4 s10 0) p10).1 a10 = true := by
  simp only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : ReplayFast.Good4 f s10) : ReplayFast.Good4 f s11 := ReplayFast.splice4 h ok10

def p11 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 147006184376830669 143486342715478102 143626831026655262 150768005480909082) (.w4 114915704876374506 61433797111385146 155731243044898566 71850978330612038)) (.seq (.w4 286761023011066615 202032867287174890 62842220097380350 104501010396939986) (.w4 150664255305223062 134197681372598270 170788028120109086 138276538743066450))) (.seq (.seq (.w4 143626831100579910 288268750737708386 134342683759287942 288162913201229622) (.w4 128565553244474026 142219627998418082 101122078040461030 143626831103463250)) (.seq (.w4 124944539420528622 20059200240288769 286757608391512902 24982018742747714) (.w4 267471697551491074 137008608744120158 61152360936316926 124909874742101690)))) (.seq (.seq (.seq (.w4 147145452956750734 136730900320947918 133493663180064762 137998319406220694) (.w4 64108427800939214 143486029233459034 104537152618958918 286761151787897669)) (.seq (.w4 7670474458994574 141089995897765902 216952870704975670 128710177720836094) (.w4 61434153551203646 114773270794143426 150805572599483574 133353260737433598))) (.seq (.seq (.w4 136166605984698086 39339098093720310 146582313987148058 192603635957305326) (.w4 148834655031332642 197704175927497094 60588590521455429 158822867901677978)) (.seq (.w4 16818750748299802 492583379993614 276768893246701662 266354490785596010) (.seq (.w4 136730565312712714 133493663180064762 137998319406220694 64108427800939214) (.w4 143486029233459034 210793956327231558 134342683899531081 188242556347027134)))))) (.seq (.seq (.seq (.seq (.w4 62841171950504630 157843125668349702 142219627979411794 170788028120108774) (.w4 81980787500978002 143486342715475742 136310135268642654 132792763327351707)) (.seq (.w4 141093534970221282 97885906272980882 139124618739124930 136308653530221466) (.w4 134197415131549642 137996193342752542 143626831103462094 74769980812365806))) (.seq (.seq (.w4 170085307228556402 140249212979060738 96900747973435350 134197535345413866) (.w4 138419793134422842 20022191701037042 279293599328305730 41588359580811358)) (.seq (.w4 213854876540667750 261704132081684370 141097778258450102 124064174130267542) (.w4 250585668632907634 96196356237232786 274229579557045962 146016993302089630)))) (.seq (.seq (.seq (.w4 247912300618910630 142219391793433498 133352990159082850 71848989683551974) (.w4 146581064220478266 39340506848235358 276763043442625435 84094929351674054)) (.seq (.w4 84656019616631130 192603412749944506 64109995556147286 137996193333315866) (.w4 104501882255248078 143626831103463406 37648770778039391 360238280672810))) (.seq (.seq (.w4 24981662513299470 286756912590294858 134336889811307226 144047789398885470) (.w4 143486209577259010 133353153359712326 34555263623597798 244392175552893714)) (.seq (.w4 64390684443873734 134901063865273914 55525605900359662 360019228164202) (.seq (.w4 170083060711227406 137712381850747586 97750936789258154 143908181479852766) (.w4 136308679275646982 133352990201417670 97322509507038950 143626831103463406))))))) (.seq (.seq (.seq (.seq (.seq (.w4 50033549405096671 286792238699712966 137016695987572281 3734210185596666) (.w4 70383813592654 144330685935321798 83109784043720646 138419793139534542)) (.seq (.w4 212307622021795826 143904410443650954 140249243049988098 143486252521295942) (.w4 78890871059746490 95916826773751482 89728272907702082 36807116114695778))) (.seq (.seq (.w4 139405724232909770 44691563719623554 144612174035092930 142641793234833430) (.w4 234400093016754910 289149389758338402 81557819035418934 12323307126328118)) (.seq (.w4 212448461262858 4011042085732450 3729558510043314 281545454976827838) (.w4 219480115244373890 83109784010032294 236372904514097042 137009914289000142)))) (.seq (.seq (.seq (.w4 138419793096542534 142219275828400114 51905094370660070 86204295160072601) (.w4 133351435318135130 138562536394492123 4296756304611546 136027470650081582)) (.seq (.w4 100979626981000642 4714927064287502 139119022271955254 287597171274088450) (.w4 12323122334603358 140671300763321510 144049211155876166 142219567887093766))) (.seq (.seq (.w4 140811952475017166 140247894386477370 132508393426849862 266913029808916266) (.w4 140672327388534879 192603412757153658 143484405687586650 160093276147224646)) (.seq (.w4 154325530265159107 175290794600368118 85077660751431350 81560048197503334) (.seq (.w4 138279068581826338 97324042812854342 143626831027047134 21603266887456375) (.w4 281549526793916274 40185528787469710 493098756276806 51863506121588742)))))) (.seq (.seq (.seq (.seq (.w4 143910779993916374 133353106120708102 83109784043720422 138419793136519886) (.w4 128112997984309234 267476263149571834 70383813592654 21608433621075026)) (.seq (.w4 59184449757319162 32020748648124322 140251605275836750 143486252521295942) (.w4 68333387236803543 84796185774196406 107596483543239014 138280460099454758))) (.seq (.seq (.w4 143486252521295942 177403831541403342 60589041446490794 14566809193488158) (.w4 70379604869402 3594400273204674 254813918092132446 23019171429680294)) (.seq (.w4 170646693695394210 170089430179843954 137712609471697422 144328100505131102) (.w4 142219567879491610 192603610191302606 97322509507039066 138419793136519902)))) (.seq (.seq (.seq (.w4 175050396681048050 224585233745123565 140948841716848533 200348527191065650) (.w4 44685980228194054 136308644990361022 141092319354754402 43277965497009318)) (.seq (.w4 267471611695924458 775540108624526 212611867017330 133353170573656162) (.w4 40468343858598310 1622890032467966 281545446386631826 97322509507039122))) (.seq (.seq (.w4 143626831103463406 197812258891928547 60872466477157958 179092330258040530) (.w4 222299714241104694 71603585619706 144053411415261278 140812347620265994)) (.seq (.w4 140669608675313978 138280460098802418 138419793139534542 100983139160133618) (.seq (.w4 110554629459217790 131241584242791638 61433758436103030 85077639275808450) (.w4 87617262050281834 179092635230737246 179129516093933838 0))))))))
def a11 : List (Nat × Nat) := [(1213,2843674440541766704066182856188847509927461003),(691,8707705471038311522309),(695,8707714485936429359109),(2037,115461787295710512442630175),(1437,584364222281906108521576816645),(1128,39216789883334191535757957112451432453),(1243,584365733881902466982874439685),(1595,691496143857761462663554113124466133450890),(1272,57224201817681765788616327648078467145748615395735006800518033551588692582405)]
noncomputable def s12 := ReplayFast.carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s11,ReplayFast.get4 s11 0) p11).1 a11 = true := by
  simp only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : ReplayFast.Good4 f s11) : ReplayFast.Good4 f s12 := ReplayFast.splice4 h ok11

def p12 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 140812077041783777 140247894386477370 146582473004224426 211709833411891038) (.w4 217649842815186 67344419387021058 142078890542827134 21611650547650506)) (.seq (.w4 146582472972373874 199325930869034846 106193566920543146 127019442326013626) (.w4 288867876103330030 211746764759179246 179092699527454394 136308666419056554))) (.seq (.seq (.w4 138279072834327906 83109784113581774 138419793136519886 278982228291555314) (.w4 101124371639896066 96057203490722787 112240348222785610 138523152561802982)) (.seq (.w4 249885481593668550 128143448226466138 134197264765357878 136310135353182942) (.w4 143626831103463258 128179637709639662 49330317425582133 183315111920999846)))) (.seq (.seq (.seq (.w4 41869456634478690 137715543046299458 148973537092765670 179090302985114538) (.w4 82125089865273638 85077682386702618 142501115877986302 134197264765358162)) (.seq (.w4 136310135353182942 175011278079463258 276764344847372190 97322509507035750) (.w4 143626831103463314 775577844944878 290130454821805470 136875799546626098))) (.seq (.seq (.w4 196124985153359670 202033429923563494 144471432143376522 138279068581826338) (.w4 101122872658038478 236372904675577682 83109784008728250 138419793136519886)) (.seq (.w4 108581912304881650 127549335099475666 193308315555008918 196122232018245230) (.seq (.w4 96338124466492878 147005771990239334 136729457211936854 138278742164314630) (.w4 137996193357044286 143626831103464302 193307640190832622 61433771297540190)))))) (.seq (.seq (.seq (.seq (.w4 72130868417202858 101158155814374518 81560460645306929 234405500420165490) (.w4 97324193182453538 146583435042425566 236408174917783390 219625346112925)) (.seq (.w4 189784518082756870 267480188740378650 87336057705271138 144471432115194298) (.w4 146582472972373710 173710711555952478 44263299704887466 282952735423529222))) (.seq (.seq (.w4 137016335153962418 179091024608429862 200061245370732210 144893661769829170) (.w4 137996094607134414 177122409084556142 140668646624659742 160091429313516342)) (.seq (.w4 175290390808828478 143486342715477794 138419806070180558 236232054467694578) (.w4 137720267525132386 244391307869230554 144473137222323506 137997387392290510)))) (.seq (.seq (.seq (.w4 50037178740052846 83109784149757854 60589728782553542 61154078783116150) (.w4 136308743744854290 143626831103463258 176805110895546350 163048896586914346)) (.seq (.w4 16959492484565106 71142806806531894 57070801990780714 244391307869228874) (.w4 192603412624641906 137997202707910738 143486166624044430 235704491766124614))) (.seq (.seq (.w4 111117841311536385 267900284007549050 44548107322982654 3449797189107718) (.w4 281553980744335454 133494754135179918 151366963461167658 73397248094965054)) (.seq (.w4 60589354946856850 175295433161904030 144752902825120566 192603593005666326) (.seq (.w4 97887018531229778 160090677726089042 97322509507041854 143626831103463314) (.w4 275640625601155054 266776428305254522 8938336146102158 70375228113102))))))) (.seq (.seq (.seq (.seq (.seq (.w4 3307436251481674 41878227059547834 144189952740499266 136308679275778058) (.w4 138279068581826506 50033961797750478 138419793139535778 175536562298359794)) (.seq (.w4 131241584202288594 60870838598307706 84796933071635326 267898011788320558) (.w4 158824220744944058 81561667374485302 138280460098802418 175010054044585678))) (.seq (.seq (.w4 140815070646175358 146582374147623226 119279400234061662 73398519498707363) (.w4 269585165174508458 137713597374077518 56654297296736054 57075375867629306)) (.seq (.w4 139120057421464978 160090677674185122 140250248066439742 138280460104175394) (.w4 83109784113581774 138419793139534542 279404440714153970 213149432411263086)))) (.seq (.seq (.seq (.w4 2044904862849614 44551960165289634 142219391784518814 64390388201100642) (.w4 50175287691512286 160090673456549746 83109784116201798 143626831103462094)) (.seq (.w4 175011175148887486 110696946345414638 83531992317891382 147145530348212002) (.w4 137013285796384602 143486252521295942 61013470114908487 155871984734771042))) (.seq (.seq (.w4 99295350200962766 42721479331452535 136028956640482182 105066082115063918) (.w4 68331926947958242 60449390613697398 85077660750907090 82126751952734570)) (.seq (.w4 83109556492242954 134623364288285406 226521280405507914 175011247980480990) (.seq (.w4 192603743331355342 138419793139535650 129412970830729202 175154347772284414) (.w4 84937644836327282 137994973618966706 132788167569645290 181768017596584046)))))) (.seq (.seq (.seq (.seq (.w4 140811952475017562 260724372739655994 140669668802498290 137009909944228134) (.w4 233696474285544302 163893733721442198 192603412580734818 147145422931169114)) (.seq (.w4 141062646504427358 97885961945160174 137715740734725566 233696474287245638) (.w4 161498125558289902 226525485264605586 175011247980480990 138281009880305750))) (.seq (.seq (.w4 138418289900982342 83568761500667890 2044904868222901 58337048541208422) (.w4 139120542767845830 163897302926039366 226521280366450530 136308438682765790)) (.seq (.w4 138279072876793802 146581064169361314 260724372782255966 210653214577987314) (.w4 254103392879577493 86878713492476398 175995169247659730 72136460515219602)))) (.seq (.seq (.seq (.w4 139123218530634546 282816005088542766 140668646513516246 138279072829869858) (.w4 83109784184751274 143626831103462094 175011175148887486 2712275217747950)) (.seq (.w4 21752332169838694 152915526733333618 143908198728407334 142360305367846918) (.w4 138279072876793810 140814284557192870 138419793096542522 134623364288286706))) (.seq (.seq (.w4 154007205488038766 202314445356473130 148550388461541498 8941076283330402) (.w4 2604341545205970 215128471044142 282820617960622498 82122173495707222)) (.seq (.w4 163894154781859542 160091970394850546 192603593005666302 133352990159081554) (.seq (.w4 210614933462650598 267896779131654050 140672460528360690 138419793139536626) (.w4 183314883307737074 148550388435062602 21743995716443834 225852523933797898))))))))
def a12 : List (Nat × Nat) := [(1504,5152326303138897467353740272197637),(718,42374213510319669986781269411423731850),(1243,8707727996735311470597),(1609,2698711433463775582594768550413021406938890378),(1437,129966646894054987254808711),(1496,8707705471036700098565),(1978,181107275875877233849879718485350789136130777252184110),(1212,71334261151579536014336005),(716,76775497251001642454507525),(1604,122131509694170761605220188403753165094114860327259338860377957873546019610629)]
noncomputable def s13 := ReplayFast.carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s12,ReplayFast.get4 s12 0) p12).1 a12 = true := by
  simp only [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : ReplayFast.Good4 f s12) : ReplayFast.Good4 f s13 := ReplayFast.splice4 h ok12

def p13 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 202030513727803249 175293947039389942 147006184376832562 140811952475017050) (.w4 210616638564141370 146582473000161182 100841449229717342 14426693306782574)) (.seq (.w4 291542682866221626 71483303854658 2752543611355150 21745477403352762) (.w4 142360309670416242 143626831103463378 260724372687621798 147851003277316078))) (.seq (.seq (.w4 84236500047305202 60590428720924370 133353260864837298 204458875234490886) (.w4 10625996055184389 10908265786969778 3315884403789594 44692778996138338)) (.seq (.w4 133491996732755794 234401325710115854 170648497544564526 142501051451641634) (.w4 134197264757101922 140814284557191902 138419793096542522 134623364288286706)))) (.seq (.seq (.seq (.w4 36489182213247854 134901093993614090 41172031235759882 3307333161518186) (.w4 276760354732183394 97887001304041938 267900236625806506 140813198016716018)) (.seq (.w4 144049211026377018 142219567887093766 146582472973946830 134197264762081118) (.w4 59047333041441487 278415743580046994 146583095754952994 72276381005090902))) (.seq (.seq (.w4 222722678235110387 8662444604067658 54818929132507046 55240922456591978) (.w4 80015986146089246 60873114799767574 167556533317599346 282671625540148022)) (.seq (.w4 157839685284070646 61154649962254674 255514263924577694 144893657575133666) (.seq (.w4 147004655374110666 260724372738739918 125752259509160626 147147969767476814) (.w4 148696103816335390 81561654529296822 59181391876394866 117027518791356330)))))) (.seq (.seq (.seq (.seq (.w4 97323531703750422 138419698653138778 96937104959934450 210339746341914365) (.w4 277754064007532370 96902646304539890 87475296371941098 136308537649859334)) (.seq (.w4 148693376432148426 81561491336663142 59181391876394866 117027518791356330) (.w4 138419793096544022 243232522542452722 134338027952999070 100980112244936522))) (.seq (.seq (.w4 139120594276258214 289153882206183478 55241141590361446 144049232465694742) (.w4 32017883827733730 117168264887082914 775385522839226 140808559588868210)) (.seq (.w4 138419793096543486 43596394236678130 233701306062670513 137716483561820722) (.w4 284924632195597710 139121964345663514 192603412529094710 116605156022095958)))) (.seq (.seq (.seq (.w4 140811432791180946 146582472931871998 243654735007649630 173888577958645410) (.w4 54959911208686318 3597015839999510 496079511553250 150802424238637066)) (.seq (.w4 166704772617405558 140671786238153466 144049211058621122 136308679275646982) (.w4 192603597306138566 148693303367110742 141091138218561638 97323544594156802))) (.seq (.seq (.w4 143626831103463406 114634453157841603 65096175893549902 137959253463470410) (.w4 236234748430196754 134197264719354534 117027518820454530 146581051334658766)) (.seq (.w4 236267437429428062 158968183817444797 192603412717699982 146582296872554578) (.seq (.w4 244430211754037086 57070728713012769 251717173654521050 137719090697018610) (.w4 110133950272838202 61434153573616310 63263427364980442 133353192020182774))))))) (.seq (.seq (.seq (.seq (.seq (.w4 141091138248183574 140670691007597826 145175261330475014 96901941923876950) (.w4 138277552416558322 146582253977276398 288971175465914206 175155979944657870)) (.seq (.w4 211709713065906158 192603412759125518 139123304479002706 143486252521295942) (.w4 41589291724480015 260723878976757718 96478896446705554 73959790013646522))) (.seq (.seq (.w4 50318997302090298 131802640100691826 142217158437836650 59184643021409998) (.w4 117027518791356330 96901941923876766 138277552416558322 146582472968181090)) (.seq (.w4 63158153498922846 137998452639207241 173887603001069218 73678723060013306) (.w4 176134893070517962 134197685673723910 117168264869515170 137009274337300510)))) (.seq (.seq (.seq (.w4 97324480874482370 143486029233459034 63160331042492486 225252723351162769) (.w4 137714615276996642 134197264876376946 117027518820454530 43562545574907818)) (.seq (.w4 62986462176020526 116602935545235146 137012164846228834 146581064229522114) (.w4 210934689525469022 32299277251973353 279157010908119310 164737269603179894))) (.seq (.seq (.w4 274510453288145730 62986462177069498 63125679174388078 138280460098799898) (.w4 116605516808523542 140811432791180946 96901941973945598 143486252521295942)) (.seq (.w4 55106137708333339 71345887970526 56232480154001254 131804869106795774) (.seq (.w4 265224076889624302 227650088136282678 87614423141520266 144189952848627982) (.w4 144893661770354698 148693677027037130 140811432791180946 140670076823735550)))))) (.seq (.seq (.seq (.seq (.w4 60871607329690362 192603412642730478 138277552387590426 138419810319405126) (.w4 236195180088201202 2046037661026294 54817515906044787 67589444131819534)) (.seq (.w4 131805341555035862 260722345622802699 21607905488211858 132794266485591766) (.w4 7248266463220438 55100429645709330 137716977571004662 81561448480442358))) (.seq (.seq (.w4 128847255893118266 140668994421065778 163894021645210094 59183071065999642) (.w4 116604584793804714 135886565598629118 136308653496142542 192603605896335306)) (.seq (.w4 138419793134686294 236900473732796402 137997310018259694 61999057667424622) (.seq (.w4 140252863702048190 136312703545442910 143486342715479394 143626831075545218) (.w4 96934923157801679 71805637434629 142219636513644638 41589463386623986))))) (.seq (.seq (.seq (.w4 633603315572158 8656689173173358 61434166598242122 137995085317478898) (.w4 267895701145454874 21326009663557474 147146921865183846 146582189503745882)) (.seq (.w4 136590111301767006 55381379620374162 83810198927115810 146582189503742818) (.w4 81596937726922590 8659455170383689 291539393031243286 52285576799387654))) (.seq (.seq (.w4 260724372687226310 67486595694004494 136308679275644802 146582314106818506) (.w4 59184269361483758 138418878316351602 97359184148500466 267894734669946825)) (.seq (.w4 76915389009039250 134197466615974002 143486252521295942 59180773206820579) (.seq (.w4 78182176727795983 146582472898973522 137678036181520222 494262940795126) (.w4 44693049836371970 142219279991638298 143626831103463406 251891498))))))))
def a13 : List (Nat × Nat) := [(420,581033079125975045),(1978,35261425709315582324318324959351294473015965859886),(1788,133595711893288549493350539),(309,329432215297311545851485592054400956899467),(61,114857250598932400709664797),(1090,299349152539400093755687548030082703207548341807349775),(953,102815947972613),(688,2698708707382924284662515014842320969715015820),(582,37220980315167277030014969569427529733),(691,36540183811166132947228496863324803953412836548613),(440,3509255526184540279230362311581701),(579,586835869275172577525295865861),(369,2497946188970513992182089104464687944104796165),(1921,11249915069781780649362737646399198227817648520122937601294341)]
noncomputable def s14 := ReplayFast.carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s13,ReplayFast.get4 s13 0) p13).1 a13 = true := by
  simp only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : ReplayFast.Good4 f s13) : ReplayFast.Good4 f s14 := ReplayFast.splice4 h ok13

def p14 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 270470443772222981 74472612627253 133210586137697890 137713541497684214) (.w4 138000342265169918 75229541353070086 73537255465094806 68189170738988730)) (.seq (.w4 144892214295332770 192603593005666330 134197466620563542 148412219230457642) (.w4 52006528587731046 146580583186242802 59184492706336606 146580583186237918))) (.seq (.seq (.w4 97359536422719326 41590898049093429 136167903126818886 81565331178325650) (.w4 21751661171544046 270570056966016822 134338135481452530 61152111588214830)) (.seq (.w4 211121371678242 166704772617539774 140671786238153466 140252863822498510) (.w4 144612173908085006 192603588710699030 143486342715478102 148690962607968042)))) (.seq (.seq (.seq (.w4 143626831075545210 137713816404789519 55241330350819070 150802712001449146) (.w4 170930767057716334 143908374805549386 142219567879491590 146582314064483682)) (.seq (.w4 136590111301767006 129833204307757775 61439341928189862 185287829180452674) (.w4 158964451332005162 44684275221987350 137012156392604002 158407024673752906))) (.seq (.seq (.w4 71570388127519122 142360309671069970 132506151499665362 267895078377818550) (.w4 134901424753155314 146582314054389846 228808350546595678 50034794986148261)) (.seq (.w4 137014900874481434 142360309659535522 137997224188121042 143486252521295942) (.seq (.w4 85782555169823495 137016498467964302 142501051451642506 143626831103463282) (.w4 81105074842832878 160516970371025090 221737288265437582 137430529049170210)))))) (.seq (.seq (.seq (.seq (.w4 44691580766722006 81419280786722642 73818713227593622 161498142697654206) (.w4 148837648712276466 138279072876793634 140247576591666938 143626831103463282)) (.seq (.w4 143489826054669470 136025838555400127 275220763706855846 143486218165227466) (.w4 282006859151904606 281971739142987385 199921813465798154 112804930294977114))) (.seq (.seq (.w4 194712181371504382 69740427122643426 30759316805715102 54821531892125418) (.w4 136308679275645262 134197466620564834 134901411769552682 146580583185189582)) (.seq (.w4 148693664124178414 83846164855197534 198514400012604885 138557421205001490) (.w4 165302281147846482 112804930294977178 81699978232661758 163893824009082270)))) (.seq (.seq (.seq (.w4 87476524548031646 30755421383364474 173184886217442146 493094510724566) (.w4 83810855847133186 144893653179895478 192603593005666330 134197466615975770)) (.seq (.w4 148412202050588458 81561620167724794 147707552542953542 59184496996454530) (.w4 114916760363834786 63264144625570362 65659099994982082 2992603424295186))) (.seq (.seq (.w4 65236007042358926 143486218165227170 275251725993971782 162485564470926781) (.w4 228351288763159110 73819121267973774 233699527946208962 134478709599179314)) (.seq (.w4 162623050437037906 3730301664434982 352356996679246 55663371009196046) (.seq (.w4 137712583699007006 139121977334763634 148412189147465998 145034403553546370) (.w4 147146921870692130 134197466615975770 143486252521295942 148451011303378730))))))) (.seq (.seq (.seq (.seq (.seq (.w4 162485564470926781 28644118477083206 16819021117068090 144471681150156802) (.w4 133353110416199702 138419793130885002 132646888942276594 154502723391394082)) (.seq (.w4 31177633826410313 146582189503742818 164632055856566110 101546983420266053) (.w4 147743600204648174 137009222922731605 228350618690979646 147709279130032882))) (.seq (.seq (.w4 493094510723178 152350012676177922 144893653179896390 142501051451641882) (.w4 59184209235087054 73822029011160946 86631055933114470 136309259111958210)) (.seq (.w4 143486342715479394 266913029808918614 29210491565412935 144049468685090818) (.w4 198337865053966358 137715010419890506 134334862524616594 66505307402341618)))) (.seq (.seq (.seq (.w4 139967772446496926 233696474263654118 161498125541771114 170931050607611730) (.w4 146582314080079958 136308640615174126 154742944196171106 107877894216945318)) (.seq (.w4 69741801437469446 87469618217290826 260723337689632634 30470617592827794) (.w4 139967501783469802 140671365313138406 73822029018766390 66781838965278418))) (.seq (.seq (.w4 60872260181755798 147145203903959534 61011567444430674 138419793134686490) (.w4 85539086344327154 55666691019309545 142219640908877042 146582189503745742)) (.seq (.w4 154780431671693150 107881935660849309 134337229160777662 110690973171653874) (.seq (.w4 66782581818596102 148837648649619138 136170660405645874 30473946293406134) (.w4 137997829677977418 134197466546901574 136310135294070686 146582472970014806)))))) (.seq (.seq (.seq (.seq (.w4 73258447700299614 41589291564210950 140252047657470390 154744968021345142) (.w4 66782581930266450 61433771477108786 233699528027606942 192603412642730746)) (.seq (.w4 134197466620563542 146582339752365854 234015637615742814 247914439627705037) (.w4 139405986295383738 31174292251676490 192603412615201634 134197466615975770))) (.seq (.seq (.w4 143486252521295942 180322878137108114 60591768750721766 63265682397273922) (.w4 147708956986907510 24845451678650618 29204242214879338 70383776891358)) (.seq (.w4 55100425402388306 233979044502507822 144893653180157946 142219567879491610) (.w4 133352990159082850 148409487629422474 143626831103463282 154712825780047854)))) (.seq (.seq (.seq (.w4 164596695385572214 139970572612208426 143626831103463142 267865766224269294) (.w4 284928661087913178 143626831103467142 152912984053186826 152350012624405610)) (.seq (.w4 143486273999537810 154010692991258618 192603412653347110 56792084248334418) (.w4 39763007086464850 60451142987091910 247207981775390810 55520949916733966))) (.seq (.seq (.w4 284927226407620634 152350012624404950 139967501783336594 139126147698593510) (.w4 143626831100579910 247917878753595514 84655448287547686 284927226407623538)) (.seq (.w4 173178353598533298 16819021079577282 55525150371676170 144471681242957342) (.seq (.w4 142219391793958934 139967501779670370 81843378576756454 138419793135475194) (.w4 154784198357880818 276902749999927781 160093185865883606 41915522))))))))
def a14 : List (Nat × Nat) := [(1921,167636797871914217611531206912108883674994015956238341),(1625,11752077065909184910546128105433473692633444801230028849807365),(1729,21595669847067064486339784379393558610472987195344333186646021),(1186,1449261694261359515522553221969518541511450130665282754615478134759429),(449,1483630803974996721581801478272770667767032361111215521802),(1054,71635237948629465030295557),(1049,945843922678993697081580724303),(828,2596457949037837240222899035693066),(1662,579408229039460295878786793477),(1099,428365036767864635365551095813),(319,407438778859407751315452467414009205486183110177700138431882533158194597642219191216780738565)]
noncomputable def s15 := ReplayFast.carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s14,ReplayFast.get4 s14 0) p14).1 a14 = true := by
  simp only [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : ReplayFast.Good4 f s14) : ReplayFast.Good4 f s15 := ReplayFast.splice4 h ok14

def p15 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 131943768519148797 87472418628505594 60871049000847146 105347054601570666) (.w4 228208420847421174 143626831103463282 282675910986534894 144330685915661422)) (.seq (.w4 143486218165227462 65943074723103999 228490604582210858 212792058384134) (.w4 232572880696968446 144610984222068562 147006184376832022 59184269361483610))) (.seq (.seq (.w4 108158673451818430 60872260179920570 31177556508739946 30473946381750130) (.w4 146582189503746350 247807911474564958 135040912241792049 110693240929721250)) (.seq (.w4 106334733905629466 61715233395903486 84796937393211074 137714301890398566) (.w4 30470617694805234 136308503265218862 139967652111652194 143626831103463142)))) (.seq (.seq (.seq (.w4 269132403691163630 270429169209902786 175293242691359794 192603412546391042) (.w4 138419793134686290 77761488981790706 57070741625019875 220892382339334954)) (.seq (.w4 144891480004431538 139967652154118170 143626831103463142 98449981364178926) (.w4 72727959032891410 7248872087290665 55105390332939962 135323611262947974))) (.seq (.seq (.w4 61011567427651602 133216380140721034 79308145304343602 84656745372780582) (.w4 144049112402167482 142219658081800206 133352990159082850 143486342711676810)) (.seq (.w4 133494036803161898 138417284867889658 98449917065760754 106018728374766046) (.seq (.w4 154043372257086902 147005063424576414 21604134589598623 146582189503745742) (.w4 202912652689215326 236934939889831761 77765676581589554 140673310937123566)))))) (.seq (.seq (.seq (.seq (.w4 138280460098800542 233980603567378502 143626831026917030 271274649750445502) (.w4 137433217796218402 132364000879120210 184019229119677894 206959143361647906)) (.seq (.w4 41167448371954370 88876958726685802 140244909294157834 170082936209081898) (.w4 137712583699006682 144471436419862522 142219567879491610 147006184382730194))) (.seq (.seq (.w4 146582189503745882 136590111301767006 267897835834115730 271834465253885383) (.w4 273672393469271678 131380741203102034 82263658325412738 61433797066690250)) (.seq (.w4 73819069716045442 213152945648633890 136308305544939314 138279072876793802) (.seq (.w4 146582189503745742 138417284867887086 98449917065760754 269976192911739358) (.w4 103379938040940234 220047957284818810 261428180602127898 78999503832606))))) (.seq (.seq (.seq (.w4 81988484033351490 41594432665485370 144612173899695510 134197466624233494) (.w4 143486252521295942 148409487631257386 269168622072699386 77760174679854834)) (.seq (.w4 135323970991654342 55241321804008386 39905578381936534 152914483095996218) (.w4 143906454889107358 142078916298215430 143626831103463406 131945924431253290))) (.seq (.seq (.w4 253085718600162786 269164975653192546 134197466741278150 143486252521295942) (.w4 38634130674582983 30470690840449258 40294321295524454 290130454793486358)) (.seq (.w4 21745224256389198 260724372696928054 144330686130363874 139967780956344262) (.seq (.w4 143626831103463142 234013064923385838 43707315943971569 144893657474865134) (.w4 201611487095132186 132926993896767914 28218925143367006 142078899117690870))))))) (.seq (.seq (.seq (.seq (.seq (.w4 133493886557032398 493901917520014 266913592578481586 14996615088603939) (.w4 143905376932266386 142360305375318018 14250283936190422 165019891475617234)) (.seq (.w4 19777673729218458 269162110822581026 279576556070310398 52848410981372154) (.w4 14566950704579730 43278227272565886 774208663126758 3307453383376898))) (.seq (.seq (.w4 137009226964213170 144330690341441526 142078920593313802 143486218165227466) (.w4 59184496996454470 266917092843396542 94084306029416959 271279358006988610)) (.seq (.w4 135462892834459514 271838558333633386 57638579375637798 144893657392809294) (.w4 138279068581826338 146582305468128702 257237323194371934 202739659987816973)))) (.seq (.seq (.seq (.w4 158966053382463006 136308683562091762 140249127088362850 143626831103463250) (.w4 61434509124145134 139403641288465266 31174292309876350 215542523701300970)) (.seq (.w4 212839303290414 162905079481827330 142219653786573462 135883851165798282) (.w4 41592207826688506 138419793134421730 264488234085978098 42438105853133566))) (.seq (.seq (.w4 142641788939865774 103234815576802047 139405376459445394 184298801290609526) (.w4 56789262579210222 47078130816450566 192603412625035278 140249075540627538)) (.seq (.w4 143486252521295942 268459754926802239 44548266323418654 271413687406497546) (.seq (.w4 239469137871441730 774217253323470 143908293116501134 138279068581826338) (.w4 88877689101682322 134197466709692926 143626831103463314 5321015694397422)))))) (.seq (.seq (.seq (.seq (.w4 44684154744148501 143626946935988318 267895078504957586 132365860576723095) (.w4 11331964129969874 277890235944606562 132645145093545874 276764366232424394)) (.seq (.w4 77760466692802342 143626831103463242 181907903732092910 72655929217058510) (.w4 84658300165885642 175293088025874774 73819971691944530 137999612066465490))) (.seq (.seq (.w4 137714636757737362 5281785465079310 138279068581826338 59184269361483470) (.w4 88877689093426966 134197466709692926 143626831103463314 42440784838627310)) (.seq (.w4 93805790281928614 146582472927939174 196366840136011614 103239226314787846) (.seq (.w4 43699013996152335 98169361090806478 54538918631377646 158967204370516582) (.w4 34692866801602434 145031250917920494 138279068581826338 88884170199074450))))) (.seq (.seq (.seq (.w4 134197466709692926 143626831103463314 98169359893762030 138419793140977386) (.w4 30756102998953970 146582472976306042 84761045502594910 213012564568378898)) (.seq (.w4 131945868602186602 246962378391881510 142497658335730693 104610842451447790) (.w4 252416888063204202 71122543249122 152912498758320134 276765216510513054))) (.seq (.seq (.w4 142078654304948218 134197466620564834 267900949594048146 143626831103463314) (.w4 148836629523173358 247911596291986310 160377873576696682 81419787541486394)) (.seq (.w4 104219599904769942 84936923262551754 78886229192673642 147145517408524082) (.seq (.w4 245272630892365606 206959143368859105 40463241268758058 24559449779798026) (.w4 250708842 0 0 0))))))))
def a15 : List (Nat × Nat) := [(1652,319897496040326085183770260487164823715845),(319,19185131803943475748869),(743,4908927494351722001881729000939658),(1441,3509166381202347043385445311700997),(1662,6383136462686428954629),(200,1240281797047535187020801373832795349071571261599747800898986609590277),(142,32886909322686211745238898925000508717686417727493),(1151,37221304858480340889961720862145372165),(191,5679763020257895489158068614406149),(46,1361796007156157137190365831306),(665,477900774735398823167586476037),(387,611189505041239192663984745067423229681694),(246,11364063648048625901573),(440,11364005066065205223429),(1754,22107844034351198444261044196327623676143040864395),(1793,1277592810780863011858470379525),(37,4543688116254742039575359778054149),(1742,849337885094445247647409108491240512731249433702026496968926629314624),(1912,127121655571574036689961401940270439360055070783326888884109918214)]
noncomputable def s16 := ReplayFast.carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s15,ReplayFast.get4 s15 0) p15).1 a15 = true := by
  simp only [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : ReplayFast.Good4 f s15) : ReplayFast.Good4 f s16 := ReplayFast.splice4 h ok15

def p16 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 143908336259106529 142078903413051390 138419793139535818 160343398862622706) (.w4 152916897020972734 634532078747914 215541144947851266 60869915089636214)) (.seq (.w4 93949757536669514 64395615138944818 21323286539079522 133489668890755690) (.w4 144893657475125242 138280460104175394 136167688374521738 267900949594048146))) (.seq (.seq (.w4 143626831103463314 271561261262278638 137012139202254342 13159348279250670) (.w4 34699253412204222 9359801198646382 633329450681150 55100429697351682)) (.seq (.w4 137712583731648494 145034403553677322 147006184382336802 134197466615975770) (.w4 143626831103463282 6517397298155502 60870838545880070 87472418590493566)))) (.seq (.seq (.seq (.w4 180360019954933279 133353260683957798 160379117950568886 236934939766495562) (.w4 199500893896904986 68333602094386894 64531142788056770 77761622171520858)) (.seq (.w4 138419793136519606 39763006995238898 143908460696899526 154044278668692199) (.w4 98166981607098038 173184886120976250 144893653179892190 139967501783339034))) (.seq (.seq (.w4 181907247466090214 98447430086887318 138281722818791210 87470722109216098) (.w4 138419793136521074 98207728039038962 138278742201539445 143626831103463282)) (.seq (.w4 195840214951366638 233842387176461486 158266257128101846 163893407480351818) (.seq (.w4 84938581249034578 61574903922755290 6548994107442886 71118273714642) (.w4 181906199610988014 147145530241261086 136589827830517454 68332094389686046)))))) (.seq (.seq (.seq (.seq (.w4 128567455958240150 98447430086889106 59188289576568618 135886324946898802) (.w4 143486342715480570 136310135268642654 12462696020872851 237076510562256118)) (.seq (.w4 107877159814236210 170932811539353502 147146921865187890 139121676688232282) (.w4 146582275311863594 267898187937288030 155870060677732687 106331873397246890))) (.seq (.seq (.w4 60589372136428406 227930648154933622 138279068581826338 98447842476625694) (.w4 138419793133503658 227967722367422450 148837515416637789 162876081032728606)) (.seq (.w4 4015148029904206 107876648739739998 249743219454316446 192603601601236770) (.seq (.w4 12457761008062546 138419793133510078 140635228538867698 161078657693192522) (.w4 211860057033722 247914130305516798 61152352199052466 188098236688828090))))) (.seq (.seq (.seq (.w4 131241889081137486 68330694246075390 98447430086887274 139121676814321450) (.w4 192603412620705942 139967501779669078 143626831103463142 135883851167633390)) (.seq (.w4 242666776681191930 281554049209140818 142219658081800190 285240634518343662) (.w4 70375336778481 144049210938818658 133353110416199702 138419793130885002))) (.seq (.seq (.w4 242669911891447794 144471427711439674 131281037803982870 114353910275969213) (.w4 76076842899441334 22737185478871018 60590072328556386 137010618787502414)) (.seq (.w4 140668994433130410 163894021645208650 138279072876793634 253118342267473686) (.seq (.w4 24560583686950770 170085298511347714 133348931306331582 146582189503745994) (.w4 181239079482494814 134482682554683233 73821513740522082 86488536051944654))))))) (.seq (.seq (.seq (.seq (.seq (.w4 60589346367538870 199497973245479282 138279068581826338 64532208026062918) (.w4 81841862531944286 137009227128147151 115338449860239034 62001441531694854)) (.seq (.w4 71118251820574 144612014960873106 136167589597745174 170088979299501714) (.w4 139963593259031998 143626831103463142 104642614507048942 181200175723909630))) (.seq (.seq (.w4 5278585832152090 138280460098805182 138419793130885002 233980221315289074) (.w4 47921808604430487 259031648856769302 113229934494813210 186411371164276006)) (.seq (.w4 113789495657696286 60451752794982074 215121951933138630 144614609039332394) (.w4 192603610191171362 143488954063327066 107597200784428814 224162011976109918)))) (.seq (.seq (.seq (.w4 55240806582917101 215156857126719486 139119666547990325 107596187320786554) (.w4 39903744696323894 132510910144250954 59184449757319162 232147417120444182)) (.seq (.w4 134197466496700174 143486252521295942 33574337252204459 110276250152305254) (.w4 274510461773225638 77061190265148994 281549526665464818 3449247470391546))) (.seq (.seq (.w4 142078654304948218 135886264949347682 137717106420029946 134197466520166314) (.w4 146578255309642182 110307385351409502 77059893116212645 60732926099296338)) (.seq (.w4 194993647833384778 202173595165886358 61154740170457882 154045283517533798) (.seq (.w4 136308966964922198 138419793134687586 135604948965724146 124626388617759858) (.w4 144053248422644650 147145530348212002 138419793134423898 274200241768959986)))))) (.seq (.seq (.seq (.seq (.w4 109854038594357522 75648257621560326 142219391890032734 146582305466291554) (.w4 248230123939630942 142360361274773313 138419793139535830 129697168819851250)) (.seq (.w4 213992538674234418 4996372002970974 137008647390167054 158967255956786338) (.w4 134475690301522146 161215675553485722 144893640294862706 192603588710699034))) (.seq (.seq (.w4 179374140249673422 232150582423785290 143626831103463182 7990982102552558) (.w4 275959450636459633 88602686443298413 33994101488684770 132228718105792386)) (.seq (.w4 33570226877304850 275922840399843210 142221109774583590 138419793134423842) (.seq (.w4 53239803775750130 41029945033166630 160933453348541678 137436687999769950) (.w4 112098786269009222 158964958145087630 67347069454321046 43417710629163258))))) (.seq (.seq (.seq (.w4 41167096228814258 774200091411562 132363609946128402 38915107420180170) (.w4 276761153493337158 7952327400823546 29345452289497070 137996472439473282)) (.seq (.w4 30478370108412906 233976235578300870 144049211069630098 144752919986900998) (.w4 142078654305603606 139967652154118090 143626831103463142 238765848980721646))) (.seq (.seq (.w4 206356504579737394 146584435888556870 153616692087722274 72102003151950) (.w4 160089925997764422 144893661770223618 233980242780688326 146582189503742818)) (.seq (.w4 266913025518800734 276767093534525039 217510443361700950 65799231964254110) (.seq (.w4 142362268100659018 232150058432401290 137012654449954574 138278879544934550) (.w4 61314402 0 0 0))))))))
def a16 : List (Nat × Nat) := [(1912,445696197317859953166757781509),(1929,3914933427911195027863523903782917),(1927,5006838557689880623744603852605094488798535820),(362,737772385418623362709260275442532796743820),(1774,75441680612075829077676568925455876235),(767,82515570280094890262233093),(932,1272637119216559869699954016266),(1619,162609452016266967424057482),(1592,39216789846190549157846494220823437317),(1528,1282544570938085618095277703196),(1385,4471628843025407131067388550353828553080061982),(1520,851787377444042818316383993861),(1960,37910397391588310840331764797672392828542166073354),(1662,779191462730276869),(37,2854842513640214560165197915076383454555922544),(1466,23386869871737979565761922913189539225790770700426),(411,9371725180907182104581),(467,23295381041418483217418254776433377465167851880453)]
noncomputable def s17 := ReplayFast.carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s16,ReplayFast.get4 s16 0) p16).1 a16 = true := by
  simp only [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : ReplayFast.Good4 f s16) : ReplayFast.Good4 f s17 := ReplayFast.splice4 h ok16

def p17 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 138419793132848973 61961688353017842 135319857613047414 21470629767741454) (.w4 134904985105534834 117027316949127118 137012654449953774 138278879544934550)) (.seq (.w4 74243077536028002 57915484426538826 146585234631498182 74278588332445534) (.w4 152917828828726377 137009952934791230 144330686035198102 138280460104175394))) (.seq (.seq (.w4 135607654632853102 146582473059143586 2148255802134366 269019792917201506) (.w4 142501051451641654 232150870185152582 2464132259843854 40039826213896294)) (.seq (.w4 143486273999540474 77059213379211258 2466932638026214 40039826213897390) (.w4 143908374805548314 135604141427986438 143486166614084590 132649465917935686)))) (.seq (.seq (.seq (.w4 77060271075525811 135604596622166502 37225947283819502 282532000535875818) (.w4 55521048693769598 144893653180023622 117027291181420570 139964362247704482)) (.seq (.w4 143626831103463142 265889200993275886 231167679171205534 101547958554006862) (.w4 117027707840171890 132649049277271822 140815920939994874 138419793134685986))) (.seq (.seq (.w4 75757810502537202 154040666584320906 249179852946869394 28789142286044854) (.w4 3448972555386886 267480218766606430 191896589742186170 145034403553287510)) (.seq (.w4 139967652107194310 135607654687903462 134900303653571566 129973422118339762) (.seq (.w4 146582253977276322 266913025518800734 249179852913679703 101409686401388214) (.w4 33566928207413254 138557833257877602 88743432724352882 144193620745587134)))))) (.seq (.seq (.seq (.seq (.w4 139967652107194310 107457210776489702 42295732081331898 140811823573569334) (.w4 138419793132852578 264277964298326002 53276915394616389 188522832908715658)) (.seq (.w4 133912740228956890 76776494132698462 53693243986742974 24840959156356446) (.w4 29484514552381614 65796066515554102 144189948557987514 145034399258710022))) (.seq (.seq (.w4 142501051451510562 134197466520163682 135607654632853102 146582473059143586) (.w4 79131661932498782 60871461294901610 74047577588410 21466712671589714)) (.seq (.w4 192603593005666006 107456643748794202 64529906007871394 65798987188604746) (.w4 232150582423782242 138419698653138702 282535173460430834 70388108558446)))) (.seq (.seq (.seq (.w4 54678006772991366 493932028304118 143904457831816626 144471436419993598) (.w4 133353106121101326 233980371614502698 30471674254660586 138419793130885002)) (.seq (.w4 135604948965724146 118015026171647315 107456643790473090 217620777807318638) (.w4 178108001088772506 137010665998059686 137713601701680466 129973078521877482))) (.seq (.seq (.w4 232149766278022766 138280460098801422 140811428489793418 138419793139538426) (.w4 190072219901333490 68893262009537562 103937235827230658 98730593028212442)) (.seq (.w4 147145530396052410 89160486730534142 5423428176285366 38633868665624458) (.seq (.w4 633325184419026 143769922149352994 142078916298215418 267895619538456558) (.w4 353027019806703 61999057679221510 106470922932391802 140812077084252950))))))) (.seq (.seq (.seq (.seq (.seq (.w4 242705863980680998 29203907277819902 215543593162182682 10907217748099362) (.w4 142075707965375734 272820005710401542 170085298511348666 281686085095067594)) (.seq (.w4 136592873081472662 134197466520161998 143486252521295942 123499187306994118) (.w4 146019845072029382 80716614314332450 84657273829397246 105062603247257274))) (.seq (.seq (.w4 136310616190029070 117027441509733730 137010665876031270 138419793139535778) (.w4 118997198312280050 256777615606223658 60592709333224798 120122661325182746)) (.seq (.w4 215543593119188826 12597368861819170 133212149708558010 242706465275052986) (.w4 10907299265973906 170089851177861122 143905011757680278 145034403553415166)))) (.seq (.seq (.seq (.w4 192603593011040034 139967501779669078 267897380476882662 89160486730537414) (.w4 143489009892527926 57953043973345350 102107115903716681 171068498119695490)) (.seq (.w4 257063372646585010 146582563133660038 64390972312064086 49582626187709430) (.w4 184015758534313434 137715843611826394 259315889787046026 133353119005609986))) (.seq (.seq (.w4 117027389958197130 137011232927587774 57917756611039138 143486252521295942) (.w4 207944202551467211 111537047376302698 257060245930577670 107736512392531998)) (.seq (.w4 56795871446404034 31181950300651522 160093095760692842 214977129893663054) (.seq (.w4 150808063693754650 114491800168240730 68189170738988730 136312171013015458) (.w4 147145530348212170 134197466615975770 232154662621351722 140812038350505766)))))) (.seq (.seq (.seq (.seq (.w4 146579861631736314 259348385519701854 281690199669412941 271553935280767978) (.w4 142078916291791966 134197466615976018 57776147166727978 61154121825063366)) (.seq (.w4 259313531869791942 57917756572503898 140811145091026174 138419793133509114) (.w4 232154662645993458 77764700513996550 72102016621143 31178608825536414))) (.seq (.seq (.w4 237217239501311078 115200194930476650 84937163822796134 61011545947440826) (.w4 138280460165910810 136589827830517454 107741632134057214 140252047660355382)) (.seq (.w4 143626831103460974 68511886077923310 6826131110040609 98446931942245050) (.seq (.w4 134197466524487686 143486252521295942 49329982220832103 57774480579298850) (.w4 120548219487985198 135321682965235394 44687835700463962 65095299709341598))))) (.seq (.seq (.seq (.w4 64811595651026994 57917756634630042 137009909961787878 144893657475256322) (.w4 133352990159081250 117027389958197130 146582473059143586 232154662646124382)) (.seq (.w4 259347977564489327 68508858015093821 25127257341755657 207940697882697350) (.w4 134197466615976626 146582473059143586 138419853261473390 120549571336703986))) (.seq (.seq (.w4 147143631987082946 31175043972370487 137997310213948670 128287570207902794) (.w4 120402778917768198 259311332844440930 147006184382205954 232154662637342602)) (.seq (.w4 168396577503905390 117025938272096310 146582314145353634 136308640615174126) (.seq (.w4 158406044394298786 150804778019393938 60590982812341114 147144722827118274) (.w4 44692705045352238 148837661512630626 183210334 0))))))))
def a17 : List (Nat × Nat) := [(547,42540204804996500214015316933662089358),(1649,1013405032303714309),(756,22016321773333670965329490900052375807877652291660),(857,3914973047129907151936240425885701),(411,779191462729482245),(1842,10060706585677715612575521844887664),(486,628935803879871351607051558917),(1196,1059743473901041652229852782597),(1037,583966915687635930013537557232519652589680),(818,631420452581776470086417014789),(1059,10080988995583561902961774126448786),(1397,462437258235598863757225363427618439338890510725910394751343849288337673238777422624764018696)]
noncomputable def s18 := ReplayFast.carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s17,ReplayFast.get4 s17 0) p17).1 a17 = true := by
  simp only [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : ReplayFast.Good4 f s17) : ReplayFast.Good4 f s18 := ReplayFast.splice4 h ok17

def p18 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 145175171108246997 60871508578996910 136026280852915914 149118367784571070) (.w4 130116264169901258 142219391783208858 147146921870954446 117027316949127002)) (.seq (.w4 143489009892526562 143626831104774214 232154662551228154 118153971749324398) (.w4 120405098197490322 227927740439666214 208085515537814066 138279072876793634))) (.seq (.seq (.w4 89023546182798590 139123523615264674 143486252521295942 125333470144141911) (.w4 271554832868117718 160094031986362726 237216552129858838 134197354957180786)) (.seq (.w4 233980371614502698 232154662648877038 147602824055689314 158966508666952349) (.w4 48907954515674730 39899084442633594 147569258888368378 144330694636408582)))) (.seq (.seq (.seq (.w4 136308679275646986 133352990201417670 233980371614502698 143626831103463406) (.w4 120510978967412158 166710871598763538 177298021761879010 208929029878519081)) (.seq (.w4 74433988461122 211207242711742 44974254012960102 204142774267219842) (.w4 64110755784104554 128289176498802878 60590076561394694 142359648223037122))) (.seq (.seq (.w4 139967501787926482 232154662621351654 140667173422565858 233980371642946478) (.w4 143486029233459034 57917859601256518 249177413205921127 274931634878092246)) (.seq (.w4 143486205282029386 131945778476159046 44692705089658274 132788146114727762) (.seq (.w4 213432943165773826 145175179707749870 196682609412739758 83390795228711830) (.w4 61152296342849582 229336339439226038 142219305761181030 139967922690396110)))))) (.seq (.seq (.seq (.seq (.w4 136729186631225062 177263159442214514 138281722823381090 146582472968181090) (.w4 232154662646124382 86626540903958126 161500986053035714 229512149676398970)) (.seq (.w4 254110037252839865 100138693800694670 194715132190170863 125752878147506314) (.w4 81705037682248718 100138328803577886 130117217608208242 147145530348212002))) (.seq (.seq (.w4 140810573793529690 138419793139538426 109532634458165234 125190537886636494) (.w4 125333689243343754 61154937768315950 84656191452284602 147145465878484758)) (.seq (.w4 147565973234585318 98447430086888578 160090656341165866 139126092037295462) (.w4 138281722823380222 143626831100579910 257307151839597922 1619561544615506)))) (.seq (.seq (.seq (.w4 73824047643296098 140668994403239154 81703328380688882 144189802648112630) (.w4 147146921865187338 146582189503745882 131945774186041182 120687281843799662)) (.seq (.w4 271596313775381950 114633907695324101 170930281724709798 271555073428229090) (.w4 147146921865186662 117027316949127002 146582473059143586 232154662646124382))) (.seq (.seq (.w4 24667928979900014 152912339844662822 144330686038088518 138280460104175394) (.w4 138418891196403782 181312567395815410 163325956291362818 134475050491380982)) (.seq (.w4 204145849463801694 114354631868882274 112664282939460610 60870812759296918) (.seq (.w4 98452219180812646 41728719093962198 105349507030386586 144330724626860322) (.w4 142501051451641634 138279072834327906 267897380474654602 89018228886673862))))))) (.seq (.seq (.seq (.seq (.seq (.w4 146582473059143586 120686994160947038 124626569147682514 84655448336831350) (.w4 192603412624643862 143486342715478098 117590554663914750 93101570325907307)) (.seq (.w4 42436615625444118 213430765598343290 47784416722885930 775948145590582) (.w4 4011772212215810 44685224147353694 137994479586058082 73822475747004714))) (.seq (.seq (.w4 104219410928964538 85077660751432266 136308683570874726 147006184382599118) (.w4 150663984666578778 133210002080337710 1765220883435738 57915566090814626)) (.seq (.w4 134197466707991998 143489009892532030 120686779407732806 5426066274813803) (.w4 21186809727616182 208925113093263202 20338025254027710 353735664140422)))) (.seq (.seq (.seq (.w4 3589559719886870 35114009790185586 44966007897392374 142360305374924626) (.w4 89020032783028178 64532212405309346 57914749917664726 134197466707991998)) (.seq (.w4 143626831100579910 60871208054857003 76216155416238086 130115980670602018) (.w4 66748725715207978 28366620596047966 71861414207522 211207215711610))) (.seq (.seq (.w4 12463894202876902 196684610802353406 68470061544312078 144471436419993502) (.w4 192603601601236770 134197466615975770 57920561256271102 143489009892526562)) (.seq (.w4 120686779407732806 289427596266214435 49331725971954594 61009707701437986) (.seq (.w4 104783726705968238 181344370617158626 144330694636412734 138280460104175626) (.w4 117027316949126862 146582473059143586 232154662646124382 183983586111852642)))))) (.seq (.seq (.seq (.seq (.w4 137720022582625498 245658503607549958 134901639362449658 139967768073277434) (.w4 267900949598637798 139121504816667078 143626831103463522 289398958482198510)) (.seq (.w4 775570214028654 184014547353796622 137720022603334874 139967501785436162) (.w4 233980371614502630 143626831103463406 31210305638047166 140951465866759017))) (.seq (.seq (.w4 57774532248539558 289428322016104242 144187264116000110 133353192020185098) (.w4 267897977475108746 103233664400824774 64531142788056770 117027724970230646)) (.seq (.w4 146582314145353634 192603635957305326 99996606532390690 282676697951178402) (.w4 139123033903796174 143486252521295942 220750273512309922 148834710839694918)))) (.seq (.seq (.seq (.w4 165583683182334234 147146921865187338 143626831103463258 200660071198035950) (.w4 54403420919635089 211130004997686 3448190971871234 144189952853082206)) (.seq (.w4 139967501783339018 140671163539070398 200624345668849390 60450241017220586) (.w4 128570659980904122 51019197182839702 138275533704465134 81846346470987106))) (.seq (.seq (.w4 140811428447718758 139123102617770490 143626831103463522 137959631532134382) (.w4 200624341276893026 60450241017220586 60590132386532934 228207394372650690)) (.seq (.w4 81846346475047662 89020144456634226 192603601601236770 117027389958197082) (.seq (.w4 146582473059143586 64529906006171070 117062789082579830 152912305467759689) (.w4 281686085127704210 140245837061751170 31209489501457662 0))))))))
def a18 : List (Nat × Nat) := [(1259,23295381063201373557575422355503427374452791181388),(1397,3164365417939678273795791331115013),(1630,191584050508064521321777591799142770236847483257962542),(924,42374051305527314738906168285946159250),(610,39280889728595900595728031665748978939522432770053),(221,6957634387405916974638415054873289420045466384892358167295115333784879109)]
noncomputable def s19 := ReplayFast.carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s18,ReplayFast.get4 s18 0) p18).1 a18 = true := by
  simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : ReplayFast.Good4 f s18) : ReplayFast.Good4 f s19 := ReplayFast.splice4 h ok18

def p19 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 232154662541395565 144330686039661050 142501051451641798 146582189503745742) (.w4 234015637615742814 127022582069661885 60870838573403490 84656187042760378)) (.seq (.w4 117168028674361690 129130040829871914 27655764871517551 26670563798319895) (.w4 19777673736421782 37933724579598606 133493843608932342 47500223058611982))) (.seq (.seq (.w4 41729080010801166 70989380517938 140245562391724126 143486252521295942) (.w4 194151618320768418 138001433197216598 137435193271846134 134197466624233462)) (.seq (.w4 64532182248918274 233980380199062270 143626831103463334 26537087943020526) (.w4 46941705480504566 135604923112296390 88739213754338990 19211811949056630)))) (.seq (.seq (.seq (.w4 136312639354900170 141093552014168010 134197466523048442 143486252521295942) (.w4 123322430106829922 93383195551270602 121953287987334522 261560787594711558)) (.seq (.w4 41026182717440290 75928684694930714 59885624639950758 111259098474024754) (.w4 144612161023053494 117168312137748506 4997205404225450 43277540036509874))) (.seq (.seq (.w4 41732782067746026 494331661582386 134197466504437170 15693486232764422) (.w4 40468343654907914 21471089124114434 143486093615107986 143627015782993918)) (.seq (.w4 196258893644465447 19214543425703274 140949846733164314 59744461949836266) (.seq (.w4 135319977820884786 223562425972235018 15698545744219978 353078562325862) (.w4 4011127939858454 41728719247573086 144893653179895546 142782526428352538)))))) (.seq (.seq (.seq (.seq (.w4 33573031487278338 24984930839891850 267471611687928650 146582374069633634) (.w4 46412565638090590 200341225598816869 183980493757157366 88739213883969206)) (.seq (.w4 37511391962797422 141093552008529538 138419793139538426 56510986061189106) (.w4 138525806892355602 161642896006386626 133208627599049770 137716629805925170))) (.seq (.seq (.w4 1482040785572454 15551576218076330 211116970016870 152912498758583402) (.w4 38915266350875942 267471611660272458 143908108387811938 144893648885059582)) (.seq (.w4 142219567879491610 141093552014299086 139967712135551482 143626831103463142) (.w4 105348359112593390 136311801809408998 64390976611618902 233980380199062270)))) (.seq (.seq (.seq (.w4 146582275355773942 15591055688273758 105769559052325817 151790009116852798) (.w4 46269414385846562 114352905282457789 256778792408516314 208084845631441850)) (.seq (.w4 89157673510049570 192603412616907766 117168028666105942 141092727375464230) (.w4 138419793139538426 114071240191873010 155730912235949006 108161305099210838))) (.seq (.seq (.w4 105770551189768178 107176852372523938 195665549289132358 27659217911088466) (.w4 126034649345494610 73398459390040334 142782526430579046 111256006163500750)) (.seq (.w4 146582473059143594 190736666291933022 175294535471269866 71566861912837166) (.seq (.w4 264942533115189838 142219391918088146 135604789972637026 99012867027437350) (.w4 146582473059143594 208335415046377310 107737268212270370 192603412757024674))))))) (.seq (.seq (.seq (.seq (.seq (.w4 111257165804670810 146582473059143594 140781420635819870 286619344730787186) (.w4 99013004334927106 139407622730484826 146582189503742806 286651458260635486)) (.seq (.w4 65094290422829505 133213922362624926 89158932118445614 286331594863607810) (.w4 144893640427771070 33569960586711066 132512791464710026 137011340245929886))) (.seq (.seq (.w4 138281722823642370 146582472968181090 24532255254318942 30048181986854482) (.w4 208369301243629434 89163089544807714 58621461162822646 99012218496550566)) (.seq (.w4 144893657474862774 142641784639524890 139967652154118106 233980380204568294) (.w4 143626831103463222 106189657530273774 127021941996982338 162626297567970594)))) (.seq (.seq (.seq (.w4 29203031004093358 145034403543057206 138280460104699682 117168054437482190) (.w4 107736512501452714 138419793133504998 208050512685633522 247212843788864434)) (.seq (.w4 249321423582202618 142641604259021498 117168028666105942 107736512501452714) (.w4 138419793133504998 207345974840332274 76499188489358258 27092797713616706))) (.seq (.seq (.w4 24840177468245058 136308683565765134 140249127130828746 143486252521295942) (.w4 62703534334254778 84659949411306418 142219391695002482 141092907765272662)) (.seq (.w4 107739020678076922 38811083409526622 174870029492619173 38779536884439014) (.seq (.w4 71259976699570 238761310218424386 58618987261661094 136308683570876210) (.w4 276762235927074146 139964357901881170 89160486801182438 138419793133506466)))))) (.seq (.seq (.seq (.seq (.w4 179195831469412338 129126806719366222 271839421716303562 24700307554111738) (.w4 211997475276366 186830190501232642 144330686043588258 142078654305603606)) (.seq (.w4 233980380224230754 276764452061381562 137712558088195922 134197466534977490) (.w4 143626831103463314 775285676019694 243554961746366714 286616097689372322))) (.seq (.seq (.w4 142078899117694650 139967712135548622 143626831103463142 208053939979096046) (.w4 247212843788864434 162626297529699066 29203782832554806 38492882033770502)) (.seq (.w4 136308683570876418 139967652111781830 233980380204568294 146582275373074214) (.seq (.w4 132508728429580270 117593349717073314 98875629753145114 107738123020472406) (.w4 46091696232959574 633595728958574 24840933381832714 235246966102491910))))) (.seq (.seq (.seq (.w4 132371972318236482 56788455014604334 146437358808401002 145034403553415162) (.w4 142360309668187938 141093552060960726 107735189562661370 140808263205981878)) (.seq (.w4 33574637798097510 137994522651723570 140249002527757290 143486252521295942) (.w4 71118367398827 28927903993369494 144896848625469730 138279072824365082))) (.seq (.seq (.w4 233980380204568270 64391496304231354 107735189562658518 140253653867106210) (.w4 143486342629887798 249288881696477022 28925683495274066 145034403543057698)) (.seq (.w4 138280460104699682 117168054437482190 146582275490647978 249356023846473566) (.seq (.w4 121250682811778981 129133932178510106 39760073622101550 208369460181008386) (.w4 144330685924842410 138280460104175394 139964456736985002 249214985636613862))))))))
def a19 : List (Nat × Nat) := [(1662,95116145352709),(1371,347130056003663803843704766746316992913532),(197,103970904385645184805183529),(1177,10478164997470484144133),(1148,14094456456995912138814),(329,58034822432918990506565637),(328,181107458641635869869477735026203030736929876269957136),(860,596741809212171447189578579973),(1136,329432548151972691092048968776366379114572),(1223,329432547867986769594260481373143223640140),(1040,85740094217220191037964294055635582981),(1473,581898317058976401512073379979),(2036,58034822432918990573920261),(1770,812253969880566712682646111262636940263304843266111651106653124820997)]
noncomputable def s20 := ReplayFast.carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s19,ReplayFast.get4 s19 0) p19).1 a19 = true := by
  simp only [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : ReplayFast.Good4 f s19) : ReplayFast.Good4 f s20 := ReplayFast.splice4 h ok19

def p20 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 21607501677665193 46377183694364626 143626831100579910 243971651040746411) (.w4 147145203918244186 64390976607031130 111256006181981174 146582473059143594)) (.seq (.w4 162594429955805022 208080378865451706 243972501293570802 144052423699532890) (.w4 142219391793958934 133352990159082850 141092907761471370 21044483028883962))) (.seq (.seq (.w4 286612554444246006 146579509441400722 249215290648236014 243973819848529689) (.w4 30051656519191642 138559345315349342 133630904490463138 46377183623716818)) (.seq (.w4 138279072876793634 117168054437482190 146582374274895786 46412565638090590) (.w4 106050561665993657 160796078753779222 217798262060290238 110975085265491742)))) (.seq (.seq (.seq (.w4 64532122093162270 106330653641840415 151930751002414590 117165928390530846) (.w4 151965286733909074 137434385834253505 12743238853791542 165722445097795954)) (.seq (.w4 633604354283690 179370811653161806 145034403553149790 139964456698449698) (.w4 130537299760451302 143489009892793790 29805546302279750 5560288333077481))) (.seq (.seq (.w4 211464555335188910 15698825016967458 14566950845875558 3588808101265418) (.w4 1483522509308018 38914785492405946 6263052318081866 33988118594912398)) (.seq (.w4 276764452130463154 151930196834060762 143908147057594186 145034403553415166) (.seq (.w4 142360309668187938 138280460104830934 33569964967137194 146582189503745938) (.w4 267898187937288030 29809308691531046 5560288333077481 211464555335188910)))))) (.seq (.seq (.seq (.seq (.w4 15698825016967458 14566950845875558 3588808101265418 1483522509308018) (.w4 143904951805480634 145034403553415166 142641788939997126 139964456643399642)) (.seq (.w4 11329601894154382 267471611687928650 33992190119190202 146582472971849570) (.w4 216145743280934750 5560288333077481 142360004618944942 132262433534054358))) (.seq (.seq (.w4 281124303394506413 137999642135167782 136167615365448634 141090747517439614) (.w4 57351714073811450 276768433436559026 138419793136517730 38386203769638898)) (.seq (.w4 139408653478075829 272827199674588650 77617895271763642 15696265201391482) (.w4 70392366826854 282530608808788070 133918315258122490 144049211064779718)))) (.seq (.seq (.seq (.w4 142078654304948226 33570110957490122 267897195791060874 137714653991994662) (.w4 5000207586365354 38914819628007602 21470913276477454 143626831103463314)) (.seq (.w4 60592837052174318 228912108330879914 133353256503937370 64531417721801986) (.w4 7674373292395262 137714911646255578 141093552060960546 138419793139538426))) (.seq (.seq (.w4 29767394228375538 65374541367640911 130538493729771810 152911287577644671) (.w4 21470857441514854 179374140245872438 143904990352311134 142078654304948222)) (.seq (.w4 139967652154118098 267897195796696806 143489009892787494 29805546302279750) (.seq (.w4 140674109815592721 117168179040554786 146582473059143594 207838469071767338) (.w4 40463284372833421 41870938239598594 207803018545004594 132647412899054850))))))) (.seq (.seq (.seq (.seq (.seq (.w4 45392180193595386 44268719847968586 139963713623886930 67347739463978726) (.w4 276768433436558942 143489009892786790 267898192227405894 28365057101956363)) (.seq (.w4 14994235714639086 169379158672609954 50321793353712178 52848410803242150) (.w4 352464521987450 3588808100741142 189362391517036658 43278162924732458))) (.seq (.seq (.w4 4996371973211218 143908469401518094 142078903413051394 33569964967136974) (.w4 276761686167457674 140245815662805606 143486252521295942 113651455580472587)) (.seq (.w4 73537186705771522 99011200532154406 10351680907972426 139967918442090274) (.w4 107600950362181350 143626831103463250 73505933255970798 253686196961480210)))) (.seq (.seq (.seq (.w4 6829970902943910 141093427457887922 107598283189721594 125995858280386398) (.w4 105908823512784234 253682791003260970 134334858328869030 189366424507056946)) (.seq (.w4 56789631841275482 136308683570873150 33569466661803362 141092718782910346) (.w4 107594469382887930 143626831103463250 264942167074770926 73538569746454558))) (.seq (.seq (.w4 231977195629645058 61152313670961198 194432149536317094 113651064738483338) (.w4 129274012393080726 64390787613397074 217265875005148146 28358618955059869)) (.seq (.w4 172757322297706078 137718261786805886 70637215489150 136304319796024582) (.seq (.w4 134197466620564834 46381178101239722 29770275922058938 137994492586954642) (.w4 143486252521295942 137712558088160663 137994642914218782 139967652154117922)))))) (.seq (.seq (.seq (.seq (.w4 110975789612207846 233980380138642878 138419793048178486 113611874133020658) (.w4 176702773663305234 136872058722389106 242288165463589662 24841345716392462)) (.seq (.w4 286195564528599046 145034377777447774 33569466665865170 267897195791060874) (.w4 276767411365283110 140245815662805606 138419793048178486 21639924419071986))) (.seq (.seq (.w4 225258731865448065 57076501214986246 160090677625821410 21607248266467358) (.w4 45392021192117946 267897195693805474 142219391690147110 134197466620564834)) (.seq (.w4 140252047660616962 143486252521295942 107602187200136123 138280460098803266) (.seq (.w4 141092727307963650 138419793139538426 73221962963947506 132506838581190274) (.w4 225399305203189546 84655852057200314 236931761547970258 65234147382730370))))) (.seq (.seq (.seq (.w4 64532208029339594 111258239518968574 138281722823642370 192603477048234054) (.w4 248861386414821362 185428596706709246 267895658125264118 83955660696521078)) (.seq (.w4 225675356581991590 136870916261090610 150382591302635002 72978067929761802) (.w4 113930714236127266 72833903035354150 142641788813641426 134197264765358162))) (.seq (.seq (.w4 140670141180743350 141092907740107550 136310135263664634 143626831103463250) (.w4 197815032175366126 105067980566892450 175295497522318794 147004715477568726)) (.seq (.w4 87613113156440150 117167354387828638 192603472837545898 138419793139535650) (.seq (.w4 188629443783102450 185425942435663442 140809684867286174 84659687555928626) (.w4 197420875626383034 0 0 0))))))))
def a20 : List (Nat × Nat) := [(1733,596740298054955483944603222021),(1079,23112693358533515006991797711627862079179171266636),(763,2821373700992860718626928431590694408084930636),(927,42041744306577156761676390936196825233),(238,864786243928842245),(540,52896887897748192044670981),(517,29246525160318151876994300985549004805),(1402,42820272817567660317270305115670860280195951150431720954352464698021507134004793582621248253694639007282876016230601263241297925)]
noncomputable def s21 := ReplayFast.carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s20,ReplayFast.get4 s20 0) p20).1 a20 = true := by
  simp only [s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : ReplayFast.Good4 f s20) : ReplayFast.Good4 f s21 := ReplayFast.splice4 h ok20

def p21 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 77343425505333057 142358192240658598 132508625345646550 87613113125242666) (.w4 117167354387828638 192603472837545898 139121328797585186 143626831103460282)) (.seq (.w4 123784042398846958 267894193743138086 106334038143340734 61716028007717766) (.w4 84656199979566778 145173212642220822 140669441169491990 136308284085572382))) (.seq (.seq (.w4 133352990159082850 33570136678534402 141092727340076726 138419793139538426) (.w4 253402732306206706 776734277829966 255799075955871650 65939806153147638)) (.seq (.w4 200340684527964710 29345108649509686 137994136018944006 143765257993785946) (.w4 145034403553153018 142501051451641634 139967501779670370 132511485801074406)))) (.seq (.seq (.seq (.w4 13582192105556242 146580415679500178 163506155949723486 87331908846820377) (.w4 84659339593976254 133349184833259194 140248482831339402 141092353616973682)) (.seq (.w4 146580415679502842 163506155949723486 140816479453907965 87752489147768506) (.w4 105769962893283030 134197466615974246 33570136678534402 233980380187659958))) (.seq (.seq (.w4 138419793076752182 163474768328593394 229053558933851071 87752489147898046) (.w4 134197466624495318 132511485801073922 165300391300237098 136308477456882566)) (.seq (.w4 60589402176163698 140247228703509438 143486252521295942 150803996429294999) (.seq (.w4 158970464313349526 222866422202435778 81419933402465110 140673147619182314) (.w4 106894419577344986 228912804096446206 33707004518929634 128289786374721362)))))) (.seq (.seq (.seq (.seq (.w4 62701731586313394 163474768293463738 142500866770798866 138279072834327906) (.w4 117168054437482190 132505369765810066 141092727340074794 146580415679502842)) (.seq (.w4 163506155949723486 147143640569027057 129273139482824398 206954526225666470) (.w4 40463284435885502 70375213703070 281545446389779454 139967772368375806))) (.seq (.seq (.w4 132508625330573030 140669441168575230 139124885054231938 138281722823639994) (.w4 138419793139535650 200341237502152690 257338499646031162 41729698291582194)) (.seq (.w4 263539122564694402 133211977786921182 143769432549560882 133353179134889982) (.w4 140248482831339402 76072793710333622 61435790055509918 141092353737952190)))) (.seq (.seq (.seq (.w4 33570136608020986 138419698653138778 266912806521081842 140808559590151719) (.w4 117873683199365618 115480162352041754 81844911940635562 115621196277944602)) (.seq (.w4 60589333505969330 61435790060882278 147145530303384510 99010792431095042) (.w4 193729445611769654 33570136727294502 136308477495414698 143626831103463406))) (.seq (.seq (.w4 197809746184014591 114774963171955574 127019442326013626 158967294753837982) (.w4 1625265061567934 139406798121934750 41170635484758462 29063208358576542)) (.seq (.w4 108016024460394506 138556158220763238 87330143670833058 140670141245098430) (.seq (.w4 76072793758963074 144049211059145818 142078654305079302 192603610191171530) (.w4 133352990159081554 141092907761471370 33570136678537722 143486252521295942))))))) (.seq (.seq (.seq (.seq (.seq (.w4 285487147324644770 49329973635521950 38915236276936102 496710820495382) (.w4 267478419178061938 274931385991503898 144471432124894886 233980144004960206)) (.seq (.w4 76072815109805034 146582374181965706 281584908679843678 84661714642864537) (.w4 162627556061286822 143904835637416422 117168028672397310 87611584242585514))) (.seq (.seq (.w4 137994131811665726 76072815109805034 146582374181965706 289184733051031390) (.w4 192607368265277121 139120998038179674 30334402804908986 134197466562629450)) (.seq (.w4 143626831103463314 50040128426577902 57077506320303042 281549526874783750) (.w4 134197466626723858 192605164967759762 233980380126711666 146582472968179546)))) (.seq (.seq (.seq (.w4 235778430706716510 38633473547764090 215992007328414 137016769182240382) (.w4 133352990201417506 179374140342210474 139965753727451998 140810535142231782)) (.seq (.w4 146579118601346286 289184733051031390 56088585799139413 144748612053310546) (.w4 131945744120090646 161220180016599494 33852045316522818 133353166249726406))) (.seq (.seq (.w4 139967634823119802 76077002805284582 143486252521295942 103939400677757191) (.w4 53237840960626418 46519892595773222 36947728933133662 254671264815973410)) (.seq (.w4 255087387157660470 43417710629163834 267473041884251366 16819021067650402) (.seq (.w4 351863048962182 25122412618121230 162622917289640642 143908469269793530) (.w4 144471436419993598 145034403553808398 142501051451641798 33569466657214422)))))) (.seq (.seq (.seq (.seq (.w4 139967634823123946 76077002805284582 141093629333802582 138419793139538426) (.w4 229719533341970418 127297825006881862 153337434290199914 140810535121395738)) (.seq (.w4 137996682968898798 76072815109805034 140671399671041930 33570136727295362) (.w4 136308477495414698 143626831103463406 85784208768146671 29175935200861550))) (.seq (.seq (.w4 8515492079535698 230883914956738238 158264680961348982 142501133058514286) (.w4 254105737981398998 138278742121975942 137996532698385222 143486252521295942)) (.seq (.w4 137016537127095415 33570136629512638 143486252521295942 179378014289299903) (.w4 139965753727451998 128847479264841446 104359491385493202 260580461329712834)))) (.seq (.seq (.seq (.w4 193729445622648918 141090356555486562 143486029182867962 128884738104430662) (.w4 50036242338353641 140813219446332862 137014303673751106 128850056257405890)) (.seq (.w4 254104178888870334 60592030721574802 260582415542063598 144893661816098718) (.w4 147146921865187354 139126147753774938 30334402804908986 134197466562629450))) (.seq (.seq (.w4 143626831103463314 173182866626678766 266913055465472830 179652106243838875) (.w4 135325874757239794 274935363040382878 162625185239469878 8796842529850590)) (.seq (.w4 160089926108250114 142219391793958910 117168028666107234 137712558139051946) (.seq (.w4 140249002527754354 260577952978112542 138419793037168498 79130686974791666) (.w4 60591781635623358 132365538616871846 183490681849975902 0))))))))
def a21 : List (Nat × Nat) := [(751,748661420531296600727136419087299936092298),(540,864786246747971589),(623,7084346956553986367493),(1851,864786245472903173),(1254,85406671571838653038915946223466020874),(240,9371999937321983959045),(1303,159038419747581680776612737632112875163827944017314073664444081265388059841550228478869994051538266439685)]
noncomputable def s22 := ReplayFast.carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s21,ReplayFast.get4 s21 0) p21).1 a21 = true := by
  simp only [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : ReplayFast.Good4 f s21) : ReplayFast.Good4 f s22 := ReplayFast.splice4 h ok21

def p22 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 24563654783079517 142219391793955066 117168178998220130 81700068565782442) (.w4 139120040273452270 30334402804908986 134197466562629450 143626831103463314)) (.seq (.w4 86772462535806958 274234566038193866 132367724606064390 39763625444315386) (.w4 247346137947636542 144330685943974726 136308683570876426 147006184382336966))) (.seq (.seq (.w4 145174788848816214 260577463368222494 179374140155563890 139965753727451998) (.w4 138419793136520934 33890695860654066 87752922918755377 28644745510325938)) (.seq (.w4 29204242326426426 144471436419727838 142219567887618070 145174788848817506) (.w4 139121010917574430 30334402804908986 134197466562629450 105346388889636754)))) (.seq (.seq (.seq (.w4 143626831209628610 135325873680391586 142641793263146274 135325873746448370) (.w4 276764452172799066 140811935252548030 60590072339695818 172477831548307190)) (.seq (.w4 24560029751773946 105345108852932858 64108419235513282 30334402804915438) (.w4 33570136618766154 142219658081013650 141092907761471370 138419793139538426))) (.seq (.seq (.w4 255938944914001906 193728771292597158 118609015928064438 140809637410052237) (.w4 203863137539261602 247068842096529250 244256433154759638 117168028616166922)) (.seq (.w4 138419793223815082 134623364288286706 81843129494999022 65661604054734779) (.seq (.w4 62701190473912602 140673641575417526 142219391735106858 233980380224230754) (.w4 146582339790375350 140249285999005534 64113491589629623 2992586246265166)))))) (.seq (.seq (.seq (.seq (.w4 131802648689706146 146582472973946830 125997228374953822 162486002462559874) (.w4 228354132024300918 104360483366048258 161498576489351582 233699601034446546)) (.seq (.w4 84657458485335426 99995830223308474 142219391788452278 134197415089214818) (.w4 233980380187266306 140249015525121470 143626831103463250 18796916911083502))) (.seq (.seq (.w4 497050253860570 44548339297881802 271836548292740506 145034403553808838) (.w4 134197466615975882 267898192227405894 143486149438545138 54541962822651642)) (.seq (.w4 1759309951371402 142501051446789282 143626831103463406 161499328130748911) (.w4 192603412748373598 141092340829589586 134623364288289274 146582305340592018)))) (.seq (.seq (.seq (.w4 277362784029183838 136308554808628141 138419793134687586 238096925993668594) (.w4 238058125164609613 129411180785766198 192603601601236770 141092340829589586)) (.seq (.w4 134623364288289274 138419793134423954 146409438406184946 19492719941457094) (.w4 28926396556707218 57217054102717418 40039821879870274 277327513766397038))) (.seq (.seq (.w4 144893648884795062 267897904466038726 143486149438545138 24563654601408606) (.w4 145034364893204550 246927193955796663 277857234549151418 140812781279969814)) (.seq (.w4 130676297725183582 102249889280499246 144893661807843022 134197466624233498) (.seq (.w4 146585234636606194 260724372782255966 133634624043159282 201044152934241415) (.w4 6550669147836258 60870838545876894 192604894349953918 233980380204568410))))))) (.seq (.seq (.seq (.seq (.seq (.w4 133634525264809966 184898258469848870 139122059066152453 271418493454193798) (.w4 12881661463168806 60450803808010614 117168179040554786 267900949598898930)) (.seq (.w4 162626447854869746 146582305472578234 60486314473623390 198407726035834373) (.w4 184862984004506421 137438440408158066 276760672442191670 148551792810200766))) (.seq (.seq (.w4 6829979456966406 138279068581826338 98590186278162314 260724372866404266) (.w4 8800471871983346 138419793028780558 105730884024209394 205414660113503238)) (.seq (.w4 133352990201417506 98590186278162314 138419793223815082 134623364288286706) (.w4 180392872140803986 133632957728362293 61433797106799622 776308965181030)))) (.seq (.seq (.seq (.w4 163750393433496038 144049211064260478 140252047660617674 143486342714951466) (.w4 140779131418251102 139122703251349174 81705561649120410 270145808844259342)) (.seq (.w4 282672609141393886 142360309670416382 139967652154118098 267896817818078950) (.w4 111257067036679410 233274639716518258 143489009892788010 140249290289123398))) (.seq (.seq (.w4 154044669420800371 85080104675774794 60590991339883466 233274639727658706) (.w4 138279072876793634 146582473059143594 143626831027048338 24421152026560551)) (.seq (.w4 140811978245084950 1485180366422106 155874170853724734 140672060998353378) (.seq (.w4 137009317394186246 211601053691349154 143905926660032298 136308679275515902) (.w4 147145392862465994 134197466615975770 233980380187266306 140249015525121470)))))) (.seq (.seq (.seq (.seq (.w4 24563654555799534 145034364893204550 28781325475284663 144467927313220398) (.w4 139967501785960470 143626831103463142 77761642590343150 138419793074259198)) (.seq (.w4 134623364288286706 102494316927586194 84657780659523286 192603412610616098) (.w4 98590718857908306 138000247846932370 143486252521295942 271837128210029671))) (.seq (.seq (.w4 61716552125453318 233274639728182994 152913521052026998 211598820221847126) (.w4 60452560320137002 142501042863673338 141093427457888214 134623364288289274)) (.seq (.w4 8796194087571346 138419793028780558 139085668764422130 60595295039069742) (.seq (.w4 60873965366348662 76217546955622378 147006184376831826 267897904466038618) (.w4 111257264605175026 146582473059143594 263644698214207326 68332347860523402))))) (.seq (.seq (.seq (.w4 51024613112618710 138280460098805278 233980380187266306 134623364288286790) (.w4 143626831027048430 140247280198291194 73961031298224587 137438440423363022)) (.seq (.w4 35114065631314266 77762352266157614 44966991309244894 57073718260207290) (.w4 64531533592855662 190353910612164614 52288939815014066 143904182783247034))) (.seq (.seq (.w4 142501042864328710 98590705974579158 138419793223815082 134623364288286706) (.w4 140774518623244178 242710695817583382 144893640284245650 139967501783339034)) (.seq (.w4 134623364288286438 60446753433129210 88880115634868166 143626831103463222) (.seq (.w4 164281643430383598 6833230717714906 144468404216074058 139967501785960470) (.w4 143626831103463142 140249015525121470 190383528594051054 0))))))))
def a22 : List (Nat × Nat) := [(1225,7058981739165777566387557690982405),(996,105564727042053),(842,2821373699995574638420513805379057330198560814),(445,49145691263958993589480574592544222815526769246218),(463,5517248739267081854863746433024005),(601,23386869871735818982041763576316523195552479977502),(1147,673482906943941025746328485893),(1503,19111606046324575911941),(1817,9087193018892723891319194691813381),(429,2323952523196989445),(1352,157179320581995527611342853)]
noncomputable def s23 := ReplayFast.carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s22,ReplayFast.get4 s22 0) p22).1 a22 = true := by
  simp only [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : ReplayFast.Good4 f s22) : ReplayFast.Good4 f s23 := ReplayFast.splice4 h ok22

def p23 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 190384482061194529 84657780652446189 136312553321990946 139967652111652194) (.w4 233980380187266790 140249015525121470 142075707965376078 146582305471533062)) (.seq (.w4 28820379593674590 136307751687098557 233980380224229462 143626831103463406) (.w4 154606926680657810 60871405483264390 118156420895146298 133352990153179798))) (.seq (.seq (.w4 129412366199361266 143489009892790162 23331621837934662 265929147313101889) (.w4 75367568663843330 75403161042096198 278174575839744561 75366782666608142)) (.seq (.w4 138280460098801246 141093612102946050 146582339825768954 75404488239288158) (.w4 120825047299068697 60870838523332010 102811885698485106 58058476832885354)))) (.seq (.seq (.seq (.w4 113505851789086514 65234125956783830 142219391914941518 138280460104568782) (.w4 98590186278162314 260724372866404266 152915397877108466 143908486464603242)) (.seq (.w4 28785062036965814 143626831103463250 140776850787471342 160092880922812118) (.w4 76921316157623138 132367784781481766 87471400613774134 144467910247125818))) (.seq (.seq (.w4 192603593013792790 134197466615975770 233980380187266306 140249015525121470) (.w4 152913014144565726 142076339183223914 137993212693123078 143626831103464738)) (.seq (.w4 272785312152883182 132508350569578970 144893640338113326 139967501783339034) (.seq (.w4 143626831103463142 190384482061193198 143486265546968993 134901265731620934) (.w4 26955529625767606 102811073940885314 260724372782520026 24704392045465330)))))) (.seq (.seq (.seq (.seq (.w4 84657780652445722 98590559943854882 138278862461931434 132508505141743698) (.w4 7252320848911250 217563772157954 143626831103464738 188663955770019822)) (.seq (.w4 60870812815007458 192603412586236786 129411129276436314 143489009892790162) (.w4 16716959885234246 6271655209927469 137008823238197262 248334358446018230))) (.seq (.seq (.w4 147006184376831826 206954697909145434 8941170709169278 212611867023230) (.w4 133353170545218850 16684532884639326 142075707965382190 260724372782518278)) (.seq (.w4 134197466622398194 143486252521295942 248368327263585870 140811922368959853) (.w4 6834665338247922 144893640414010258 138278922500509722 233980380220428170)))) (.seq (.seq (.seq (.w4 267898192227405894 56791856611663090 60446753433129210 143908460696899526) (.w4 248372291518535550 65660306891808121 136306557442658594 98590718857909602)) (.seq (.w4 152915398042128298 143908486464603242 140249152802721458 211602818805600082) (.w4 28925657875546118 142219640998269754 145034403434663630 139965276857893694))) (.seq (.seq (.w4 143626831103463142 172018696419610606 51021026816626806 103092067850847930) (.w4 93100986116803454 75369810572152706 192603412616908418 98590718838247258)) (.seq (.w4 24704392258981802 140249152802721458 211602818805600082 28925657875546118) (.seq (.w4 142219640998269754 145034403434663630 139965276857893694 143626831103463142) (.w4 277717828689268718 75338217982985458 248335595576430174 71582125330682))))))) (.seq (.seq (.seq (.seq (.seq (.w4 142078899117688502 138419793223815082 134623364288286706 140915256111599506) (.w4 139400673429619454 137711746200829966 132788146116034646 87475270543935446)) (.seq (.w4 139967780956344314 134623364288286438 84657780411926198 98590559943854882) (.w4 138278862461931434 146582253977276498 248370861427986270 133771715098512229))) (.seq (.seq (.w4 289571584946931830 24981919988784542 3448083497287942 21752388267220402) (.w4 84657780627672946 153757069808831266 136308683570614274 147006184382861270)) (.seq (.w4 60449759997398874 16684532884639326 138419793137042590 140249015525121470) (.w4 206954697821720558 144471371995350142 84657779329437682 197107063658711842)))) (.seq (.seq (.seq (.w4 147006184376836190 260724372740312922 141093612131651314 138419793139538426) (.w4 40468343689907962 143627015782993918 42434167545045087 138560358716867922)) (.seq (.w4 30614657969883762 84655925098123082 142360129281920698 138279068581826522) (.w4 260724372773474186 70584044570609334 134618077029538094 98587119667055390))) (.seq (.seq (.w4 146585234636607378 22909405082750814 162344955659620217 216627435995258) (.w4 145034394870939694 260724372773474186 137997198419365618 143486252521295942)) (.seq (.w4 34835369618871319 137712566739210106 137998628640458914 70583902839833226) (.seq (.w4 87471405093292898 10907376809873266 98590718854107018 140248856499652278) (.w4 146582473059143594 10942848807014238 139400613299163009 134056651845211746)))))) (.seq (.seq (.seq (.seq (.w4 102530397864134830 142641788942618638 141093281390464754 138419793139538426) (.w4 24558874269650930 137395195402062302 134060740685922426 146582472976306194)) (.seq (.w4 137684732035534686 160374420354965554 492926978432546 139123269996191450) (.w4 7252084584811286 44692779122231774 139967780956344266 233980380187266790))) (.seq (.seq (.w4 267898192227405894 143486149438545138 277922104604557786 22873894309793649) (.w4 138000913528850790 10907157498109658 138279068581826338 134623364288285426)) (.seq (.w4 141093612131651490 138419793139538426 195097677181816818 170926961675541982) (.seq (.w4 22877188526903154 136308305572202854 138279072834327906 134623364288285426) (.w4 141093612131651374 138419793139538426 11049750528987122 118718794245837130))))) (.seq (.seq (.seq (.w4 21747964317341058 12456549979586646 142360129153994550 141093552060960722) (.w4 143626831103465978 140249015525121470 11049750489927662 21750900881985866)) (.seq (.w4 142501051446789290 143626831103463406 5701262005011627 132790173345191022) (.w4 137434360008474826 88880618084436130 139123270247056554 11051996770405142))) (.seq (.seq (.w4 5982140092059474 24699701947203686 211116970016782 39900299903960182) (.w4 16677725361082618 139967768073277434 233980380187266790 140249015525121470)) (.seq (.w4 146582472972371638 265607158966062942 41589454933139210 41455331623899386) (.seq (.w4 49189347798353014 211121267999386 257340239120367618 143905449823375998) (.w4 37851134 0 0 0))))))))
def a23 : List (Nat × Nat) := [(165,413825731172335302924310682082296012849157),(2057,3167089696580407922761122662172866105401548805),(118,2022256432032669701),(1973,14094456449848952234063),(429,95115473813509),(51,1277631196574054826773259214853),(1928,6288309606533714235334161672167429),(298,673482906944013093235971055621),(77,1148549857985585157),(288,3855428253584631233695939468239841524618907808524999877033904245312694936911495626758)]
noncomputable def s24 := ReplayFast.carry4 6 s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s23,ReplayFast.get4 s23 0) p23).1 a23 = true := by
  simp only [s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : ReplayFast.Good4 f s23) : ReplayFast.Good4 f s24 := ReplayFast.splice4 h ok23

def p24 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 144471436419990657 142501051451641798 233980169772404430 140808190108567162) (.w4 267898192227405894 143486149438545138 7115623754735010 29348192420823850)) (.seq (.w4 18824212598660735 139402820899117153 278309205737410370 139127114120101962) (.w4 274653312399508450 637461198340630 161781821064937478 261425676436571746))) (.seq (.seq (.w4 44544941963548310 152915397862956758 17241568575297274 144330690341438602) (.w4 134197466624233414 160090673324429226 260724372779630902 40606976736562930)) (.seq (.w4 5985722103173190 49195893339390618 144189965821874162 71989154853654222) (.w4 118573290394688630 139121676741838678 142219391784125418 139967652111783266)))) (.seq (.seq (.seq (.w4 140252047660617446 40606976616108486 143486252521295942 274650739834259895) (.w4 211623857555014 277749726231463022 144752915691802618 133353110413447190)) (.seq (.w4 58337533736718218 146582391247016390 260724372782255966 40607144240287474) (.w4 492583402505347 40639188914079310 239613951515500121 137713597403564194))) (.seq (.seq (.w4 282675284785041206 139124292452287274 136308683570876426 192603601601236938) (.w4 134197466615975770 138419793223815082 134623364288286706 3730782595780498)) (.seq (.w4 142075720850276842 29348158059778054 134057350716038562 77761544705081818) (.seq (.w4 50458592231231910 144608639185912010 142782535020908566 98590705974578894) (.w4 136165364890144682 23714891743431138 2041705073279678 142364596040827370)))))) (.seq (.seq (.seq (.seq (.w4 140249015525121470 142075720850276458 146582442910486534 33183241732689758) (.w4 243968751755136841 2041705170010918 142360017519714146 146582189503746002)) (.seq (.w4 260724372782255966 40605482013626098 40185219410890642 143908460696899526) (.w4 17242096818258246 166813157206720518 84796314623215510 76916325411132390))) (.seq (.seq (.w4 140247915898275622 146582473059143594 244286334644588382 182330344819072645) (.w4 274653273939447462 136304783729168210 134197466620563402 138419793223815082)) (.seq (.w4 134623364288286706 140246146327054006 40185219533045866 143908460696899526) (.w4 274896026390429702 136306347124135278 141093427457888090 143626831103465978)))) (.seq (.seq (.seq (.w4 89020569763782078 134896996535829634 144330630115299578 193060676317286382) (.w4 136727180879004669 40606920901988082 187961840384315118 102811894249228710)) (.seq (.w4 160089960433650262 30612394564456158 147145203879583366 98590705974579034) (.w4 60450859627650494 89023601899277954 36662839549166722 17244446218453014))) (.seq (.seq (.w4 152911395177828178 143908486464603254 138419793185673074 103197523333025778) (.w4 64535472115093010 136310148149347942 98590186281964898 40609905905045394)) (.seq (.w4 143626831103463250 201610645210632174 274933022236679518 237078503310558178) (.seq (.w4 118151374281052614 163895937196689106 143908327494584598 142641788939865890) (.w4 139967652111783266 130677766687887078 40605482175238058 146582305462751122))))))) (.seq (.seq (.seq (.seq (.seq (.w4 81737675215277918 161496776965035737 131947285956855706 141092340825788298) (.w4 134623364288289274 3733823414143458 142075720850280186 6403712620498950)) (.seq (.w4 137993633519435794 143486252521295942 103516114215796919 137010292302356070) (.w4 192603412618608822 141093320045170522 138419793139538426 140246146327056370))) (.seq (.seq (.w4 136972957052636910 35404104911225038 70895002910902 139967780956341838) (.w4 143626831103463142 140249015525121470 142075720850276458 17279918433308678)) (.seq (.w4 139401545307066241 132790022917266226 190209853210296322 134197466507313358) (.w4 130676602718195442 146582473059143594 40605482091089758 120546972731412370)))) (.seq (.seq (.seq (.w4 56085446161925826 160097188766486386 192603412625035282 117168054437482330) (.w4 141093320080165618 64387927192574458 143626831004765174 142075720850277622)) (.seq (.w4 260724372782518278 190246278734089970 126601859954185081 120545333177550522) (.w4 2046262132937558 134477726116810610 190211171547547994 138280460098798838))) (.seq (.seq (.w4 267896817818078926 130678913444158706 140247623930810282 40185219429499462) (.w4 64391792661041094 143486342714297334 190246283027350658 100278512280604529)) (.seq (.w4 138419793130885002 134623364288286706 142075720850280338 17244734061219846) (.seq (.w4 103516114215796943 76913258765819494 136308438799945554 130677766691296610) (.w4 146582473059143594 40605482091089758 148272193683296146 139126005935968446)))))) (.seq (.seq (.seq (.seq (.w4 61434003275320682 103234106672613058 138279072876793634 98590186278162314) (.w4 136167628362816958 146585234636607106 40605482091089758 40185219533049746)) (.seq (.w4 143908460696899526 163612214853473566 139403323466908310 137715654735889254) (.w4 76214278656824278 202735489544949438 41737287572717774 17246147094716258))) (.seq (.seq (.w4 3730267180830970 144893661770092538 139967780956344262 260724372740312806) (.w4 130678913375080178 146582473059143594 40605482091089758 94087311305052050)) (.seq (.w4 137431091559468922 99996324214410090 143908293248096942 267896817833938826) (.w4 130676602751753458 146582473059143594 40605482091089758 492772339945362)))) (.seq (.seq (.seq (.w4 26251769089196138 120544701943451522 51021430541847402 32582697921348266) (.w4 28503642808323914 166567737480250994 44825970225645114 143908327607829758)) (.seq (.w4 144893661770354686 142782535012782106 139967501779670370 267896817818078950) (.w4 130676602751753458 146582473059143594 40605482091089758 33285320109920146))) (.seq (.seq (.w4 3729558724347486 245380510743105990 60589342113995890 119982387574539970) (.w4 158686274896596762 160089797127636890 139967652154117922 267896817818078950)) (.seq (.w4 130678913444158706 146582473059143594 40605482091089758 3729558527217554) (.seq (.w4 188660469453587275 114493810359213374 133352990201417506 40606753359465730) (.w4 146582473059143594 263429673897758558 233276469379799569 32620115582191646))))))))
def a24 : List (Nat × Nat) := [(1951,10506748723145084426004683079008266),(288,131953006108677),(26,289183168880645),(210,16529426699464583815173),(1871,2441091197378125829),(231,93187601095271272120684873652860583360794948796837693468813343564729076252700)]
noncomputable def s25 := ReplayFast.carry4 6 s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s24,ReplayFast.get4 s24 0) p24).1 a24 = true := by
  simp only [s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : ReplayFast.Good4 f s24) : ReplayFast.Good4 f s25 := ReplayFast.splice4 h ok24

def p25 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 254527959176119197 188666645602439226 73679947131586906 114351075508423022) (.w4 192603412630539450 133352990159081554 134618983297126282 33284761797200626)) (.seq (.w4 89023460037427214 136030086225399918 239750604376183062 130682796025908578) (.w4 40606920989282218 138419793139535762 42856395965042674 289995708793816374))) (.seq (.seq (.w4 60590789609590610 33292067595554314 135042136378380558 144049206767458962) (.w4 139967918442090274 134623364288286438 60307463352942914 128567868176793614)) (.seq (.w4 60872642576453534 233980380217154878 143486149350985502 128603263127720006) (.w4 137717248067966189 76633888259116866 137996167687900010 98590705974576374)))) (.seq (.seq (.seq (.w4 89020569763782078 3729558482387122 60872642576453534 233980380217154878) (.w4 143486149350985502 9257873002401862 26955483272777637 76635653493821958)) (.seq (.w4 137996167687900010 98591036691386362 130678866316959166 146582473059143594) (.w4 40605482091089758 24981095313772434 50560706125561870 136026705948116386))) (.seq (.seq (.w4 24989530885914718 239750604271976710 136734508025187682 142219640901403466) (.w4 260724372781207502 40606753394462450 146582473059143594 269023989059882846)) (.seq (.w4 84204413315776526 147989993946026202 148305137088138958 172055172318302065) (.seq (.w4 229336339470552402 84797830807883114 103512931695658706 147145204001868662) (.w4 117168054437482330 136167628362816958 143489009892789890 89020844527784006)))))) (.seq (.seq (.seq (.seq (.w4 150773245434987650 84797830919688406 271838750600826966 214981764169928562) (.w4 260724372773474186 494331491323634 140248895185420394 107741687850536194)) (.seq (.w4 143486342837243702 40606920905133918 246785649057890779 208087903541727282) (.w4 68333597562312482 174166294805808834 138279072824366682 136166528717491918))) (.seq (.seq (.w4 89023601899277954 137011232771346322 40607144246189534 256180130953105246) (.w4 271839159731030306 68898527609689134 84796190257776042 120545358947355530)) (.seq (.w4 137009909961787874 3729558527221214 260724372686311042 117168239116094194) (.w4 134197466709692330 146582314106818338 134232758371815262 11897757402468177)))) (.seq (.seq (.seq (.w4 137716518142414526 110552675233763242 131943338889251770 260724372773474154) (.w4 175432511324622578 60872457810022802 147148000005918050 138419793134687586)) (.seq (.w4 60591648546426866 280705805194202462 149115674745446022 134197432235002954) (.w4 175433387613953470 138419793134687586 120402770405036018 44552031945592610))) (.seq (.seq (.w4 140668393218053182 143626831103463406 282392809295880027 18231820687183754) (.w4 70375224312978 161496905693462626 226098977924386674 105627923994707738)) (.seq (.w4 144051959842409542 134197432264495114 105909068366421438 128285920847006126) (.seq (.w4 158404872982303610 60593366611991430 150804971285056862 120543516456325206) (.w4 146582472970014498 17772947393023838 16115389476438534 44969899004067846))))))) (.seq (.seq (.seq (.seq (.seq (.w4 237920935372851998 138841889639569066 134623364288286438 192604606610476038) (.w4 158404872946779834 60872457806614718 146582314054389090 158298868880576350)) (.seq (.w4 1759856599965461 146582189502697426 41733044150275934 99995989301428275) (.w4 229898958782009170 44543468881119694 138842362102351466 134623364288286438))) (.seq (.seq (.w4 227928062602578350 140672997386028730 114494437305815370 138278742097200834) (.w4 143485432185032470 224023280232632390 231587589651763017 134197432192539018)) (.seq (.w4 267898192227405894 230074987933408498 32444262634426185 146582189502694258) (.w4 32479554290913118 270290592097309237 17668127776116426 70383792226830)))) (.seq (.seq (.seq (.w4 32448823717463598 141096167644269042 144471178726149366 134197432265019346) (.w4 73539446044695998 121248518132664058 120543516456325310 147148000005919610)) (.seq (.w4 138419793134687586 60591648546426866 65661336667524446 196647460362717978) (.w4 138000200472401038 229898958689994570 57772792786520526 144893412674965958))) (.seq (.seq (.w4 125471579247812030 112523322151209390 247913855444390778 120402770450782542) (.w4 147145646277988254 136307936168316086 137012461197791066 146582241060654070)) (.seq (.w4 148025032230637406 42858793780973477 46937376168677122 49048473019817210) (.seq (.w4 43981970497806118 4011291164344838 44974254012956678 139121010970001762) (.w4 144471432124895222 134197432264757198 136167628362816958 143486621890580886)))))) (.seq (.seq (.seq (.seq (.w4 266913029808918598 188662702901989783 20901606537371322 141095471862321558) (.w4 135040908002005102 155730323811537306 136308859741868922 138841752204940642)) (.seq (.w4 143626831103463142 143485977757294014 126596864843646650 61435686908135106) (.w4 214840046409059690 206962467676160458 40463284197066106 3452885270593542))) (.seq (.seq (.w4 282535281913430110 142219640901144314 260724372781469650 138838170205490930) (.w4 143626831103463142 131808471589687278 3596796742667978 211116986926458)) (.seq (.w4 155586511037337738 105346126891127034 144471436419731486 142501051451510562) (.seq (.w4 136168006256496602 104219788823301126 175432953635868222 138838170322931366) (.w4 143626831103463142 124626569143357422 261850715061030158 41166271588144890))))) (.seq (.seq (.seq (.w4 3448070612386942 155871061436465246 276765620375980970 136308666390217298) (.w4 192603610191302602 134197432260825170 134623364288286790 120402770398220270)) (.seq (.w4 120543516457502398 143626831130332398 137717729193139899 29344649196405618) (.w4 137997992899575814 134477721791041418 226097393032695498 175293242732253474))) (.seq (.seq (.w4 192603412625166358 134197432260825170 88316882322005438 138419793135471894) (.w4 196933831653527538 148834466074134354 149854671125418054 134475759082213249)) (.seq (.w4 50737408646913170 44692705983266818 144330694513991522 142501051451641866) (.seq (.w4 140668393198522142 143626831103463406 100002542364761506 194858906106891035) (.w4 261197894 0 0 0))))))))
def a25 : List (Nat × Nat) := [(1053,84414659237554294187449603473509056685),(953,11610775557),(2006,6774953743423537792958235318296581),(12,628912229826388877333261066245),(1634,544491834286093657442636994037237158928389),(230,1020128788180873550589243924485),(1246,150218478905579580257361925),(958,5687308020943700034600782145653341541860777989),(1966,1230589779194323230998069911557),(1606,5999591983628155352335233954428408118040993797),(1064,9371597362311730431081069929685131),(1828,39280544067047483244865556662473521545549271146501),(710,759549791415350112992849088521982226513966),(1992,1698653544125216055768412157711944929652434388813750921702428761006085)]
noncomputable def s26 := ReplayFast.carry4 6 s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s25,ReplayFast.get4 s25 0) p25).1 a25 = true := by
  simp only [s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : ReplayFast.Good4 f s25) : ReplayFast.Good4 f s26 := ReplayFast.splice4 h ok25

def p26 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.w4 267898192359657309 87191252880661746 61435686908791690 258750941588983146) (.seq (.w4 183177514099212726 138556729604775162 48625281162743146 352288297256526) (.w4 18227010128117782 3307453386260962 282672609274822662 99998196703495422))) (.seq (.w4 157982578896209058 115479681373376650 226099205378476978 276764516508175638) (.seq (.w4 144893653180157954 142360309668187938 147006184382861266 146582189502697306) (.w4 143485977757294014 115759889206152990 87190552732306958 106611827965365130)))) (.seq (.seq (.w4 175432833432487610 142821511847808862 231590329719003613 63685695715740442) (.seq (.w4 115761014507899826 89582965504804774 109531470494370806 148555336097143246) (.w4 231586155078554026 154604840559252798 148833100343218462 117870165659160858))) (.seq (.seq (.w4 136308666390220658 138279068581826506 72552028650937586 68894679246113842) (.w4 104219810338245038 120402770376199126 137011232794809210 138419698653138906)) (.seq (.w4 96761985104580594 356072139328130 163189968922018378 43699980385719074) (.w4 115479174459234294 134197432267116554 73539446044695998 115759515571652926))))) (.seq (.seq (.seq (.w4 128285946616679950 105063788619304174 120402770398352246 181766999712272466) (.seq (.w4 137714366271786686 60732927210756534 192603472731899586 107738247547127718) (.w4 138419793138880310 141058063774191602 124626836396384042 146582296872554346))) (.seq (.w4 124662609163652958 232434505524775977 124626960910848454 140671653072801618) (.seq (.w4 181768017634335158 105065240337649998 144050168856907910 138279068581826338) (.w4 60732334604361150 68894679246113842 60590922676243338 107737281246072158)))) (.seq (.seq (.w4 143486342719672118 112558059883663198 76917077002620753 143486209629947634) (.seq (.w4 143626831026262086 254666256902556723 121386515374346150 278033567746559874) (.w4 11471735333393038 7389235701286242 76791958274750 139963438612283410))) (.seq (.seq (.w4 57070801780803150 214420098335441090 131802635812933458 144330694636538930) (.w4 142219649491603466 62843444056493930 103936737654803114 151648794888047990)) (.seq (.w4 117591057087664334 136589935205359038 117731683003993182 120402770368466974) (.w4 147004414966173882 107736490907078406 143486342719672118 112522836821740782)))))) (.seq (.seq (.seq (.seq (.w4 111538842664637306 266951976555710146 11898453187170129 267898011958447806) (.seq (.w4 103936737662278898 137011378799578486 143626831103463386 211859174166510) (.w4 214138696392973782 231585596654030894 148838039413661158 117731794665541982))) (.seq (.w4 147006184376831246 69458058882387802 120543516450555946 103936737595034502) (.seq (.w4 120402770368466294 107737281246073018 112521565547989974 138419793138880310) (.w4 269832539201802226 139964181656174594 67490233563946454 132507740530610090)))) (.seq (.seq (.w4 134197432311418826 138419793133506290 161324390946377714 16115514039797146) (.seq (.w4 177830305670173126 148833937775725662 137997400297899254 144750484666519598) (.w4 138842018490945558 134623364288286438 115759988002326454 105627614756933818))) (.seq (.seq (.w4 143486342714296082 143626831065058242 8797830363648031 139971994215455526) (.w4 145034403543058734 138419793130884970 111362964832325618 62562372845900734)) (.seq (.w4 137715843706195154 178251096494377098 105627614731243550 106612081353623314) (.w4 142782363170573302 68894181136600302 111537992228865774 60589406507436994))))) (.seq (.seq (.seq (.w4 121249020619328394 192603593013267810 143626831103856710 136167898828315890) (.seq (.w4 160095436516397067 89582699335848730 144471187314118638 215016080977890542) (.w4 136027960244113321 41728672000835838 44690713242961150 155589895565282542))) (.seq (.w4 108301030038770002 142360309662813366 147006184382730194 146300658690887766) (.seq (.w4 71850699031906310 137715740734725566 143486252521295942 196970625586728779) (.w4 140672713950956818 138837577485320786 137993470383951590 267898192227405894)))) (.seq (.seq (.w4 1517306844355826 238626972178648989 222580583410503478 137993470391684894) (.seq (.w4 267898192227405894 138032670549023986 93944066883391353 94931222005092266) (.w4 109850920481134186 140671584365776594 161075921644622466 138278742164310022))) (.seq (.seq (.w4 42436761606494582 143626831103463334 143485977757294014 102811701049859315) (.w4 86347334706338186 260720442845891870 146159989929742318 143626831067286002)) (.seq (.w4 262835825964912627 194855435826433962 256777615659046062 89582699322869934) (.w4 134197432268951206 68328413655797534 3336217627510 0)))))))
def a26 : List (Nat × Nat) := [(885,621516932193539786518456172549),(941,1509926520619885007711443567163872675827500386163032758552738834546693),(1026,18337216663276005253125),(1527,348489191487258152718277599580762316947461),(978,90060389608032021722996087520102342661),(980,14081173594344689817280769855055892617991693119789425290837099330566045701),(776,1371986494113740005739351739793598228902472458111367112258310820591621023145209600523616498987489693552438419061983125509)]
noncomputable def s27 := ReplayFast.carry4 6 s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s26,ReplayFast.get4 s26 0) p26).1 a26 = true := by
  simp only [s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1]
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

def outDec (w : Nat) : Nat := (List.range 36).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
def outRef (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 40 then (if page < 20 then (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x27ec4fd49fa13f327e44fc49f813ef27dc4fb49f613eb27d44fa49f413e720a441007e60fa01e623a586e48d61163c2a2053f0a7414e629c85308a5f1460283050389ed13aa25ec4ad08f9110421183db87840efe1ddc38906010bfc14f029d053807940acc09a812c024c049008480ad0120017800b0014 else 0x286c50d4a1a1433286450c4a18142f285c50b4a16142b285450a4a141427284c5094a12142328445084a10141f283c5074a0e141b28345064a0c1417282c5054a0a141328245044a08140f281c5034a06140b28145024a041407280c5014a02140328045004a0013ff27fc4ff49fe13fb27f44fe49fc13f7) else (if page < 3 then 0x28ec51d4a3a147328e451c4a38146f28dc51b4a36146b28d451a4a34146728cc5194a32146328c45184a30145f28bc5174a2e145b28b45164a2c145728ac5154a2a145328a45144a28144f289c5134a26144b28945124a241447288c5114a22144328845104a20143f287c50f4a1e143b287450e4a1c1437 else (if page < 4 then 0x296c52d4a5a14b3296452c4a5814af295c52b4a5614ab295452a4a5414a7294c5294a5214a329445284a50149f293c5274a4e149b29345264a4c1497292c5254a4a149329245244a48148f291c5234a46148b29145224a441487290c5214a42148329045204a40147f28fc51f4a3e147b28f451e4a3c1477 else 0x29ec53d4a7a14f329e453c4a7814ef29dc53b4a7614eb29d453a4a7414e729cc5394a7214e329c45384a7014df29bc5374a6e14db29b45364a6c14d729ac5354a6a14d329a45344a6814cf299c5334a6614cb29945324a6414c7298c5314a6214c329845304a6014bf297c52f4a5e14bb297452e4a5c14b7))) else (if page < 7 then (if page < 6 then 0x2a6c54d4a9a15332a6454c4a98152f2a5c54b4a96152b2a5454a4a9415272a4c5494a9215232a445484a90151f2a3c5474a8e151b2a345464a8c15172a2c5454a8a15132a245444a88150f2a1c5434a86150b2a145424a8415072a0c5414a8215032a045404a8014ff29fc53f4a7e14fb29f453e4a7c14f7 else 0x2aec55d4aba15732ae455c4ab8156f2adc55b4ab6156b2ad455a4ab415672acc5594ab215632ac45584ab0155f2abc5574aae155b2ab45564aac15572aac5554aaa15532aa45544aa8154f2a9c5534aa6154b2a945524aa415472a8c5514aa215432a845504aa0153f2a7c54f4a9e153b2a7454e4a9c1537) else (if page < 8 then 0x2b6c56d4ada15b32b6456c4ad815af2b5c56b4ad615ab2b5456a4ad415a72b4c5694ad215a32b445684ad0159f2b3c5674ace159b2b345664acc15972b2c5654aca15932b245644ac8158f2b1c5634ac6158b2b145624ac415872b0c5614ac215832b045604ac0157f2afc55f4abe157b2af455e4abc1577 else (if page < 9 then 0x2bec57d4afa15f32be457c4af815ef2bdc57b4af615eb2bd457a4af415e72bcc5794af215e32bc45784af015df2bbc5774aee15db2bb45764aec15d72bac5754aea15d32ba45744ae815cf2b9c5734ae615cb2b945724ae415c72b8c5714ae215c32b845704ae015bf2b7c56f4ade15bb2b7456e4adc15b7 else 0x2c6c58d4b1a16332c6458c4b18162f2c5c58b4b16162b2c5458a4b1416272c4c5894b1216232c445884b10161f2c3c5874b0e161b2c345864b0c16172c2c5854b0a16132c245844b08160f2c1c5834b06160b2c145824b0416072c0c5814b0216032c045804b0015ff2bfc57f4afe15fb2bf457e4afc15f7)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x2cec59d4b3a16732ce459c4b38166f2cdc59b4b36166b2cd459a4b3416672ccc5994b3216632cc45984b30165f2cbc5974b2e165b2cb45964b2c16572cac5954b2a16532ca45944b28164f2c9c5934b26164b2c945924b2416472c8c5914b2216432c845904b20163f2c7c58f4b1e163b2c7458e4b1c1637 else 0x2d6e5ad8b5a96b42d665ac8b5816af2d5c5ab4b5616ab2d545aa4b5416a72d4c5a94b5216a32d445a84b50169f2d3c5a74b4e169b2d345a64b4c16972d2c5a54b4a16932d245a44b48168f2d1c5a34b46168b2d145a24b4416872d0c5a14b4216832d045a04b40167f2cfc59f4b3e167b2cf459e4b3c1677) else (if page < 13 then 0x2dee5bd8b7a96f42de65bc8b7896f02dde5bb8b7696ec2dd65ba8b7496e82dce5b98b7296e42dc65b88b7096e02dbe5b78b6e96dc2db65b68b6c96d82dae5b58b6a96d42da65b48b6896d02d9e5b38b6696cc2d965b28b6496c82d8e5b18b6296c42d865b08b6096c02d7e5af8b5e96bc2d765ae8b5c96b8 else (if page < 14 then 0x2e705cdcb9b17352e685cccb9917312e5e5cb8b96972c2e565ca8b9497282e4e5c98b9297242e465c88b9097202e3e5c78b8e971c2e365c68b8c97182e2e5c58b8a97142e265c48b8897102e1e5c38b86970c2e165c28b8497082e0e5c18b8297042e065c08b8097002dfe5bf8b7e96fc2df65be8b7c96f8 else 0x2ef05ddcbbb17752ee85dccbb917712ee05dbcbb7176d2ed85dacbb517692ed05d9cbb317652ec85d8cbb117612ec05d7cbaf175d2eb85d6cbad17592eb05d5cbab17552ea85d4cba917512ea05d3cba7174d2e985d2cba517492e905d1cba317452e885d0cba117412e805cfcb9f173d2e785cecb9d1739))) else (if page < 17 then (if page < 16 then 0x2f705edcbdb17b52f685eccbd917b12f605ebcbd717ad2f585eacbd517a92f505e9cbd317a52f485e8cbd117a12f405e7cbcf179d2f385e6cbcd17992f305e5cbcb17952f285e4cbc917912f205e3cbc7178d2f185e2cbc517892f105e1cbc317852f085e0cbc117812f005dfcbbf177d2ef85decbbd1779 else 0x2ff05fdcbfb17f52fe85fccbf917f12fe05fbcbf717ed2fd85facbf517e92fd05f9cbf317e52fc85f8cbf117e12fc05f7cbef17dd2fb85f6cbed17d92fb05f5cbeb17d52fa85f4cbe917d12fa05f3cbe717cd2f985f2cbe517c92f905f1cbe317c52f885f0cbe117c12f805efcbdf17bd2f785eecbdd17b9) else (if page < 18 then 0x307060dcc1b1835306860ccc191831306060bcc17182d305860acc1518293050609cc1318253048608cc1118213040607cc0f181d3038606cc0d18193030605cc0b18153028604cc0918113020603cc07180d3018602cc0518093010601cc0318053008600cc01180130005ffcbff17fd2ff85fecbfd17f9 else (if page < 19 then 0x30f261e0c3b987630ea61d0c39987230e261c0c37986e30da61b0c35986a30d261a0c33986630ca6190c31986230c26180c2f185d30b8616cc2d185930b0615cc2b185530a8614cc29185130a0613cc27184d3098612cc2518493090611cc2318453088610cc211841308060fcc1f183d307860ecc1d1839 else 0x317262e0c5b98b6316a62d0c5998b2316262c0c5798ae315a62b0c5598aa315262a0c5398a6314a6290c5198a231426280c4f989e313a6270c4d989a31326260c4b9896312a6250c49989231226240c47988e311a6230c45988a31126220c439886310a6210c41988231026200c3f987e30fa61f0c3d987a))))) else (if page < 30 then (if page < 25 then (if page < 22 then (if page < 21 then 0x31f263e0c7b98f631ea63d0c7998f231e263c0c7798ee31da63b0c7598ea31d263a0c7398e631ca6390c7198e231c26380c6f98de31ba6370c6d98da31b26360c6b98d631aa6350c6998d231a26340c6798ce319a6330c6598ca31926320c6398c6318a6310c6198c231826300c5f98be317a62f0c5d98ba else 0x327264e0c9b9936326a64d0c999932326264c0c97992e325a64b0c95992a325264a0c939926324a6490c91992232426480c8f991e323a6470c8d991a32326460c8b9916322a6450c89991232226440c87990e321a6430c85990a32126420c839906320a6410c81990232026400c7f98fe31fa63f0c7d98fa) else (if page < 23 then 0x32f265e0cbb997632ea65d0cb9997232e265c0cb7996e32da65b0cb5996a32d265a0cb3996632ca6590cb1996232c26580caf995e32ba6570cad995a32b26560cab995632aa6550ca9995232a26540ca7994e329a6530ca5994a32926520ca39946328a6510ca1994232826500c9f993e327a64f0c9d993a else (if page < 24 then 0x337266e0cdb99b6336a66d0cd999b2336266c0cd799ae335a66b0cd599aa335266a0cd399a6334a6690cd199a233426680ccf999e333a6670ccd999a33326660ccb9996332a6650cc9999233226640cc7998e331a6630cc5998a33126620cc39986330a6610cc1998233026600cbf997e32fa65f0cbd997a else 0x33f267e0cfb99f633ea67d0cf999f233e267c0cf799ee33da67b0cf599ea33d267a0cf399e633ca6790cf199e233c26780cef99de33ba6770ced99da33b26760ceb99d633aa6750ce999d233a26740ce799ce339a6730ce599ca33926720ce399c6338a6710ce199c233826700cdf99be337a66f0cdd99ba))) else (if page < 27 then (if page < 26 then 0x347268e0d1b9a36346a68d0d199a32346268c0d179a2e345a68b0d159a2a345268a0d139a26344a6890d119a2234426880d0f9a1e343a6870d0d9a1a34326860d0b9a16342a6850d099a1234226840d079a0e341a6830d059a0a34126820d039a06340a6810d019a0234026800cff99fe33fa67f0cfd99fa else 0x34f269e0d3b9a7634ea69d0d399a7234e269c0d379a6e34da69b0d359a6a34d269a0d339a6634ca6990d319a6234c26980d2f9a5e34ba6970d2d9a5a34b26960d2b9a5634aa6950d299a5234a26940d279a4e349a6930d259a4a34926920d239a46348a6910d219a4234826900d1f9a3e347a68f0d1d9a3a) else (if page < 28 then 0x35726ae0d5b9ab6356a6ad0d599ab235626ac0d579aae355a6ab0d559aaa35526aa0d539aa6354a6a90d519aa235426a80d4f9a9e353a6a70d4d9a9a35326a60d4b9a96352a6a50d499a9235226a40d479a8e351a6a30d459a8a35126a20d439a86350a6a10d419a8235026a00d3f9a7e34fa69f0d3d9a7a else (if page < 29 then 0x35f26be0d7b9af635ea6bd0d799af235e26bc0d779aee35da6bb0d759aea35d26ba0d739ae635ca6b90d719ae235c26b80d6f9ade35ba6b70d6d9ada35b26b60d6b9ad635aa6b50d699ad235a26b40d679ace359a6b30d659aca35926b20d639ac6358a6b10d619ac235826b00d5f9abe357a6af0d5d9aba else 0x36746ce4d9c1b37366c6cd4d9a1b3336646cc4d981b2f365c6cb4d961b2b36546ca4d941b27364c6c94d921b2336446c84d901b1e363a6c70d8d9b1a36326c60d8b9b16362a6c50d899b1236226c40d879b0e361a6c30d859b0a36126c20d839b06360a6c10d819b0236026c00d7f9afe35fa6bf0d7d9afa)))) else (if page < 35 then (if page < 32 then (if page < 31 then 0x36f66de8dbc9b7836ee6dd8dba9b7436e46dc4db81b6f36dc6db4db61b6b36d46da4db41b6736cc6d94db21b6336c46d84db01b5f36bc6d74dae1b5b36b46d64dac1b5736ac6d54daa1b5336a46d44da81b4f369c6d34da61b4b36946d24da41b47368c6d14da21b4336846d04da01b3f367c6cf4d9e1b3b else 0x37766ee8ddc9bb8376e6ed8dda9bb437666ec8dd89bb0375e6eb8dd69bac37566ea8dd49ba8374e6e98dd29ba437466e88dd09ba0373e6e78dce9b9c37366e68dcc9b98372e6e58dca9b9437266e48dc89b90371e6e38dc69b8c37166e28dc49b88370e6e18dc29b8437066e08dc09b8036fe6df8dbe9b7c) else (if page < 33 then 0x37f66fe8dfc9bf837ee6fd8dfa9bf437e66fc8df89bf037de6fb8df69bec37d66fa8df49be837ce6f98df29be437c66f88df09be037be6f78dee9bdc37b66f68dec9bd837ae6f58dea9bd437a66f48de89bd0379e6f38de69bcc37966f28de49bc8378e6f18de29bc437866f08de09bc0377e6ef8dde9bbc else (if page < 34 then 0x387a70f0e1d9c3a387270e0e1b9c36386a70d0e199c32386270c0e171c2d385870ace151c293850709ce131c253848708ce111c213840707ce0f1c1d3838706ce0d1c193830705ce0b1c1538267048e089c10381e7038e069c0c38167028e049c08380e7018e029c0438067008e009c0037fe6ff8dfe9bfc else 0x38fa71f0e3d9c7a38f271e0e3b9c7638ea71d0e399c7238e271c0e379c6e38da71b0e359c6a38d271a0e339c6638ca7190e319c6238c27180e2f9c5e38ba7170e2d9c5a38b27160e2b9c5638aa7150e299c5238a27140e279c4e389a7130e259c4a38927120e239c46388a7110e219c4238827100e1f9c3e))) else (if page < 37 then (if page < 36 then 0x397c72f4e5e1cbb397472e4e5c1cb7396c72d4e5a1cb3396472c4e581caf395c72b4e561cab395472a4e541ca7394c7294e521ca339447284e501c9f393c7274e4e1c9b39347264e4c1c97392c7254e4a1c9339247244e481c8f391c7234e461c8a39127220e439c86390a7210e419c8239027200e3f9c7e else 0x39fc73f4e7e1cfb39f473e4e7c1cf739ec73d4e7a1cf339e473c4e781cef39dc73b4e761ceb39d473a4e741ce739cc7394e721ce339c47384e701cdf39bc7374e6e1cdb39b47364e6c1cd739ac7354e6a1cd339a47344e681ccf399c7334e661ccb39947324e641cc7398c7314e621cc339847304e601cbf) else (if page < 38 then 0x3a7c74f4e9e1d3b3a7474e4e9c1d373a6c74d4e9a1d333a6474c4e981d2f3a5c74b4e961d2b3a5474a4e941d273a4c7494e921d233a447484e901d1f3a3c7474e8e1d1b3a347464e8c1d173a2c7454e8a1d133a247444e881d0f3a1c7434e861d0b3a147424e841d073a0c7414e821d033a047404e801cff else (if page < 39 then 0x3afc75f4ebe1d7b3af475e4ebc1d773aec75d4eba1d733ae475c4eb81d6f3adc75b4eb61d6b3ad475a4eb41d673acc7594eb21d633ac47584eb01d5f3abc7574eae1d5b3ab47564eac1d573aac7554eaa1d533aa47544ea81d4f3a9c7534ea61d4b3a947524ea41d473a8c7514ea21d433a847504ea01d3f else 0x3b7e76f8ede9dbc3b7676e8edc9db83b6e76d8eda9db43b6676c8ed89db03b5e76b8ed69dac3b5676a8ed49da83b4e7698ed21da33b447684ed01d9f3b3c7674ece1d9b3b347664ecc1d973b2c7654eca1d933b247644ec81d8f3b1c7634ec61d8b3b147624ec41d873b0c7614ec21d833b047604ec01d7f)))))) else (if page < 60 then (if page < 50 then (if page < 45 then (if page < 42 then (if page < 41 then 0x3c0077fceff1dfd3bf877ecefd1df93bf077dcefb1df53be877ccef91df13be077bcef71ded3bd677a8ef49de83bce7798ef29de43bc67788ef09de03bbe7778eee9ddc3bb67768eec9dd83bae7758eea9dd43ba67748ee89dd03b9e7738ee69dcc3b967728ee49dc83b8e7718ee29dc43b867708ee09dc0 else 0x3c867908f209e403c7e78f8f1e9e3c3c7678e8f1c9e383c6e78d8f1a9e343c6678c8f189e303c5e78b8f169e2c3c5678a8f149e283c4e7898f129e243c467888f109e203c3c7874f0e1e1b3c347864f0c1e173c2c7854f0a1e133c247844f081e0f3c1c7834f061e0b3c147824f041e073c0c7814f011e01) else (if page < 43 then 0x3d067a08f409e803cfe79f8f3e9e7c3cf679e8f3c9e783cee79d8f3a9e743ce679c8f389e703cde79b8f369e6c3cd679a8f349e683cce7998f329e643cc67988f309e603cbe7978f2e9e5c3cb67968f2c9e583cae7958f2a9e543ca67948f289e503c9e7938f269e4c3c967928f249e483c8e7918f229e44 else (if page < 44 then 0x3d867b08f609ec03d7e7af8f5e9ebc3d767ae8f5c9eb83d6e7ad8f5a9eb43d667ac8f589eb03d5e7ab8f569eac3d567aa8f549ea83d4e7a98f529ea43d467a88f509ea03d3e7a78f4e9e9c3d367a68f4c9e983d2e7a58f4a9e943d267a48f489e903d1e7a38f469e8c3d167a28f449e883d0e7a18f429e84 else 0x3e067c08f809f003dfe7bf8f7e9efc3df67be8f7c9ef83dee7bd8f7a9ef43de67bc8f789ef03dde7bb8f769eec3dd67ba8f749ee83dce7b98f729ee43dc67b88f709ee03dbe7b78f6e9edc3db67b68f6c9ed83dae7b58f6a9ed43da67b48f689ed03d9e7b38f669ecc3d967b28f649ec83d8e7b18f629ec4))) else (if page < 47 then (if page < 46 then 0x3e867d08fa09f403e7e7cf8f9e9f3c3e767ce8f9c9f383e6e7cd8f9a9f343e667cc8f989f303e5e7cb8f969f2c3e567ca8f949f283e4e7c98f929f243e467c88f909f203e3e7c78f8e9f1c3e367c68f8c9f183e2e7c58f8a9f143e267c48f889f103e1e7c38f869f0c3e167c28f849f083e0e7c18f829f04 else 0x3f067e08fc09f803efe7df8fbe9f7c3ef67de8fbc9f783eee7dd8fba9f743ee67dc8fb89f703ede7db8fb69f6c3ed67da8fb49f683ece7d98fb29f643ec67d88fb09f603ebe7d78fae9f5c3eb67d68fac9f583eae7d58faa9f543ea67d48fa89f503e9e7d38fa69f4c3e967d28fa49f483e8e7d18fa29f44) else (if page < 48 then 0x3f8a7f10fe19fc23f827f00fdf9fbe3f7a7ef0fdd9fba3f727ee0fdb1fb53f687eccfd91fb13f607ebcfd71fad3f587eacfd51fa93f507e9cfd31fa53f487e8cfd11fa13f407e7cfcf1f9d3f387e6cfcd1f993f307e5cfcb1f953f287e4cfc91f913f207e3cfc71f8d3f187e28fc49f883f0e7e18fc29f84 else (if page < 49 then 0x400e80190022003400480050001fff3ffc7ff4ffe1ffb3ff47fe4ffc1ff73fec7fd4ffa1ff33fe47fc4ff81fef3fdc7fb4ff61feb3fd47fa4ff41fe73fcc7f94ff21fe33fc47f84ff01fdf3fbc7f74fee1fdb3fb47f64fec1fd73fac7f54fea1fd33fa47f44fe81fcf3f9c7f30fe59fca3f927f20fe39fc6 else 0x408e8119022a04440868109020a040407e80f901ea03c407680e901ca038406e80d901aa034406680c9018a030405e80b9016a02c405680a9014a028404e8099012a02440468089010a020403e807900ea01c4036806900ca018402e805900aa01440268049008a010401e8039006a00c40168029004a008)))) else (if page < 55 then (if page < 52 then (if page < 51 then 0x4110821d04320854108820d041208140fe81f903ea07c40f681e903ca07840ee81d903aa07440e681c9038a07040de81b9036a06c40d681a9034a06840ce8199032a06440c68189030a06040be817902ea05c40b6816902ca05840ae815902aa05440a68149028a050409e8139026a04c40968129024a048 else 0x4194832506420c7418c831506220c34184830506020bf417c82f505e20bb417482e505c20b7416c82d505a20b3416482c505820af415c82b505620ab415482a505420a7414c829505220a24142828104fa09d4138826d04d20994130825d04b20954128824d04920914120823d047208d4118822d0452089) else (if page < 53 then 0x421484250842107420c841508221034204840508020ff41fc83f507e20fb41f483e507c20f741ec83d507a20f341e483c507820ef41dc83b507620eb41d483a507420e741cc839507220e341c4838507020df41bc837506e20db41b4836506c20d741ac835506a20d341a4834506820cf419c833506620cb else (if page < 54 then 0x429485250a42147428c85150a22143428485050a0213f427c84f509e213b427484e509c2137426c84d509a2133426484c5098212f425c84b5096212b425484a50942127424c8495092212342448485090211f423c847508e211b4234846508c2117422c845508a211342248445088210f421c8435086210b else 0x4318862d0c521894310861d0c321854308860d0c12181430085fd0bf217d42f885ed0bd217942f085dd0bb217542e885cd0b9217142e085bd0b6a16c42d685a90b4a16842ce85990b2a16442c685890b0a16042be85790aea15b42b485650ac215742ac85550aa215342a485450a8214f429c85350a6214b))) else (if page < 57 then (if page < 56 then 0x439a87310e5a1ca439287210e3a1c6438a87110e1a1c2438287010dfa1be437a86f10dda1ba437286e10dba1b6436a86d10d9a1b2436286c10d7a1ae435a86b10d5a1aa435286a10d3a1a6434a86910d1a1a24340867d0cf219d4338866d0cd21994330865d0cb21954328864d0c921914320863d0c7218d else 0x441a8831105a20a44128821103a206440a8811101a202440288010ffa1fe43fa87f10fda1fa43f287e10fba1f643ea87d10f9a1f243e287c10f7a1ee43da87b10f5a1ea43d287a10f3a1e643ca87910f1a1e243c287810efa1de43ba87710eda1da43b287610eba1d643aa87510e9a1d243a287410e7a1ce) else (if page < 58 then 0x449e8939126a24c44968929124a248448e8919122a24444868909120a240447e88f911ea23c447688e911ca238446e88d911aa234446688c9118a22f445c88b5116222b445488a51142227444c8895112222344448885110221f443c887510e221b4434886510ba216442a8851109a21244228841107a20e else (if page < 59 then 0x45248a45147a28e451a8a31145a28a45128a21143a286450a8a11141a28245028a0113fa27e44fa89f113da27a44f289e113ba27644ea89d1139a27244e289c1137a26e44d889ad135226944d08999132a26444c68989130a26044be897912ea25c44b6896912ca25844ae895912aa25444a68949128a250 else 0x45a88b4d16922d145a08b3d16722cd45988b2d16522c945908b1d16322c545888b0d16122c145808afd15f22bd45788aed15d22b945708add15b22b545688acd15922b145608abd15722ad45588aad15522a945508a9d15322a545488a8d15122a145408a7d14f229d45388a6d14d2298452c8a5514a2293))))) else (if page < 70 then (if page < 65 then (if page < 62 then (if page < 61 then 0x46288c4d189231146208c3d187230d46188c2d185230946108c1d183230546088c0d181230146008bfd17f22fd45f88bed17d22f945f08bdd17b22f545e88bcd17922f145e08bbd17722ed45d88bad17522e945d08b9d17322e545c88b8d17122e145c08b7d16f22dd45b88b6d16d22d945b08b5d16b22d5 else 0x46a88d4d1a9235146a08d3d1a7234d46988d2d1a5234946908d1d1a3234546888d0d1a1234146808cfd19f233d46788ced19d233946708cdd19b233546688ccd199233146608cbd197232d46588cad195232946508c9d193232546488c8d191232146408c7d18f231d46388c6d18d231946308c5d18b2315) else (if page < 63 then 0x472a8e511c9a39247228e411c7a38e471a8e311c5a38a47128e211c3238547088e0d1c1238147008dfd1bf237d46f88ded1bd237946f08ddd1bb237546e88dcd1b9237146e08dbd1b7236d46d88dad1b5236946d08d9d1b3236546c88d8d1b1236146c08d7d1af235d46b88d6d1ad235946b08d5d1ab2355 else (if page < 64 then 0x47ac8f551ea23d347a48f451e823cf479c8f351e623cb47948f251e423c7478c8f151e223c347848f051e023bf477c8ef51de23bb47748ee51dc23b7476c8ed51da23b347648ec51d823af475c8eb51d623ab47548ea51d3a3a6474a8e911d1a3a247428e811cfa39e473a8e711cda39a47328e611cba396 else 0x482c905520a241348249045208240f481c9035206240b481490252042407480c901520224034804900520023ff47fc8ff51fe23fb47f48fe51fc23f747ec8fd51fa23f347e48fc51f823ef47dc8fb51f623eb47d48fa51f423e747cc8f951f223e347c48f851f023df47bc8f751ee23db47b48f651ec23d7))) else (if page < 67 then (if page < 66 then 0x48ac915522a245348a49145228244f489c9135226244b489491252242447488c9115222244348849105220243f487c90f521e243b487490e521c2437486c90d521a2433486490c5218242f485c90b5216242b485490a52142427484c9095212242348449085210241f483c907520e241b4834906520c2417 else 0x492c925524a249349249245248248f491c9235246248b491492252442487490c9215242248349049205240247f48fc91f523e247b48f491e523c247748ec91d523a247348e491c5238246f48dc91b5236246b48d491a5234246748cc9195232246348c49185230245f48bc917522e245b48b4916522c2457) else (if page < 68 then 0x49ac935526a24d349a4934526824cf499c933526624cb4994932526424c7498c931526224c34984930526024bf497c92f525e24bb497492e525c24b7496c92d525a24b3496492c525824af495c92b525624ab495492a525424a7494c929525224a349449285250249f493c927524e249b4934926524c2497 else (if page < 69 then 0x4a2c945528a25134a249445288250f4a1c9435286250b4a14942528425074a0c941528225034a04940528024ff49fc93f527e24fb49f493e527c24f749ec93d527a24f349e493c527824ef49dc93b527624eb49d493a527424e749cc939527224e349c4938527024df49bc937526e24db49b4936526c24d7 else 0x4aac95552aa25534aa495452a8254f4a9c95352a6254b4a9495252a425474a8c95152a225434a8495052a0253f4a7c94f529e253b4a7494e529c25374a6c94d529a25334a6494c5298252f4a5c94b5296252b4a5494a529425274a4c949529225234a449485290251f4a3c947528e251b4a34946528c2517)))) else (if page < 75 then (if page < 72 then (if page < 71 then 0x4b2c96552ca25934b2496452c8258f4b1c96352c6258b4b1496252c425874b0c96152c225834b0496052c0257f4afc95f52be257b4af495e52bc25774aec95d52ba25734ae495c52b8256f4adc95b52b6256b4ad495a52b425674acc95952b225634ac495852b0255f4abc95752ae255b4ab495652ac2557 else 0x4bac97552ea25d34ba497452e825cf4b9c97352e625cb4b9497252e425c74b8c97152e225c34b8497052e025bf4b7c96f52de25bb4b7496e52dc25b74b6c96d52da25b34b6496c52d825af4b5c96b52d625ab4b5496a52d425a74b4c96952d225a34b4496852d0259f4b3c96752ce259b4b3496652cc2597) else (if page < 73 then 0x4c2e985930a26134c249845308260f4c1c9835306260b4c14982530426074c0c981530226034c04980530025ff4bfc97f52fe25fb4bf497e52fc25f74bec97d52fa25f34be497c52f825ef4bdc97b52f625eb4bd497a52f425e74bcc97952f225e34bc497852f025df4bbc97752ee25db4bb497652ec25d7 else (if page < 74 then 0x4cb4996532c26574cac995532a26534ca49945328264f4c9c9935326264b4c94992532426474c8c991532226434c849905320263f4c7c98f531e263b4c7498e531c26374c6c98d531a26334c6498c5318262f4c5c98b5316262b4c5498a531426274c4c989531226234c449885310261e4c3a987130ca618 else 0x4d349a6534c26974d2c9a5534a26934d249a45348268f4d1c9a35346268b4d149a2534426874d0c9a1534226834d049a05340267f4cfc99f533e267b4cf499e533c26774cec99d533a26734ce499c5338266f4cdc99b5336266b4cd499a533426674ccc999533226634cc49985330265f4cbc997532e265b))) else (if page < 78 then (if page < 76 then 0x4dec9bd137926ef4ddc9bb1375a6e94dd09b9d37326e54dc89b8d37126e04dbe9b7936ea6dc4db69b6936b26d44da69b49367a6ce4d9a9b31365a6ca4d929b1d36326c34d849b0135fa6bd4d789aed35d26b94d6e9ad535a26b34d649ac1357a6aa4d509a9d35326a44d469a89350a6a04d3e9a7534e269b else (if page < 77 then 0x4e8c9d153a227434e849d0539fa73e4e7a9cf139d27384e6e9cd939aa7344e669cc9398272f4e5c9cb5396272b4e549ca539427264e4a9c91391a7224e429c8138fa7194e309c5d38b27154e289c4d38927114e209c3d387270d4e189c2d38527084e0e9c1138127014e009bfd37f26fd4df89be537c26f7 else 0x4f289e493c8a78f4f1a9e313c5a7894f109e153c227834f049e053c0277f4efc9df53bda77a4ef09dd13b9a7724ee29dc13b7a76e4eda9db13b5a7694ed09d9d3b327654ec89d8d3b127614ec09d7d3af275d4eb89d6d3aca7584eae9d593aaa7544ea69d493a8a7504e9e9d393a6a74c4e969d293a4a748)) else (if page < 79 then 0x5bf8aeed41228164fd89fad3f427e74fcc9f8d3f127e14fc09f7d3ef27dc4fb29f613eb27d44fa69f453e827cd4f989f2d3e527c94f909f093e027bf4f7c9ef53de27bb4f749ee53dc27b74f6c9ecd3d927af4f5a9eb13d527a94f509e9d3d327a54f489e8d3d127a14f409e753cda79a4f329e613cba795 else (if page < 80 then 0x5102a449470a91b5674a6495c7ac6c5428ac0d64aa8905310bd3d806a9f75be0ba71590ae8e6090b441808ad145746b5896dbaa315fb2a3896f62ed856f2be217d3a9105f7cbc957f22fed5190b42d7572d43550ab439571aae454d0a511615301f55b6aa7176e2af15588b7d56a6aa355a06b0e178fac8b else 0x2b5b584eb0957252c555800af2158caf775822a4e575aa85f6052b0316382ff252fabf6d804305c599caab15112d1c5a72b85168d2cc3599eb3b148c2ab557debac563b2c605f0aad1d706affb5c86b6f1725aea657eebd054deafcb5ea8a82d4eb2aec)))))))
  (v >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := outDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet) i)
noncomputable def outRhs (i : Nat) : Nat :=
  let r := outRef i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r)
  else if r<10323 then prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket) (r-5054)) else get4 s27 (r-10323)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg1 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg2 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg3 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg4 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg5 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg6 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg7 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg8 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg9 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg10 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg11 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg12 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg13 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg14 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg15 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg16 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg17 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg18 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg19 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg20 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg21 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg22 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg23 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg24 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg25 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg26 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg27 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg28 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg29 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg30 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg31 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg32 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg33 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg34 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg35 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg36 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg37 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg38 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg39 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg40 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg41 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg42 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg43 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg44 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg45 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg46 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg47 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg48 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg49 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg50 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg51 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg52 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg53 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg54 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg55 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg56 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg57 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg58 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg59 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg60 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg61 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg62 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg63 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg65 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg66 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg67 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg68 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg69 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg70 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg71 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg72 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg73 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg74 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg75 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg76 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg77 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg78 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg79 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg80 : ∀ i : Fin 53, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outEq (i : Nat) (hi : i<5173) : wantedMask i=outRhs i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  unfold OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1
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
