import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
  let v : Nat := (if page < 16 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x3200c502fc0bc02ec0ba02e40b702d40b302bc0ae02b40ac029c0a602940a202840a0027c09a0254094024c091024008d0228089022008701c406f01b406c0190063017c05e0174059015c0550150051013c04d012c04a012404800c002e00ac0270094024006c01a00640180058014 else 0x618185061018005301450510142050414004fc13e04f413b04e813904e013704d413404cc13204c413004b812d04b0129049c1250490123046c118043810c0428109042010204040ff03d00f303c40f003bc0ed03b00eb03a00e703980e503900dc03580d5034c0d203400cf03380cb) else (if page < 3 then 0x94024e090c23d08f023b08e823908e023508d023308c4230083820a081c203080820108001ff07f81fd07f01fb07e81f907e01f707d81f407cc1f207c41f007bc1ee07b41ec07ac1ea079c1e507901e307801df07541cb07281c9071c1c6070c1c207041c006f81bc064018e063418c else 0xb282c90b202c70b182c50b002bd0ae02b60ad42b40acc2b20ac42b00ab82ad0ab02ab0aa82a90aa02a70a982a50a902a30a882a10a8029f0a7829d0a682980a5c2940a4c28e0a2027009bc26e09b426b09a826909a0264098c2620984260097c25e097425c096c25a0964258094c252)) else (if page < 6 then (if page < 5 then 0xe243880e1c3860de436d0db036b0da83690da03670d983650d8c3620d7c35e0d4434f0d3834d0d0033e0cf43240c503060c143040c0c3020c043000bf82fd0bf02fb0be82f90bd82f50bcc2ed0bb02eb0ba82e80b9c2e60b842de0b602d70b582d40b4c2d20b442d00b382cd0b302cb else 0x11e847911e047511d047211c446c11a0466116c4581150452114444d113044b1118445110c442110444010fc43e10f443b10e843910e0420107841c106c41910604160fec3f90fe03f70fd83f40fc83f10fc03d50f3c3ce0f283c90f083bf0ee43b70ed83b50eb83990e603950e5038a) else (if page < 7 then 0x147851d147051b146851914605171458515144c512144450f143850c142c50a1424508141450413fc4fc13b84ed13ac4ea13a44e813904e213784d813344cb13284c912ec4ba12e04b612d44b412cc4b212c04ae12b04a6128449a1250493123848d1224488121848311f847d11f047b else 0x192c64a192464818c0628189c626188460d18005fd17e85f917c85eb17a85e9177c5d117345c917205c216fc5bb16cc5ae16a45a8165059016305891618585160458015fc57815cc56d15b056b15a854d1518541150053f14f853d14f053b14e853914e053714b0528148c522148051f))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x1c8071f1c7871d1c7071b1c647181c5c7131c2c70a1c247071c147041c0c6fe1bbc6e91ba06e61b8c6e01b306c51af86bb1ae46b71ac46aa1aa06a71a546901a286891a0c6811a0067c19d067119c066e19b466a19a4668199c6661994664198c661198065f197865d196c65a194c64c else 0x1f987e21f747dc1f687d91f607d71f587d31f447d01f347cb1f287c91f147bd1ef07bb1ee87b91ec87971e547931e4078e1e3078b1e207851e0877d1dcc7711dc076f1db87661d7c75e1d547521d3874c1d2c74a1d1c7431cf873d1cec7391ce07341ca87291c9c7261c907231c88721) else (if page < 11 then 0x254094d24b891a245891423e88f123c08ef23b88ec23ac8ea23a48e823908d9235c8d4234c8d223388cb22ec8ba22dc8ab223888b2224887220c87221bc84f211883420ac827208c82220848202074811204080d201c7fd1ff07fb1fe47f81fdc7f61fd47f41fcc7f21fc47ee1fb47eb else 0x2984a60297ca5e2970a5b2968a512934a472914a422904a4028f8a3d28f0a3a28e0a3528c4a2c28aca29289ca24283ca0a2824a08281ca0627fc9fb27909e127789d427389cd26f89b926c09aa269499c266098e262097c25d897525cc97225c497025b096a259896125789592560956)) else (if page < 14 then (if page < 13 then 0x3460d11332ccc9331ccc5330ccc132fccb932dccb632d0cb232c0ca83280aed2bacae92b9cae52b8cae12b74adb2b64ad72b54ad32b44ac82b00ab82a3ca8e2a34a8c2a2ca8a2a24a872a18a852a00a7f29f8a7d29d4a7429cca7229c4a7029bca6e29b0a6b29a8a682994a64298ca62 else 0x38f4e3b38d8e3438c8e3038b8e2c38a8e263890e223880e1c3868e183858e143848e103830e0a3820e063810e0037f8dfc37e8df837d8df437c0dee37acde9379cd9d366cd99365cd95364cd913634d8b3624d873614d833604d3434c8d3034b8d2c34a8d283490d223480d1e3470d1a) else (if page < 15 then 0x43550cf432d0ca43150c142f90bc42dd0b642c10af42b50aa42a50a642950a03b3cec93b14ec33af4ebb3ae4eb73acceb13ab4eab3a9cea53a84e9f3a74e893a1ce833a04e7f39f4e7739d4e7339c4e6f39b4e6b399ce63397ce5d396ce59395ce533944e4d392ce49391ce45390ce41 else 0x4a352834a0527249c1261497d2504939242490523948e1221487d211483d20047f91f047b91e1477d1d347451c747151b946e11af46a51a5466d1974635189460117c45d516e45ad1604575158454514b451113e44dd13144a91244475117444110a440d0fe43e10f243b10e643850dc)))) else (if page < 24 then (if page < 20 then (if page < 18 then (if page < 17 then 0x50614175059414504d412504540b501540250054004ffd3fe4ff53ee4fb53eb4ea13a44e713934e293824df937d4ddd3714dbd3654d8d35c4d513524d193444ce53374cc132a4ca13224c7931d4c513124c1d3044bfd2f64b952d54b512cb4b112c24ae52b24ac12a74a892a14a59294 else 0x53654d8535d4d053354cc53094c152d94b252c54ae52b14ab52a94a952954a4528d4a252854a0527d49e526d49a525d494524548e523148b522948952214875219485520d48151f947b51e547851d547351bd46e51b5468519d4665195464518d43750d943450c542350894215081419) else (if page < 19 then 0x57615c9570d5c056e15a556895a055e957455c9558555d555555154754f553c54e553854d953454c152a5499520547951d54615175459515544d512544550f543950d543150b54295055411502540550053fd4fd53e94f653b54e8539d4e653954e4538d4e253854e0537d4de53714da else 0x5c757155c517105c3d70e5c297065c157045c016fd5bf16f45bc16ef5bb96ed5bad6e85b816df5b516cc5b256b75ad56a85a8169e5a756975a596915a3d6885a1968059ed67a59e1677599965c5949650593564a5919645589561c5869617583560558055f257c15ef57ad5dc57695d9)) else (if page < 22 then (if page < 21 then 0x61ad861617985d6161852614584e613584c612d845611184361098416101822606d817604d8005fdd7f35fc97f15fad7e95f8d7e15f817db5f5d7d35f257c25ed17a35e8179d5e5978a5df17785db976d5db176a5da57625d857605d657585d557445d0d73e5cf573c5ce97305c9d724 else 0x6ad9a996a29a8469f9a756939a3568ada1e6871a126841a096819a0467a19e2677d9d8675d9d667559d3673d9c76689998665d98f660997365a59626521945651194164c192e64a992064659186451910643d90b641990063b58ec63ad8dc63458d063158c4627589b622988161e986e) else (if page < 23 then 0x6e8dba16e6db966e45b8e6e35b8a6e21b876e01b776da9b696d99b656d81b5d6d71b5b6d59b546d49b456cfdb3b6ce9b396cc9b316cc1b276c99b256c85b206c75b196c61b176c35b0c6c2db0a6c19b036c05aff6bedaf96bddaf56bc5aea6b79ad76b41acc6b29ac96b19ac46af9ab7 else 0x74a9d277491d1f7475d1b7415cf673bdceb7399ce47379cda7361cd2733dcb67291c9071f9c7d71d9c69716dc527121c3c70d5c2f70a5c277089c127041c0f7011c026ffdbfe6fe5bf26fc5bef6fa9be56f8dbe16f81bdc6f5dbd26f31bcb6f11bbc6eedbb36ec1bae6eb5bac6eadba8))) else (if page < 28 then (if page < 26 then (if page < 25 then 0x7bd1ef37bc5eeb7ba9ee97b81edb7b65ed87b5ded17b2deb77aa9e9e7a61e8b7a0de8079f5e7879dde5d7945e4e7935e25786de0d7809e0177fddfb77b9dec77adde27785de07779dcc7725dc776e5db27681d9c766dd877605d7a75d9d6a75a5d61757dd56752dd3d74f1d3a74e5d38 else 0x82aa0a982a209b823e07d817204f81360478112043810a03d80ba028807601a805600b801e00680160007ff5ff97fe1ff47f75fca7f15fbf7e89f887e15f7c7dedf737dc1f6d7dadf5e7d71f587d49f517d39f4d7d2df417ce1f337ca9f297c95f217c7df1b7c51f0d7c15f007bddef5) else (if page < 27 then 0x897225a8966253894224b88f221c885e21588521fd87d61ce87321cb87261c8871e1c6870e1b686961a286861a0867e19e8676194863e18c85be166858e157855a154854614284fa13b849611a842a10483f60fb83e60ec83660d583260c3830a0c082ee0b882d20b282c60b082ba0ac else 0x8eaa3a98ea239f8e7a3968e3638c8e1e3858e123728daa3678d9635d8d723568d523538d4a3518d363488d1a3458cce32e8cb632c8c9e3238c723088c162fb8bd62f38bae2ea8b2e2c58b122c38b0a2c18b022bf8af62bc8aee2b28ac62b08a6228a8a2627b89de27289c6267899a265)) else (if page < 30 then (if page < 29 then 0x9ade6b69aca6af9aae6a49a8267499ae661996e64498a661d983a5fc97ba5e0977e5c4970a5ba96da58c962a58395a255e954e53d94e6523944e4f393824d293224ab924246f91ae468919645b914a44b90ee43690d64138fba3de8f663d38f3e3cd8f123c38f0a3bc8eda3b58eba3ac else 0x9cce7319cbe72e9cb672b9caa7299ca27279c9a7249c8e7229c8671f9c767189c5e7139c4a7119c4270c9c2a7059c127019c026ff9bf26fb9be66f89bde6f69bd66f39bca6ef9bba6ec9ba66e89b9e6e69b966e49b8e6e19b766db9b6a6d89b566d49b3a6cc9b2e6ca9b1e6c09af66bb) else (if page < 31 then 0x9dea7799dde7769dd67749dce7729dc67709dbe76e9db676c9dae76a9da67689d9e7669d967649d8e7629d867609d7e75e9d7675c9d6e75a9d667579d567549d4a7519d4274f9d3a74d9d3274b9d2a7499d227479d1a7459d127439d0a7419d0273d9cf273b9cea7399ce27369cd6734 else 0x27e69f927e39eae7aa9dfa77d9df277b)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def rhs (i : Nat) : Nat :=
  let r := refAt i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r) else prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet) (r-5054))

noncomputable def seedValue (i : Nat) : Nat := rhs (if i<1993 then i else 0)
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
theorem inPg0 : ∀ i : Fin 64, refAt (0+i.val)<10215 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg1 : ∀ i : Fin 64, refAt (64+i.val)<10215 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg2 : ∀ i : Fin 64, refAt (128+i.val)<10215 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg3 : ∀ i : Fin 64, refAt (192+i.val)<10215 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg4 : ∀ i : Fin 64, refAt (256+i.val)<10215 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg5 : ∀ i : Fin 64, refAt (320+i.val)<10215 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg6 : ∀ i : Fin 64, refAt (384+i.val)<10215 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg7 : ∀ i : Fin 64, refAt (448+i.val)<10215 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg8 : ∀ i : Fin 64, refAt (512+i.val)<10215 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg9 : ∀ i : Fin 64, refAt (576+i.val)<10215 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg10 : ∀ i : Fin 64, refAt (640+i.val)<10215 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg11 : ∀ i : Fin 64, refAt (704+i.val)<10215 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg12 : ∀ i : Fin 64, refAt (768+i.val)<10215 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg13 : ∀ i : Fin 64, refAt (832+i.val)<10215 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg14 : ∀ i : Fin 64, refAt (896+i.val)<10215 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg15 : ∀ i : Fin 64, refAt (960+i.val)<10215 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg16 : ∀ i : Fin 64, refAt (1024+i.val)<10215 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg17 : ∀ i : Fin 64, refAt (1088+i.val)<10215 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg18 : ∀ i : Fin 64, refAt (1152+i.val)<10215 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg19 : ∀ i : Fin 64, refAt (1216+i.val)<10215 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg20 : ∀ i : Fin 64, refAt (1280+i.val)<10215 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg21 : ∀ i : Fin 64, refAt (1344+i.val)<10215 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg22 : ∀ i : Fin 64, refAt (1408+i.val)<10215 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg23 : ∀ i : Fin 64, refAt (1472+i.val)<10215 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg24 : ∀ i : Fin 64, refAt (1536+i.val)<10215 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg25 : ∀ i : Fin 64, refAt (1600+i.val)<10215 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg26 : ∀ i : Fin 64, refAt (1664+i.val)<10215 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg27 : ∀ i : Fin 64, refAt (1728+i.val)<10215 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg28 : ∀ i : Fin 64, refAt (1792+i.val)<10215 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg29 : ∀ i : Fin 64, refAt (1856+i.val)<10215 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg30 : ∀ i : Fin 64, refAt (1920+i.val)<10215 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg31 : ∀ i : Fin 9, refAt (1984+i.val)<10215 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inEq (i : Nat) (hi : i<1993) : refAt i<10215 := by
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
          · have h := inPg31 ⟨i-1984,by omega⟩
            rw [show 1984+(i-1984)=i by omega] at h
            exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedOk (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 5161, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet) j))) (i : Nat) (iok : i<1993) : Sat f (rhs i) := by
  have e := inEq i iok
  unfold rhs
  split
  · exact hr _ (by assumption)
  · exact hi _ (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem seedInit (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 5161, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet) j))) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  split
  · exact seedOk f hr hi _ (by assumption)
  · exact seedOk f hr hi 0 (by decide)

def p0 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 280285367581613857 87754430485695970 110415090172626734 95213942570553698) (.w4 132650088619640630 188521179389300922 164736896111808806 131381690461495075)) (.seq (.w4 109009042473688294 5985198070898466 277748712552734130 67626448462087458) (.w4 64109063479559982 15696866469283610 41594814942481750 154604909212274974))) (.seq (.seq (.w4 64811595603710542 182611489027068470 269728110335167502 218046031166774346) (.w4 920405232517294 280146446949747878 225681103381008018 41589192716256850)) (.seq (.w4 9781592609456926 351979017797826 48343350872440838 197674201248367962) (.w4 163751733470633210 279579953540436518 164737935397163298 164878685775662146)))) (.seq (.seq (.seq (.w4 164031520571067026 108584545126518458 254813454116001006 278593150549302946) (.w4 13695254028816606 109989622128643070 251289626818845250 18932437114620958)) (.seq (.w4 110550703847313070 48351159167422122 253961409770359782 73535361329728958) (.w4 261286704327627614 15697162827926822 120404922307124918 151367779517275914))) (.seq (.seq (.w4 66500643007433314 68752232364312450 166001819637451626 156573825350570594) (.w4 64953256574914858 150663529443821362 154465146679792710 275919228444679666)) (.seq (.w4 278879835164319410 131070319317160158 210297471978505418 90708375815003642) (.seq (.w4 50035817276180726 63967144886605538 213998869480541534 95213942570553698) (.w4 132650088619640630 188521179389300922 273067371233874214 235668568642225062)))))) (.seq (.seq (.seq (.seq (.w4 234403091010752770 45254766973619558 16403397123181930 119139607613605154) (.w4 87751909339628878 102810704546302870 156576986352650014 64953256574914858)) (.seq (.w4 150663529443821362 154465146679792710 164733709111991370 277852445712784218) (.w4 227505588306123290 54115039605884238 351845888492926 44550933516845070))) (.seq (.seq (.w4 163049360316105978 217797849605801270 15700762056526922 278598368937054430) (.w4 154041783206092466 64530112011372762 156573825396445770 64953256574914858)) (.seq (.w4 150663529443821362 154465146679792710 276522400766828018 24562014103994501) (.w4 150662919664108010 2749335525200066 72007318962326 46939613978107306)))) (.seq (.seq (.seq (.w4 163052800794235174 193409020683161890 187677085025239218 56087520546594490) (.w4 47502203103943838 245664211717002646 151086368963892458 76777000880115922)) (.seq (.w4 132650088618854174 254808536404660410 2749335525198926 49189218954052318) (.w4 163193271743481334 269728110203309394 111257694128381602 2782887568280558))) (.seq (.seq (.w4 79734206052501717 248162874341787438 109991627840488346 157140919905491782) (.w4 119277372969260606 109142663122849078 99013442435879122 103094932596918062)) (.seq (.w4 156573825377049434 64953256574914858 150663529443821362 154323361262146798) (.seq (.w4 108585502876437254 168506405297656902 70445441652689222 77200793834164602) (.w4 109989699400699210 47506768589430126 276765603210793210 2752122814008070))))))) (.seq (.seq (.seq (.seq (.seq (.w4 104359525600661786 154742837749417826 110698472157285454 246364119581004294) (.w4 42152108469847346 53692852943389970 163049360523067394 353615405056898)) (.seq (.w4 119983345441113338 156573825454114102 64953256574914858 150663529443821362) (.w4 154465146679792710 154323588988870130 65802525003451482 2747690310898850))) (.seq (.seq (.w4 64530112011372438 182611489027068470 165582721201277966 275919228458570314) (.w4 53375219682057906 17243978059940518 53696306309827674 119983689086337026)) (.seq (.w4 275924077369296182 245627057014379034 118996894360341558 23297343806183510) (.w4 261423215621374582 33989634759526022 151508516972863202 101687454717644994)))) (.seq (.seq (.seq (.w4 110698472114816814 58899233825690126 163049360523067394 353615405056898) (.w4 110413196232951034 95213942570553698 132650088619640630 154323588927131834)) (.seq (.w4 120824540554136346 182611845497953246 254808536278178650 269728110203309394) (.w4 274652847480086178 162344367205981042 215822310635405926 154320088464953566))) (.seq (.seq (.w4 164878685775662146 164031520571067026 108584545126518458 254813454116001006) (.w4 162380810217397922 109142620318010497 64670939831535510 108584545138968362)) (.seq (.w4 150663529444482122 70445393281387838 36243556350626258 46803222947103722) (.seq (.w4 64530112030117182 44965642582038466 110412221215873014 95213942570553698) (.w4 132650088619640630 188521179389300922 154323588988866854 253684290073298227)))))) (.seq (.seq (.seq (.seq (.w4 31174291283608778 224972528185574246 154182542169279602 64530112030118094) (.w4 182611489027068470 196719193987812366 96481550580260497 156576986405603826)) (.seq (.w4 64953256574914858 150663529443821362 247208759251899630 196721397169855562) (.w4 191336053641387173 46801217137874262 58059657926482830 352807986069814))) (.seq (.seq (.w4 151927435288052986 68332657092660562 156573825257244462 64953256574914858) (.w4 150663529443821362 154465146679792710 196720757221825610 129271323784975973)) (.seq (.w4 251850815825582330 258895038715725062 104359525668163774 110415090172626734) (.w4 95213942570553698 132650088619640630 188521179389300922 16119375423934758)))) (.seq (.seq (.seq (.w4 192214670878874615 277326663395251973 102952502914780190 114632314461033878) (.w4 107317319359466670 64530112012030234 154742820569024646 276057900046686146)) (.seq (.w4 494232665653250 152912687802811646 44824900823618878 156573825338644470) (.w4 64953256574914858 150663529443821362 154465146679792710 16119151998868554))) (.seq (.seq (.w4 269731816867567062 133915793024851634 134620744233717450 134759639181892734) (.w4 150945034511519466 132931456285478598 64530112012030142 182611489027068470)) (.seq (.w4 269728462584220686 67485633636241131 135604699766523770 136730634034810646) (.seq (.w4 137856568302440246 139263986136846170 140530662187929470 141656596455690146) (.w4 142501614092357570 143380690819420122 0 0))))))))
def a0 : List (Nat × Nat) := [(111,8855364950235573493795),(1964,576514083449733155),(1745,35352914538275942945507878742932384714866847367214),(1153,4722803384265604661283),(332,4077195185759528644117642996899870),(1802,500950811937534316268768605238909492133900),(1397,33400362642185184665191062365427490846),(1789,117609237179922482060483450440889051623018691357210806219298800536487593197582),(1365,120899998340805601793286286),(1159,29080371653408327999615373776265699343),(1018,9935845366148764991431833209255288764211546036574332332799301396173421964824157694995547744570804075801739278)]
noncomputable def s1 := ReplayFast.carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s0,ReplayFast.get4 s0 0) p0).1 a0 = true := by
  simp only [s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : ReplayFast.Good4 f s0) : ReplayFast.Good4 f s1 := ReplayFast.splice4 h ok0

def p1 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 144330686046212073 145738108175716366 146864042443345974 148271460277882966) (.w4 149538136329097342 150382591325048998 146302514128163486 245941975830695026)) (.seq (.w4 89585568360370306 215403431160384262 67627384761419958 154745363190056750) (.w4 154042216991625494 145174080153653410 77058007795043350 144756931492779970))) (.seq (.seq (.w4 774105732288510 46094901187255554 163186417079095546 48349166399849674) (.w4 196681131792072714 42859519706472098 151932705053802510 164878685775662146)) (.seq (.w4 164031520571067026 108584545126518458 161644781558240494 245982176731271458) (.w4 75226732389143377 78324288597068110 32167022278412258 246366254137019442)))) (.seq (.seq (.seq (.w4 220889496045160678 109712377751473338 107737843924926762 151508886486326262) (.w4 78465769139015874 64530112014911382 65093079161309302 247208720607023690)) (.seq (.w4 276627958140045454 32018115762920318 44684159238602774 58055586189083842) (.w4 110552679430030666 48349166301024486 151932705053671434 164878685775662146))) (.seq (.seq (.w4 164031520571067026 108584545126518458 161644781558240494 162346695049679138) (.w4 32061400687386274 8377464809652949 45393438581129442 151508516965911474)) (.seq (.w4 165720361841134486 215822297750111506 156573597707603010 64953256574914858) (.w4 150663529443821362 118855839159358702 182610204959512514 75226572477406282))))) (.seq (.seq (.seq (.seq (.w4 170647556961801990 215686804426530162 118719903502900414 276204062077949022) (.w4 64671270484119742 108865474646181674 26529353717062526 219079840040078)) (.seq (.w4 44965642601825526 110552679430030666 118855839111385318 48349166301028022) (.w4 151932705053671434 164878685775662146 164031520571067026 154465146718981818))) (.seq (.seq (.w4 196681131894051314 213999788764500486 254810795488517618 187674211777806555) (.w4 269027575276047614 274372911312865354 107317319407967578 112523236229710042)) (.seq (.w4 191334069407908750 49470878616847634 26529031587692546 44966995518095554) (.w4 276627507170181142 154323292438994598 153901144499359942 76774269200566358)))) (.seq (.seq (.seq (.w4 165582721023543070 164878685775662146 164031520571067026 154465146718981818) (.w4 16119375289191502 276487216308622806 269729927002528626 26571977135426574)) (.seq (.w4 87330405456747353 34132760269232998 108016325120429106 163331947827102042) (.w4 87754529266794594 156573825257244462 64953256574914858 150663529443821362))) (.seq (.seq (.w4 254810975877141574 154462994942988562 128425752081760639 12177089139379250) (.w4 64530112030119274 182611489027068470 153478923540565006 157843639974071578)) (.seq (.w4 277330400019553966 229480551450218114 91552173642812802 74528211817535750) (.seq (.w4 107453821835352386 246364119609185834 13441729571261526 79732402236362010) (.w4 105203563973642686 70018998608398126 63967144910850898 154742854929811574))))))) (.seq (.seq (.seq (.seq (.seq (.w4 165864187504431690 77057101428100154 58196199371380674 16122454678767302) (.w4 42722265436067286 48202596216012882 48061854459565962 161641702159225802)) (.seq (.w4 247209381918871842 156573825300369926 64953256574914858 150663529443821362) (.w4 154465146679792710 154182525083000306 107171667232654066 4679593569095866))) (.seq (.seq (.w4 13478893720765114 121668299592893541 128425386961209450 246364862668409394) (.w4 42579831185149014 192180577354718642 13443902793255142 212022888176353346)) (.seq (.w4 41589231334261006 40884242514903050 266769375953749342 153478910584356882) (.w4 253828072550895890 247207749815438974 154182524989410330 87752257152160022)))) (.seq (.seq (.seq (.w4 213996378363594542 164878685775662146 164031520571067026 108584545126518458) (.w4 110838548261967086 16117764724427834 269731816867567062 111118192389758642)) (.seq (.w4 130534645468957442 36107315483843874 262549596568223762 64671979153985742) (.w4 150663529443821354 182610204907606310 162346695049681994 26537454269439650))) (.seq (.seq (.w4 178282239360015783 186551026367138957 101684920709357162 132650088619378478) (.w4 108585502917333178 273984096569726022 121107823768440305 125756464261437030)) (.seq (.w4 104362948822240398 213996378363594542 95213942570553698 132650088619640630) (.seq (.w4 188521179389300922 109149698509050150 105378296309519923 113088672970640873) (.w4 273948851928899182 67625172956546234 43141067500226350 21885244228968102)))))) (.seq (.seq (.seq (.seq (.w4 493889270120470 191334022162613502 215822306340308318 154604909212274910) (.w4 64811595603710542 182611489027068470 254809936569502734 196681131894051314)) (.seq (.w4 276487027435835910 53413700680654246 113088020161169682 273950505396674158) (.w4 54115039772086522 44966995477069834 151927435344156662 16115252218502566))) (.seq (.seq (.w4 67626448505083350 110413586934073134 95213942570553698 132650088619640630) (.w4 188521179389300922 275923622210113830 196720778743979698 191337286338413081)) (.seq (.w4 44825502074340702 151934092487360534 151086403302657470 154604909212274894) (.w4 64811595603710542 182611489027068470 254809936569502734 8241570893107698)))) (.seq (.seq (.seq (.w4 257765694274601470 120965496936275578 191334069340410106 54115039636426142) (.w4 351845966480766 11048457644474382 44966995518095406 272122520068099210)) (.seq (.w4 151934543515557122 151227132220084422 247636031147807334 162346695059375318) (.w4 276479287791522290 164878685775662146 164031520571067026 108584545126518458))) (.seq (.seq (.w4 254813454116001006 77338043808783231 128426559550326738 109846595387857754) (.w4 151367779391313694 213993320347011518 95213942570553698 132650088619640630)) (.seq (.w4 188521179389300922 154463158049381450 154743228766131999 164878685775661934) (.seq (.w4 164031520571067026 154465146718981818 254810795488516034 32304169399124015) (.w4 126140890721879022 203157921076549234 33853385459440650 277648352085870830))))))))
def a1 : List (Nat × Nat) := [(1370,25944497747952605237239557806570048016908571369484),(16,9887797121271604674573),(95,5517095210823564121863579200790540),(1266,149915694034843463088210093),(748,91276814259228516012023839),(1397,6383149963587424419875),(188,326704472586386419267792742497903872073760),(1759,39880430176989291955894636006607183903),(1479,275397698331402398593012274094551619373701198904688675),(11,5132033998177837622891593690218531),(1144,46954308496188339701839267815238363101245351395359),(1972,54959074764294911245939955000716732467526762387168094931165910765086287416059920994557984)]
noncomputable def s2 := ReplayFast.carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s1,ReplayFast.get4 s1 0) p1).1 a1 = true := by
  simp only [s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : ReplayFast.Good4 f s1) : ReplayFast.Good4 f s2 := ReplayFast.splice4 h ok1

def p2 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 109707232259022545 49895431889949154 124904523256761426 48062460049294858) (.w4 260583416117398450 247635356979236274 154319147780080854 64530112030118166)) (.seq (.w4 154604909212276674 64811595603710542 182611489027068470 269728110335167502) (.w4 276482156789177418 247668797501280754 495851845255705 112663668742626354))) (.seq (.seq (.w4 277465485406836726 119982344624869598 68332669974548770 166001836817844098) (.w4 156573825350570594 64953256574914858 150663529443821362 154465146679792710)) (.seq (.w4 161645425896791538 70445286122034646 109987427436268970 53277005611998574) (.w4 191334069381173498 54115039636429866 107314385757341054 492591946732778)))) (.seq (.seq (.seq (.w4 44543511739438738 112945410007303418 261287451651932182 154323292655918774) (.w4 67627041210306754 213996378363594542 164878685775662146 164031520571067026)) (.seq (.w4 108584545126518458 110838548261967086 247632543633710754 277464450090992854) (.w4 269728350860943026 202170168791571327 197251297351241254 77335299353281474))) (.seq (.seq (.w4 130820411112229934 76723251643786 26389526805286366 636533525381686) (.w4 260580152084733170 247635356979236274 277464450090992854 153901067189555490)) (.seq (.w4 213993320347011518 164878685775662146 164031520571067026 108584545126518458) (.w4 254813454116001006 161645442941914190 173291501322441222 192324531707511790))))) (.seq (.seq (.seq (.seq (.w4 154322042580698530 1583867044237598 128426950406249738 19070915398796226) (.w4 105349919332565522 40885810231969434 262545803872764522 123356900460269834)) (.seq (.w4 151086403292830766 98732044768973086 110413595524532030 95213942570553698) (.w4 132650088619640630 188521179389300922 275923622210113830 196685594371890866))) (.seq (.seq (.w4 112626746199051354 191335924706384946 67626448461172990 165582721024067374) (.w4 44824900823618122 156573825338644470 64953256574914858 150663529443821362)) (.seq (.w4 154465146679792710 58234845389200458 114915803585649369 108438756631319714) (.w4 58195529250444606 151090079838962618 63967144880312526 166001828227647410)))) (.seq (.seq (.seq (.w4 493184755372646 353319208289534 110413196232951034 95213942570553698) (.w4 132650088619640630 188521179389300922 154323588988866854 259453349273896138)) (.seq (.w4 122654127796717822 278308875094529342 21604680039730490 44966995477069834) (.w4 277465528244574198 64530112043094306 154604909212276674 64811595603710542))) (.seq (.seq (.w4 182611489027068470 269728110335167502 161645443096321098 276311342798541318) (.w4 6970291801754162 122759656353105158 187815159678440622 258893192026068998)) (.seq (.w4 123784842310782154 107737938308570118 46099956349341130 47642914783432934) (.seq (.w4 117164451018904894 150945558429507302 64530112043091842 164735182242252742) (.w4 196689060363179970 493889285196830 10908394459170046 7530814984226066))))))) (.seq (.seq (.seq (.seq (.seq (.w4 48348771162718214 151932705053671434 164878685775662146 164031520571067026) (.w4 108584545126518458 254813454116001006 162349130424848882 207098651328611530)) (.seq (.w4 152917120121113950 19353180862090322 178385490214592078 215822306340308318) (.w4 64671979156869342 156573825396442922 64953256574914858 150663529443821362))) (.seq (.seq (.w4 154465146679792710 276487216394739186 277469960660521458 110973298543858639) (.w4 639638977054362 19359417016323710 153474954775699022 253823824802681102)) (.seq (.w4 277467289205804370 154323588902753750 64530112043094294 154604909212276674) (.w4 64811595603710542 182611489027068470 269728110335167502 162384314910186570)))) (.seq (.seq (.seq (.w4 131379555790165321 110977516337173730 81000744853904390 101687540613975022) (.w4 163895335747651374 11048028228882986 57780334620246438 212908016074754)) (.seq (.w4 150806865409672538 164878685775662146 164031520571067026 108584545126518458) (.w4 154463368699516142 120119938228490530 275924077378867718 199075016781569714))) (.seq (.seq (.w4 19216806846339930 260153309523938966 52289979246904550 57774583697709326) (.w4 70375225361874 151087429723030874 101687454717644994 163614174303553326)) (.seq (.w4 156573825337595950 64953256574914858 150663529443821362 261002373140387054) (.seq (.w4 276487216269296074 109004953708858998 164738184486783774 182610204959512514) (.w4 19351981296950346 151086364668789270 2049246077227214 50040352598204074)))))) (.seq (.seq (.seq (.seq (.w4 109002780352512678 110835391457726662 150806865387000370 164878685775662146) (.w4 164031520571067026 108584545126518458 154041890673857774 774509315293310)) (.seq (.w4 261001441131174818 120119938228883062 276487216408629834 197251794401595910) (.w4 125046360083470930 48063104256377146 152918876922773526 163892166142266806))) (.seq (.seq (.w4 110413161875051050 95213942570553698 132650088619640630 188521179389300922) (.w4 261002373140388938 276487216269296074 154464420880387702 15700391706336754)) (.seq (.w4 178527739585301730 163893441717016630 150806865386869290 164878685775662146) (.w4 188519843544894098 154041890580401782 68333077961840470 132650088619378478)))) (.seq (.seq (.seq (.w4 254808536404660410 218116154037703278 151227054795066921 88315288727494067) (.w4 218073041121511570 64530112030116898 164737828005941814 182610204959512514)) (.seq (.w4 246326127323192394 20199830580692650 33712497702800414 213993320347011914) (.w4 217796256338218042 154604909212274878 64811595603710542 182611489027068470))) (.seq (.seq (.w4 130260321686719502 154041890580402762 109147790387545090 118157327175582610) (.w4 64670961246475298 217796256281986858 154604909212274878 64811595603710542)) (.seq (.w4 182611489027068470 130260321686719502 36103866748571942 181377282959805606) (.seq (.w4 11048195860926021 267477130802305078 41024980015972738 6826066699289374) (.w4 187962906485917014 163612331911355298 156573825337595950 248932338227417386))))))))
def a2 : List (Nat × Nat) := [(132,1280752985151204187747558023228513822389609813450818000305624910651405),(1153,576514083919560739),(1086,90675782569935645094289443),(1854,774689511162052643),(1900,767585090751792234311375413270),(1768,562252020650976126816245609626770069520682307613307859717636626015095571766312721865739862047)]
noncomputable def s3 := ReplayFast.carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s2,ReplayFast.get4 s2 0) p2).1 a2 = true := by
  simp only [s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : ReplayFast.Good4 f s2) : ReplayFast.Good4 f s3 := ReplayFast.splice4 h ok2

def p3 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 188519843544898465 154041890580401782 67630932550287818 182611896985519918) (.w4 150663529528364046 162344358688916482 276487216408629834 113933140887772067)) (.seq (.w4 3313238863578474 196822887198950982 70383776894610 48349655988112206) (.w4 89582574626342242 131384477757147910 46233671668665630 125046360294624326))) (.seq (.seq (.w4 64672060690600214 213996412807350058 150806865386871014 164878685775662146) (.w4 164031520571067026 108584545126518458 154463368699516142 120119938228490530)) (.seq (.w4 275924077378867718 248937397646728882 185141757428436357 275356003469561490) (.w4 102952502921202562 32581654242073518 154182524955729370 64530112045582554)))) (.seq (.seq (.seq (.w4 217796256281988154 154604909212274878 64811595603710542 188522463537992246) (.w4 154041890580401782 131103500972526618 182610204945619826 109847454398616138)) (.seq (.w4 246785962608729007 126319504342715974 172193526138340058 107320888398906042) (.w4 150946962785770930 110832741382556094 163612331911351354 131103500972526618))) (.seq (.seq (.w4 14847940357718018 275212182139372318 48484079821197534 248901792281073138) (.w4 275919511690222842 110413161875054258 95213942570553698 132650088619640630)) (.seq (.w4 188521179389300922 164738184486001738 154041890687750438 88315288727881059) (.seq (.w4 157843207266410127 64671897552359818 156573602089076522 64953256574914858) (.w4 150663529443821362 246364037969024238 254810795488516034 131379963829191455)))))) (.seq (.seq (.seq (.seq (.w4 118149978401606102 173322140458227962 109987457431706458 48061854474634594) (.w4 131097449494812146 261005268034848910 130259192046617034 275924283486441990)) (.seq (.w4 154182520694443086 64530112030118170 156573825396445770 64953256574914858) (.w4 150663529443821362 154465146679792710 191728065106484722 353654103675710))) (.seq (.seq (.w4 151927637151515898 131522792910950898 154182628046868090 154604909212275274) (.w4 64811595603710542 182611489027068470 254809936569502734 162377395639459507)) (.seq (.w4 109142663330205081 127019626979853410 40604537225941510 215822306340308630) (.w4 110413264895152350 64672086565129274 154604909205456682 64811595603710542)))) (.seq (.seq (.seq (.w4 188522463537992246 108585502857433382 16157145366336582 29486223945041485) (.w4 130679446037536330 154326402076970498 154604909212274966 64811595603710542)) (.seq (.w4 182611489027068470 269728110335167502 46379463360748618 16118477656362666) (.w4 105207098740513650 100419344065169198 173320027467749314 215822306340308594))) (.seq (.seq (.w4 156573825340870878 64953256574914858 150663529443821362 154465146679792710) (.w4 225074921243352138 118434180711777670 58059503213808946 215822306340308630)) (.seq (.w4 154182628167979230 209913367821356098 275923390288172538 103092179523013550) (.seq (.w4 95213942570553698 132650088619640630 100420911843709114 108587203770260314) (.w4 58589945855808582 46373902259658190 131382300235072902 161640980490423582))))))) (.seq (.seq (.seq (.seq (.seq (.w4 276484836923350266 150807084360468942 64672086469054746 103098630657083178) (.w4 95213942570553698 132650088619640630 100420911843709114 254812766976678746)) (.seq (.w4 109851182632602638 117729634283199739 58059503349995774 129128013513426582) (.w4 129273209378506118 196405206012858866 128708352378342990 154182628027211002))) (.seq (.seq (.w4 64530112046369522 103098630606492234 95213942570553698 132650088619640630) (.w4 100420911843709114 254812766976678746 261038429498313742 113510451741920633)) (.seq (.w4 162344285724678466 54115374655411006 44966995477069834 190916989332688470) (.w4 151931051489824346 128849051275171322 154322583848816198 98589043755520286)))) (.seq (.seq (.seq (.w4 64530112046368642 156573601961677386 64953256574914858 150663529443821362) (.w4 246364037969024238 108585502835678066 67308196890743878 79167266103822206)) (.seq (.w4 87332428526196358 79730138890961354 64530112011372990 156573602115818058) (.w4 64953256574914858 150663529443821362 246364037969024238 182610204959512514))) (.seq (.seq (.w4 60594456262712394 131805294263998522 130396893004107194 110974668609358782) (.w4 201046798650116858 202875677284305322 107314390075640022 87752257232113954)) (.seq (.w4 154743915788962558 77338554931417674 105207098864637774 100419344065169198) (.seq (.w4 156577974349666242 64953256574914858 150663529443821362 254809936569504838) (.w4 103515460363717646 157980847996734274 253122564081387946 210339192238835914)))))) (.seq (.seq (.seq (.seq (.w4 87752257232115534 64672086480325374 156573602002962218 64953256574914858) (.w4 150663529443821362 246364037969024238 182610204907604118 236935574282148938)) (.seq (.w4 19076129479658890 492591965078658 126459219661489402 82827398629363934) (.w4 130397180759182386 87330268053835402 67347705130584774 154182529284376726))) (.seq (.seq (.w4 99011501044338894 110413586934073134 14145219341257786 156573601892205550) (.w4 64953256574914858 150663529443821362 246364037969024238 182610204907602954)) (.seq (.w4 19779051384052810 44969559572546214 229901273592433598 197951913939504730) (.w4 128426881691489742 154319147818094154 64671884664836294 156573825350567722)))) (.seq (.seq (.seq (.w4 64953256574914858 150663529443821362 154465146679792710 108305917810122226) (.w4 35395909999201334 35853985637008378 33989634736064133 262651770478202270)) (.seq (.w4 100001829223237586 162346544827534418 173318648616520966 352447219041906) (.w4 215822310676693006 196404097911295478 213150742308916694 36381721153569786))) (.seq (.seq (.w4 154182628027335682 64671979104963006 110415090265949994 95213942570553698) (.w4 132650088619640630 188521179389300922 275923622210113830 125330064367191051)) (.seq (.w4 15271059167319386 213993320347011914 353082874203638 124909157533549818) (.seq (.w4 164878685775662146 164031520571067026 108584545126518458 161644781558240494) (.w4 33000930 0 0 0))))))))
def a3 : List (Nat × Nat) := [(1955,8965444072264557355758837023719482),(199,37222461121734383946219165287040663587),(1960,70375254327331),(1964,343044507239936968913865515297465931612195),(1153,7707939609857673055946347739881501),(1854,2118828076410173009531471882858058749999079456),(114,17357283494010996341860222489376617248168530436128),(478,1094416072420232703048752144541),(258,4722690777781171937311),(251,1563334039289536660336734208255878783943920677563704533021)]
noncomputable def s4 := ReplayFast.carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s3,ReplayFast.get4 s3 0) p3).1 a3 = true := by
  simp only [s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : ReplayFast.Good4 f s3) : ReplayFast.Good4 f s4 := ReplayFast.splice4 h ok3

def p4 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 35435372278514669 115335121352592849 73398051268529642 194993845356661770) (.w4 35399058341566230 353082873025342 161641641994290426 124908324291810810)) (.seq (.w4 154182628123413986 64530112040208830 213996408521691746 164878685775662146) (.w4 164031520571067026 108584545126518458 110134860820190446 3310806711638874))) (.seq (.seq (.w4 151227050719511122 163893798269649915 44684601578428406 21743948393939250) (.w4 14183908447945310 35818393034886317 177121438465982866 98592651658073510)) (.seq (.w4 164738283209033518 154604909212275302 64811595603710542 182611489027068470) (.w4 254809936569502734 109147370491773331 493240731115158 130961165885572350)))) (.seq (.seq (.seq (.w4 110410644965097874 95213942570553698 154465146639025974 64530112011376614) (.w4 254808536404660790 108302095175455306 111117686742876563 262405672057897614)) (.seq (.w4 215822310635405926 14147723355291754 101687450420056354 213996378363594542) (.w4 164878685775662146 164031520571067026 108584545126518458 14187078133945582))) (.seq (.seq (.w4 5982131408936417 75227737316462094 34133979923552470 122096778509877354) (.w4 257342498342898862 109142624467747466 101684864772411682 76211302066751622)) (.seq (.w4 165864196001302334 154604909212276674 64811595603710542 67630932451071214) (.seq (.w4 182611896985519918 132650110271425550 223740722896113850 215821589135557877) (.w4 269200340433837346 59043377288516101 70375428392554 3308561522166950)))))) (.seq (.seq (.seq (.seq (.w4 163889846924285274 269167093063818306 154182520694446294 64530112043094298) (.w4 156573825396445770 64953256574914858 150663529443821362 154465146679792710)) (.seq (.w4 151926550338018378 269125695054873582 251009307071283854 98591247023281614) (.w4 110413586934073134 95213942570553698 132650088619640630 188521179389300922))) (.seq (.seq (.w4 35402996898926886 23018432815333779 64530112043093022 154463991356002870) (.w4 254810795488516034 13476952404827203 194993329963076770 118008454956259094)) (.seq (.w4 5705157562407870 2886679785840202 21322393058476050 130820179325164834) (.w4 161642999187315758 35395910086889082 98591307283239202 164738283209033518)))) (.seq (.seq (.seq (.w4 154604909212275302 64811595603710542 182611489027068470 269728110335167502) (.w4 108861557748866122 224974760347933530 12743329170001474 5418395449361650)) (.seq (.w4 87754533433704598 103093579682219822 95213942570553698 132650088619640630) (.w4 77058488776724666 254810795488516034 202843792433287666 91552152290139386))) (.seq (.seq (.w4 79731766560101882 103098630563759918 95213942570553698 132650088619640630) (.w4 109005898633384122 213993702768315174 254810795488517618 216388864233215623)) (.seq (.w4 54114008811898350 44966995477069834 151930793753253878 43846670616958598) (.seq (.w4 107453555546325690 64670939771638050 156573825350567722 64953256574914858) (.w4 150663529443821362 36383945861043438 254806303081831258 161642578347363342))))))) (.seq (.seq (.seq (.seq (.seq (.w4 112522952927778155 196406030714997946 79734953518107802 64670939722877374) (.w4 154604909262866218 64811595603710542 188522463537992246 213994415604306214)) (.seq (.w4 254810795488517618 196404119364999431 192183923154160914 64671884598118294) (.w4 164878685775660842 164031520571067026 154465146718981818 182610204907604774))) (.seq (.seq (.w4 109423888106363978 162344637830600538 64671884706780666 156573602115815210) (.w4 64953256574914858 150663529443821362 100419524537554158 108587203770260314)) (.seq (.w4 202281147645105222 276481499641217822 154181219364575738 164735199422646718) (.w4 154604909212276674 64811595603710542 188522463537992246 246364334434881830)))) (.seq (.seq (.seq (.w4 269726710237567858 224972484171240518 64671553954978298 156573825350567722) (.w4 64953256574914858 150663529443821362 154465146679792710 109423888084737098)) (.seq (.w4 194995382941718362 216384307208722038 225397970386097798 40603098304549694) (.w4 44824900792157846 150945665834227702 64530112040210718 275919215476806242))) (.seq (.seq (.w4 156573601892731910 64953256574914858 150663529443821362 100419524537554158) (.w4 269729927160202222 161644781584452622 109423888106231146 128428999081006938)) (.seq (.w4 108305917782724218 164878685775661938 164031520571067026 154465146718981818) (.seq (.w4 246362053643799578 182610204959512514 77904493215456330 117729926460279338) (.w4 228212183328689278 108438700970153146 68332755912825094 67627384756046270)))))) (.seq (.seq (.seq (.seq (.w4 165582721024067374 103093515454583370 95213942570553698 132650088619640630) (.w4 100420911843709114 213992431300320090 254810795488517618 15273356838606187)) (.seq (.w4 224971669122258778 87753820576355834 275920873239938862 154604909205457926) (.w4 64811595603710542 188522463537992246 35398542882050342 108587203770260314))) (.seq (.seq (.w4 16086137745773638 118437015293856806 131526048458544634 247212276865896014) (.w4 103091290506070822 64530112030120794 164878685775665090 164031520571067026)) (.seq (.w4 108584545126518458 254813454116001006 244919495469244066 3449393463886658) (.seq (.w4 179237117819816942 114180763995145150 13725180030424154 88321172832848894) (.w4 64530112030116058 164031529161263222 108584545126518458 128848497142340682))))) (.seq (.seq (.seq (.w4 70441812390089819 199074218845313287 60026375062487798 87331513605753854) (.w4 126596066123912282 154184796993690418 165016674399357374 112100731666107450)) (.seq (.w4 254389540771793946 246787886705742014 71740986691150 58055453058204914) (.w4 215822306340308674 156573825318719710 64953256574914858 150663529443821362))) (.seq (.seq (.w4 131101903316784366 182610204945619826 183350472637747786 6969991108562153) (.w4 228206256307896418 64530112040209406 44824900792159238 110412543338420214)) (.seq (.w4 95213942570553698 132650088619640630 188521179389300922 131101903410237734) (.seq (.w4 210157069600363082 6969991147882554 13727817237069922 166001836817844118) (.w4 5507 0 0 0))))))))
def a4 : List (Nat × Nat) := [(254,6125797784192576139484494108581919),(1589,190836674662172404447842126854793631666888860200329245),(1912,27203930350151998279901219),(95,673473536440529298035463823372),(251,428365943867873044734685765663),(1740,216409763125392354272605863967957953254928387865690082807644397574),(1601,8965444081029380246439341059186746),(1302,258643679231494835201260086242931154092063),(189,326708460858630501283320482155574207971359),(1376,159216929400961352525717494434656869397293654355638999360236412954)]
noncomputable def s5 := ReplayFast.carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s4,ReplayFast.get4 s4 0) p4).1 a4 = true := by
  simp only [s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : ReplayFast.Good4 f s4) : ReplayFast.Good4 f s5 := ReplayFast.splice4 h ok4

def p5 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 14569635176322433 151932705053671434 154604909212274302 64811595603710542) (.w4 182611489027068470 254809936569502734 154323683362935282 251993026443384195)) (.seq (.w4 165721530077219226 6974564186559082 86485846432514870 244957148390820302) (.w4 26675666267346282 127865636888055466 151509500494157318 63967144955941058))) (.seq (.seq (.w4 102247754592881086 64389516254578494 36383945870870306 77057101431114774) (.w4 254391430608132034 246787886705742014 71740986691150 352176618669298)) (.seq (.w4 44684159020893434 110412543338420214 95213942570553698 132650088619640630) (.w4 161641719278276794 108586748534656654 154326887439864902 118433042599285851)))) (.seq (.seq (.seq (.w4 108438717975825582 64530112012031066 247209996182164022 182615122546990154) (.w4 164313794607486043 235250092871977970 87753416836586342 70018998608398126)) (.seq (.w4 64389516253529886 150663529443821346 165723110713528942 182610204907604110) (.w4 90989308466142282 241864252209956762 112385848971037138 26677629084568730))) (.seq (.seq (.w4 108438717975822778 98589288568656082 64108062752180014 65093079159080730) (.w4 166001828227647410 154604909263786570 64811595603710542 188522463537992246)) (.seq (.w4 213993702639735078 254810795488517618 70441812389954295 64530112030120806) (.seq (.w4 95213942570553698 132650088619640630 188521179389300922 40292019375247654) (.w4 225819925090074626 151931051452727994 128426881682577750 82686618221219402)))))) (.seq (.seq (.seq (.seq (.w4 151508615819626430 64530112040210626 83107438996162502 164738296094459710) (.w4 154604909212275302 188519843544894098 108303551148396838 64248628446302798)) (.seq (.w4 182611489027068470 198762203630078990 82685827875408190 88459423701075946) (.w4 115622811063098430 116182333650963674 151508508415693998 98588790429651226))) (.seq (.seq (.w4 64109063479559982 165723419875018522 95213629039776362 164879295575557942) (.w4 65234946300120178 150663529443821370 188525641791378502 198794963429331238)) (.seq (.w4 71286078403056738 104359027516836530 102810704546302946 165864187410319134) (.w4 154604909175052226 64811595603710542 182611489027068470 254809936569502734)))) (.seq (.seq (.seq (.w4 71598260980178 24565583195215026 127724203593891938 88457508019834026) (.w4 154320805793171758 164735766438678738 95213629039774786 108300858161694518)) (.seq (.w4 165018126191629154 164031529161263962 108584545126518458 186270779740462154) (.w4 186406805511637987 3448818146809882 127163285160006130 128708352378342554))) (.seq (.seq (.w4 150945665866206178 164735199422647026 164878685775662146 164031520571067026) (.w4 108584545126518458 110134860820190446 352287349771270 215827829709668742)) (.seq (.w4 151933881983500386 128426881682577750 150945558462271050 64530112040210714) (.seq (.w4 154604909212275274 64811595603710542 182611489027068470 254809936569502734) (.w4 90993663637818374 64530112030119086 95213942570553698 132650088619640630))))))) (.seq (.seq (.seq (.seq (.seq (.w4 247210112198316218 107038391318677646 107071617087511626 13723273114878365) (.w4 228205942805174262 112524554754003166 107034465629179170 64671884664443170)) (.seq (.w4 156573825350567722 64953256574914858 150663529443821362 154465146679792710) (.w4 258854692954774602 351850173503494 107881871198455030 161638446479114338))) (.seq (.seq (.w4 118152722909169742 64671167404904738 156573825350567722 64953256574914858) (.w4 150663529443821362 154465146679792710 75121939489561674 109143629523393625)) (.seq (.w4 188384053979448490 162905161291470434 60165695216615522 58056071721453226) (.w4 54114008839553334 70461109241014 44826249398779914 151927439583020286)))) (.seq (.seq (.seq (.w4 154041886282158370 164878685775662146 164031520571067026 108584545126518458) (.w4 110134860820190446 47222360217553926 6974555691517370 115900098475655990)) (.seq (.w4 73402131612369594 130397202355260578 153901153098732778 110410528917490110) (.w4 95213942570553698 132650088619640630 108865161145028794 213993702769101850))) (.seq (.seq (.w4 75091226245925902 26670864463104994 55986567331126946 74262169588913) (.w4 24566897361095194 163891045245065478 130960156473367614 75085157408380974)) (.seq (.w4 150945558462270434 64530112030118170 154604909212275274 64811595603710542) (.seq (.w4 188522463537992246 35396588672979238 108587203770255502 26675348475548742) (.w4 178951321094823586 64530112012029578 182611489027068470 75123661906185230)))))) (.seq (.seq (.seq (.seq (.w4 188381107617467673 64670961205577814 150663529443821354 35398800512454950) (.w4 108586748534656026 26675348408311282 6972519801265826 197142716323791670)) (.seq (.w4 39618399741609089 275216008944353998 115903336880998938 64671553952485574) (.w4 150663529443821354 110134860777460806 197142724913729090 198374504295898765))) (.seq (.seq (.w4 107877546343733978 68752232364313022 69315165137340358 132650088619116326) (.w4 154605162667118778 246789716400607846 57109808721370186 75789802578970753)) (.seq (.w4 64530112030116378 166001819637450886 633611901571690 28921766483924670) (.w4 353081771267434 25263407828769550 275214492911078442 27940280616159338)))) (.seq (.seq (.seq (.w4 115903336784924034 153760394127803990 154322575375670118 87754520677388486) (.w4 64108268910610222 110413621388314394 95213942570553698 132650088619640630)) (.seq (.w4 110131798540226746 213993702572755974 254810795488517618 108165180109296730) (.w4 226905758358506466 34134993521411634 199076593968285062 58056071575832238))) (.seq (.seq (.w4 351845918770838 44966995518095374 154323292439123958 161640426461008158) (.w4 11893530208339386 493811945379882 110128388200529922 11893530223280226)) (.seq (.w4 212336968670398 212022295409000450 197106144736778602 246783291080639710) (.seq (.w4 128430704150908066 161638446525386362 153901148793803042 164878685775662146) (.w4 164031520571067026 154465146718981818 77054855092702266 53188546))))))))
def a5 : List (Nat × Nat) := [(614,1337050507137185114865196540054),(1370,93694149376116759097237529),(1302,3549850046582393688401439793373215),(189,3549850036909511360429462405783583),(1376,497708419642609960868525850659),(628,12756578881527823150233525517087592933668646390334694533390364),(533,497704792680557534767107825692),(760,3549850046580917917346495803416604),(552,289610618631857177255092888765756016081214732484689960),(198,1785012996066833600261536482533396),(1432,1427420574925607927615491522933390066560819229),(405,82695393008428295380099802230859880704427327868661826397124419613)]
noncomputable def s6 := ReplayFast.carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s5,ReplayFast.get4 s5 0) p5).1 a5 = true := by
  simp only [s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : ReplayFast.Good4 f s5) : ReplayFast.Good4 f s6 := ReplayFast.splice4 h ok5

def p6 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 182610204761464305 275916659987651658 30051170037500898 103797138387046034) (.w4 131382300205320878 39766223975154622 64672060690596966 156576986446497578)) (.seq (.w4 64953256574914858 150663529443821362 246786546786833646 184899448148008010) (.w4 42298502473258521 70375225362026 184859921500542090 150941705774104630))) (.seq (.seq (.w4 154604909212274974 64811595603710542 182611489027068470 36388416953715726) (.w4 26675348271205490 130960946762550242 164734971848892066 280284713537084914)) (.seq (.w4 154041787497775218 127581310069938447 255934663782892342 64530112022644630) (.w4 217796251987022434 154604909212274878 64811595603710542 182611489027068470)))) (.seq (.seq (.seq (.w4 130260321686719502 154041890580402762 90989099135697719 27660141538643030) (.w4 14566353667425994 28924828976349606 184859431950030190 70409554953338)) (.seq (.w4 42295092101454094 130960156604174898 57073026723158246 77059369094286306) (.w4 154041783206087706 164735199422646490 154604909212276674 64811595603710542))) (.seq (.seq (.w4 182611489027068470 269728110335167502 112098519981038666 48625250147861486) (.w4 254391366267896426 110413161875051058 95213942570553698 132650088619640630)) (.seq (.w4 188521179389300922 154464420850506826 39729932616405282 182185295189181386) (.seq (.w4 775823621952258 110127524886020102 193021736949877874 39618816328139086) (.w4 163892166142136506 29347619992474150 193024491255824634 23011268810444166)))))) (.seq (.seq (.seq (.seq (.w4 40321743545762126 78465854896013574 163471594451045858 156573825337595950) (.w4 64953256574914858 154463368637777714 128566051545616674 74101828920612802)) (.seq (.w4 222018441064159062 68331527605783838 64530112011376614 254808536404660790) (.w4 130959538032283322 35401072669695650 200170669449217034 111113825579108626))) (.seq (.seq (.w4 222013390084313858 112098519923362982 64670939831534574 150806865335486250) (.w4 164878685775662146 164031520571067026 108584545126518458 154463368699516142)) (.seq (.w4 164737046341816610 262939589175221746 125052033729364618 269728423836061302) (.w4 222054166480487434 39764944004388377 61151669211301550 70697363112354)))) (.seq (.seq (.seq (.w4 21180998440517654 275494284163351150 154182524894118538 47220848385526842) (.w4 121075535025603010 99153355251586078 125334208775394746 13728508814622774)) (.seq (.w4 5559575356965174 44543430097174530 77201098737124602 124908324250387666) (.w4 107453555546330682 78465756250968354 110415090172626734 95213942570553698))) (.seq (.seq (.w4 132650088619640630 188521179389300922 108305273578918182 161642599672382474) (.w4 200235341948585278 179236731267386869 44549567605181930 250448946961648902)) (.seq (.w4 124907972063074134 101684920687073194 165582721024067374 154604909212275274) (.seq (.w4 64811595603710542 182611489027068470 254809936569502734 179269308663925818) (.w4 108441836139648053 60171691038807578 61154418083567146 151930802344101486))))))) (.seq (.seq (.seq (.seq (.seq (.w4 218635694603173890 245517199143797338 200204546829780422 183317147942061374) (.w4 150945665725697138 68332665679843614 166001836817844098 156573825350570594)) (.seq (.w4 64953256574914858 150663529443821362 154465146679792710 108305917810122226) (.w4 220994122449355786 250445669910511898 14711046926309206 21750614183186654))) (.seq (.seq (.w4 3731130632313666 151227050618850330 64530112011372438 110413587028185710) (.w4 95213942570553698 132650088619640630 188521179389300922 183349068169548070)) (.seq (.w4 153760342588332993 633320887097334 32440938135880570 151367792402170138) (.w4 178951316906937390 68332030000041122 132650088619378478 254808536404660410)))) (.seq (.seq (.seq (.w4 96483950483837222 178951743071521266 213993320347010966 95213942570553698) (.w4 132650088619640630 247210112198316218 275393653160483914 75227810576927997)) (.seq (.w4 151088022572438654 64530112045584586 99293439904649518 156574082984777666) (.w4 64953256574914858 150663529443821362 154465146679792710 74105667613596746))) (.seq (.seq (.w4 89446566069734590 43278609639738418 118293473432243506 64108062756118162) (.w4 64248628446299930 112100770441269870 44824900835280002 215822302045210158)) (.seq (.w4 154604909212274910 64811595603710542 188522463537992246 247210107878314278) (.seq (.w4 182610204907604110 75226516728421450 112804556587338114 106189929108543826) (.w4 99293031969265414 51581610274392942 114211905845398714 64672060847758994)))))) (.seq (.seq (.seq (.seq (.w4 63967144886601514 165864157430092398 47220848385529794 60870335956190722) (.w4 44824900808020974 222019497613006838 275916956340390934 164878685775662146)) (.seq (.w4 164031520571067026 108584545126518458 254813454116001006 151367792402174450) (.w4 250445939566281710 275359465318190222 64670939694700710 156573825350567722))) (.seq (.seq (.w4 64953256574914858 150663529443821362 154465146679792710 161640327634164810) (.w4 275916956202636378 210194889047645682 64670939694700518 150663529443821354)) (.seq (.w4 166007643654526022 164282012820378210 43284158737484270 118438939535674558) (.w4 64108062756113698 64248628446299930 6411765704495726 110415145988587522)))) (.seq (.seq (.seq (.w4 95213942570553698 132650088619640630 154465146679792710 151930828261760074) (.w4 68475115728769210 102952502914783962 234823997676391090 247207749874031782)) (.seq (.w4 352808108234362 200203713803650298 275356205253722554 151367792402175066) (.w4 70018869759510422 64389516253529886 164737952591054626 156573825396445798))) (.seq (.seq (.w4 64953256574914858 150663529443821362 154465146679792710 108305917810122226) (.w4 183350695757808650 243690390646754485 177121438435838906 241153989196846870)) (.seq (.w4 44832726209332098 114637270628107654 113792253146501342 98591320130918930) (.seq (.w4 110413586934073134 95213942570553698 132650088619640630 188521179389300922) (.w4 275923622210113830 243725493420231738 0 0))))))))
def a6 : List (Nat × Nat) := [(251,52290764389110492642435103),(1577,122515942611002681327957849749841386905616),(1422,497704185376538364236284526608),(1273,168383350831344537954021574518463861744126904714420252),(1302,3509173812468105723316280702001168),(1731,347127894020214701779288557818545499791376)]
noncomputable def s7 := ReplayFast.carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s6,ReplayFast.get4 s6 0) p6).1 a6 = true := by
  simp only [s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : ReplayFast.Good4 f s6) : ReplayFast.Good4 f s7 := ReplayFast.splice4 h ok6

def p7 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 121949774569604197 127722073222744170 178951730198943082 64671309061887174) (.w4 150663529443821354 247208462856817722 182610204907604110 117415960967846986)) (.seq (.w4 91833506921388674 117026565428283514 118853803442898030 187114100871337466) (.w4 351850201154318 151932705053672694 98591320231319098 64108268910610222))) (.seq (.seq (.w4 110413621388314394 156573601960234042 64953256574914858 150663529443821362) (.w4 100419524537554158 108585502835678042 200236707778729030 91833640035227469)) (.seq (.w4 118297038184846854 15270492244872382 243689407257578506 109004249420597390) (.w4 64672086461581206 64108062756112170 64248628446299930 35396588671278754)))) (.seq (.seq (.seq (.w4 156576986522520434 64953256574914858 150663529443821362 154465146679792710) (.w4 269131373009509874 118011998342414990 154604909212273926 64811595603710542)) (.seq (.w4 182611489027068470 254809936569502734 125190632559907739 186555183810940538) (.w4 210194748337755034 166002970692623570 156573825396445794 64953256574914858))) (.seq (.seq (.w4 108865161145026354 64670939831538162 108584545138968362 150663529444482122) (.w4 100001915233602566 234827936241093566 246364119616001206 64672086473249882)) (.seq (.w4 156576986446497578 64953256574914858 150663529443821362 154465146679792710) (.seq (.w4 110135505158741490 35398826282257414 151934331901546994 109149767098764774) (.w4 101685861380852506 110415090172626734 95213942570553698 132650088619640630)))))) (.seq (.seq (.seq (.seq (.w4 188521179389300922 269131373009506598 130397103476114058 164878685775662146) (.w4 164031520571067026 108584545126518458 186590501369222382 130538012659227577)) (.seq (.w4 269161093013635074 156573825218453142 64953256574914858 150663529443821362) (.w4 154465146679792710 256783168077012042 125330570956572038 186553534668803550))) (.seq (.seq (.w4 64671884667590202 164878685775660842 164031520571067026 108584545126518458) (.w4 161644781558240494 17522738733947663 207941878920056054 153193750470397614)) (.seq (.w4 4720574969617422 110131781328245498 196399648283755530 95213942570553698) (.w4 154465146639025974 164031511980870386 108584545126518458 252737576275876938)))) (.seq (.seq (.seq (.w4 238764698960072205 122093673156384106 24559428540632750 53692191709006878) (.w4 211267331360118 215828692997963778 79732496726426834 110410511737096326)) (.seq (.w4 107460015177142770 247208703426889602 183311061993588878 196405695531516910) (.w4 95213942570553698 154465146639025974 164031511980870386 108584545126518458))) (.seq (.seq (.w4 238804564928699466 2885288164655485 40743805674258446 32588350137631870) (.w4 238765132698813114 98591229971338702 154604909169542958 64811595603710542)) (.seq (.w4 188522463537992246 109708194432749862 183311061993593714 254813642984588270) (.seq (.w4 238801906338171918 17527166710128057 170926888783513066 40322791554875774) (.w4 254101537374273686 131523819325686458 243694505419673210 154041783163490594))))))) (.seq (.seq (.seq (.seq (.seq (.w4 154467169678332182 36384001808735730 3448551748600814 153193165392811098) (.w4 51580450593506798 254105548872549050 186552177272626034 182610204852031098)) (.seq (.w4 3448551792385098 217510035214734519 166004469731755110 211336113359930) (.w4 110413196232951030 95213942570553698 132650088619640630 188521179389300922))) (.seq (.seq (.w4 154326432271110438 106189082907022075 132085858828750058 42578418237903818) (.w4 215684854603519098 151227054910544686 102810704546302794 65234946206009118)) (.seq (.w4 165723428540974906 246364252772831850 44965642601825490 44684159020892374) (.w4 156573825338644470 64953256574914858 150663529443821362 154465146679792710)))) (.seq (.seq (.seq (.w4 154323588988870130 76493438641675055 75790279331351222 125330768612494898) (.w4 63967144886603150 156576986447549038 64953256574914858 150663529443821362)) (.seq (.w4 154465146679792710 106471746503810122 192883461767894950 109142671713835822) (.w4 188101131426927354 31596406058457422 5278886341575070 492591946858534))) (.seq (.seq (.w4 44966995518226434 154323292599819318 65375421782757586 164878685775662146) (.w4 164031520571067026 108584545126518458 108305273471571182 47217532584661490)) (.seq (.w4 183317865224279222 269731816750253038 124912065146950839 182610204729606842) (.seq (.w4 192290349246520394 40328035715973982 774058347136714 21744609838039058) (.w4 47217910575472278 212027766098467674 154182524884419774 154604909212275274)))))) (.seq (.seq (.seq (.seq (.w4 64811595603710542 182611489027068470 254809936569502734 53692887308076191) (.w4 99291567197586858 51581627612466822 14710879546838654 186555286931446838)) (.seq (.w4 183310684031884122 154182542169281010 110415090255859918 95213942570553698) (.w4 132650088619640630 188521179389300922 36388417029345574 187643851651353622))) (.seq (.seq (.w4 30050995077843166 250166518523429722 109848751522384558 277047614937173654) (.w4 104360848400391526 64108268910610222 154604909308741402 64811595603710542)) (.seq (.w4 182611489027068470 110134860851907598 164737205253639214 262940100120351014) (.w4 164737205228601994 263003664799043878 121811536899673745 273385601402081966)))) (.seq (.seq (.seq (.w4 111816860186119254 267477075009536282 31315936083121430 238762379503010570) (.w4 109008728913022606 151367792362855730 110133615233009882 130963076977984522)) (.seq (.w4 217796251987025570 154604909212274878 64811595603710542 154464987786188014) (.w4 227502633253671202 64530112011373550 182614667280454198 132648388003435082))) (.seq (.seq (.w4 206393117107130554 54116504180824990 496186883118554 40746799275507714) (.w4 24566772862878842 151367874003931326 110415090201858330 130255893433748538)) (.seq (.w4 131379439848980930 156577742436767182 64953256574914858 130960946816812850) (.seq (.w4 164031511980870386 108584545126518458 164738824571788362 259844669963705842) (.w4 131104514606173118 264835914960543078 0 0))))))))
def a7 : List (Nat × Nat) := [(1254,4868276009366222517825325087612956),(1422,5172611196785054193147334804095011),(1731,23294923806718992115265108371002334038439091240977),(1795,1240305658170136327672420287217569222356575270921575502035032194818062),(1214,1961797850988563370285218523715500836084737920475399856142),(1805,60754905351393928630525969),(104,345748154042077347166871261017283647234065),(1302,52290764420639538794487839),(1868,3529453731382079246756592172130321),(1696,428365943904766532880561332241),(1881,34863197044421308078526438579980839949258219602762192895655719147270705239995736049248853505473765393)]
noncomputable def s8 := ReplayFast.carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s7,ReplayFast.get4 s7 0) p7).1 a7 = true := by
  simp only [s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : ReplayFast.Good4 f s7) : ReplayFast.Good4 f s8 := ReplayFast.splice4 h ok7

def p8 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 92260710275554137 213993320347012014 95213942570553698 132650088619640630) (.w4 188521179389300922 108300858338644262 130957313201079306 275924077378868314)) (.seq (.w4 14427398619433535 118149424451879794 197951286905340830 98591229971338702) (.w4 165723445627520814 163612331824450606 156573825337595950 64953256574914858))) (.seq (.seq (.w4 150663529443821362 254810975877141574 154323369861647990 59181072927265050) (.w4 32445967541797274 109709491551404314 75090019423262143 92256900575333662)) (.seq (.w4 217795259849577002 154319736336617078 67626448504819902 110413586934073134) (.w4 95213942570553698 132650088619640630 188521179389300922 275923622210113830)))) (.seq (.seq (.seq (.w4 98833982489431046 22174609153526590 215260352935430030 99010908405567774) (.w4 64530112020678530 166004465401139766 182610204907606626 130257182005075018)) (.seq (.w4 277081957564879142 103372585043690185 70865334856521478 179518876264499098) (.w4 55240265228819162 496122438942910 15551494611337238 19492749893763634))) (.seq (.seq (.w4 23856531375330226 153901062894981318 69315165137340358 154745934420444966) (.w4 151929423759479398 195839820786500502 150806865387000370 164878685775662146)) (.seq (.w4 164031520571067026 108584545126518458 154463368699516142 107176624785264930) (.seq (.w4 70963614618547 100141043253972050 277045072444853902 157704106176089062) (.w4 194994038761132414 151367779479657090 101684899160328086 165582721024067374)))))) (.seq (.seq (.seq (.seq (.w4 109708177349612134 96335891078513558 163612331884875038 130255915015149614) (.w4 156571566187811106 64953256574914858 150663529443821362 154465146679792710)) (.seq (.w4 269728423814175818 59180712150015650 23720136026555518 151082679666803138) (.w4 154463368496091342 35403709779611062 15833691321047683 106609547347005827))) (.seq (.seq (.w4 268740323638185478 220609554426960602 15270492294289174 22167367781518346) (.w4 107317147487903518 4011342726109362 19773619261866390 66500548595089962)) (.seq (.w4 70018869759511282 64389516253529886 110132142116636450 163892801865714694) (.w4 110413161875051050 95213942570553698 132650088619640630 188521179389300922)))) (.seq (.seq (.seq (.w4 154464420850506826 56197996870439202 29063792489203054 262831264679395330) (.w4 219205138645719630 125048975791168646 22166865339158158 153899774285775526)) (.seq (.w4 101685268496583270 213996412723332910 163475013130066150 156573825337595950) (.w4 64953256574914858 150663529443821362 254810975877141574 269728110313016950))) (.seq (.seq (.w4 178076129210208546 130257164850896670 280318919805964582 107175598191215129) (.w4 151083942401348350 67627371842965710 132650088619378478 254808536404660410)) (.seq (.w4 154463368616415854 1584799062232502 2048718745177170 151367779419360422) (.seq (.w4 123501859879717894 49231168010522262 72132013659413 196406683385922090) (.w4 33989136499805470 238765072692223774 154182520672685494 164735199422647026))))))) (.seq (.seq (.seq (.seq (.seq (.w4 164878685775662146 164031520571067026 108584545126518458 254813454116001006) (.w4 238797413585067682 130535461459134125 199079171094551386 101685844104908422)) (.seq (.w4 110415090172626734 95213942570553698 132650088619640630 188521179389300922) (.w4 262867157723716682 108438709628378281 157697569067699362 132650088619378478))) (.seq (.seq (.w4 254808536404660410 262800488001245478 124912932638884806 215825630787735774) (.w4 60447552297966882 493227643307626 154319250853003266 164878685775662146)) (.seq (.w4 164031520571067026 108584545126518458 161644781558240494 101826113523195547) (.w4 107175585325845450 110975398678699386 70439162549438894 128426559571822742)))) (.seq (.seq (.seq (.w4 109846595387851706 151227050616230086 64109063501187054 102954534505219866) (.w4 164878685775661742 188519843544894098 64671979202219646 150663529443821354)) (.seq (.w4 182610204907605638 262799792257834058 40321292615091894 1622082460390746) (.w4 262867157724106306 151504372227707785 87225406437789902 175993476921630085))) (.seq (.seq (.w4 150945579933701466 109708233125859614 15840717814404443 262829920414927882) (.w4 19070516038536166 151087889361345554 101684899132149966 213996378457707118)) (.seq (.w4 47225839137524802 156574448150322010 64953256574914858 154463372932745010) (.seq (.w4 164031511980870386 108584545126518458 265929408316546122 14709728294273570) (.w4 42579165560898454 44404543936857774 41729625276482758 21884685882294294)))))) (.seq (.seq (.seq (.seq (.w4 52010509933675114 47225143368294078 130397275316231002 154182524986790086) (.w4 64530112040210638 154604909212275274 64811595603710542 182611489027068470)) (.seq (.w4 254809936569502734 35402764990090246 252878313764226058 13725729884017405) (.w4 47219263593842106 125752525883644762 64530112040209894 95213942570553698))) (.seq (.seq (.w4 132650088619640630 188521179389300922 171104906682634534 101689030925946537) (.w4 132650088619378478 182610204907606202 106612690325052490 109429026008796846)) (.seq (.w4 108438709577127922 163327429549031814 150803639758161582 110413174697693394) (.w4 95213942570553698 132650088619640630 188521179389300922 161640310590738726)))) (.seq (.seq (.seq (.w4 91551885887571107 196403110038014102 87751097676794738 213993320347011826) (.w4 156573825337726982 64953256574914858 150663529443821362 154465146679792710)) (.seq (.w4 234682683522915402 1621146291604010 118292219112786614 41735814488329894) (.w4 27520782671090430 10908927078236374 44684163290431902 109846595387852026))) (.seq (.seq (.w4 151931554161696226 150945567052209170 95915276367237406 164735199422647014) (.w4 154604909212276674 64811595603710542 182611489027068470 254809936569502734)) (.seq (.w4 238769560838802438 269731816750253038 13582857896757991 7390468390329678) (.seq (.w4 70392394482070 40322542440746370 157703874117439106 194854306080424034) (.w4 100140188416679050 64671979153594110 194890285159483178 0))))))))
def a8 : List (Nat × Nat) := [(1391,232752374717882226166657687574),(251,6383149949842589245471),(1120,792320313167227029816537767953),(1696,4722717803227361075231),(1958,3356535767982861512839075060550451449754312735),(619,2596309380213084992755351047888925),(1967,636377653052716239503171125283),(697,316950129414089310859845459999),(1384,16474701373450502892263754869368600453150308800742537596295905259700983117776311145045108235341914116)]
noncomputable def s9 := ReplayFast.carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s8,ReplayFast.get4 s8 0) p8).1 a8 = true := by
  simp only [s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : ReplayFast.Good4 f s8) : ReplayFast.Good4 f s9 := ReplayFast.splice4 h ok8

def p9 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 108585502904227233 161640310590739526 2433669273947774 40321859643834802) (.w4 2886920297711214 21322375878606850 153339440061685026 110973032277152010)) (.seq (.w4 19073200411188270 98165435579700166 150945567052209818 156573825340477646) (.w4 64953256574914858 150663529443821362 154465146679792710 36389061260549618))) (.seq (.seq (.w4 275676841878553582 67630932496551053 132650088619378478 254808536404660410) (.w4 217234228611617354 56793054827714738 7389042437850490 47217429490893206)) (.seq (.w4 246364961410585594 100142563526904914 153478214832035582 150945579933831390) (.w4 93665495190671566 213996412757935938 164878685775662146 188519843544894098)))) (.seq (.seq (.seq (.w4 238766081798639910 98164988707537574 111959976986083958 109143002593168362) (.w4 164031511980875418 108584545126518458 114744079169428554 73678336491462082)) (.seq (.w4 2183220159908874 54958562723302374 70972242330754 44826249398779914) (.w4 253826646627910910 151367779517275270 64670939694698774 164738283303536426))) (.seq (.seq (.w4 164878685775662146 164031520571067026 108584545126518458 254813454116001006) (.w4 35396588671274042 275634961724281330 268038091233791086 118293168303178862)) (.seq (.w4 107171664009174066 40604442592743674 351845886789270 44966995518095374) (.seq (.w4 130397919425140726 151367779517275270 64670939694698774 164738283303536426) (.w4 164878685775662146 164031520571067026 108584545126518458 254813454116001006)))))) (.seq (.seq (.seq (.seq (.w4 36383945819758242 19358691211412462 184409135758384794 114489953325089550) (.w4 106610011152128858 215823358680959934 151932808289520414 227509316185296046)) (.seq (.w4 93665413583933730 101684899142764354 213996378363594542 164878685775662146) (.w4 164031520571067026 108584545126518458 254813454116001006 253963046263228627))) (.seq (.seq (.w4 110972083046121534 151367779608631038 64671979076126614 150663529443821354) (.w4 213996378457707118 76111573036502030 2189181406612773 64670939694697446)) (.seq (.w4 150663529443821354 166007643654526022 164421238480245346 151084028135540834) (.w4 63967144886601830 182611489027068470 154745934597917710 276906154854027882)))) (.seq (.seq (.seq (.w4 111115264417797242 154182542069531834 64671897500586186 213994492966274858) (.w4 164878685775661742 164031520571067026 108584545126518458 276943968893342958)) (.seq (.w4 127868458701888345 152350635467802730 122094437647715410 27522148356132526) (.w4 492587670111426 253826646623061238 153901062894588194 154604909212273394))) (.seq (.seq (.w4 64811595603710542 161640310497285358 64530112137726954 182611489027068470) (.w4 261181825557531662 151930111040753277 64530112043097342 154463991356002870)) (.seq (.w4 182610204959512514 252416698181721162 79454152882589350 22166865251076838) (.seq (.w4 275637701713134246 164031511980870474 269729927071076026 275923622128978958) (.w4 238766081797721094 151507245723328155 195139130134597834 222442182397460870))))))) (.seq (.seq (.seq (.seq (.seq (.w4 112942588361247722 64530112088969406 493343666801722 10908394459170046) (.w4 179512030049534166 352808082018514 123361045161641210 164878685775662146)) (.seq (.w4 164031520571067026 108584545126518458 154326432163763438 1196743281771207) (.w4 120964633775113046 90994017012616174 179514422437547430 106616165884953918))) (.seq (.seq (.w4 213009244610694078 150803996431554646 153901062894981318 79729782252835018) (.w4 166001836817845066 108300858300633674 78789142709258 44965642563290354)) (.seq (.w4 44824900816405378 215822302045209358 35403890129703134 164878685775662146) (.w4 164031520571067026 108584545126518458 254813454116001006 109005894385209842)))) (.seq (.seq (.seq (.w4 3454272650124295 164031511980870634 108584545126518458 197950469826911306) (.w4 79029728495602546 203299053817366718 187253532611905642 245382736694938726)) (.seq (.w4 42577743966310634 151227132220608702 102247754592881582 165019732416464702) (.w4 42433712096352194 44965642612311234 215822302045209358 154604909212274910))) (.seq (.seq (.w4 64811595603710542 182611489027068470 161644781589957646 154463158049116450) (.w4 162347468290167015 112947785191457202 59325908819972382 215822306340308594)) (.seq (.w4 154322025498349790 246366967108539898 95213942570553698 154465146639025974) (.seq (.w4 64530112040209850 182611489027068470 13553472840731662 245376294154212090) (.w4 36383945858942394 5559176144162234 40603209961504782 151932705053671434)))))) (.seq (.seq (.seq (.seq (.w4 154604909212274098 64811595603710542 182611489027068470 254809936569502734) (.w4 236939264813765106 269724476839632538 196406902499088975 163045821450623806)) (.seq (.w4 64671884758948430 275919619083274026 215822310635406850 35403890129703134) (.w4 164878685775662146 164031520571067026 108584545126518458 254813454116001006))) (.seq (.seq (.w4 252452579391377906 246366378680851469 110691475662116870 4715120337289270) (.w4 15833072707113722 64671884664441838 123638993870063402 49469396809490082)) (.seq (.w4 14567702287287810 44824900788749442 275638135624243190 154604909212271598) (.w4 64811595603710542 182611489027068470 269728110335167502 154325942544178250)))) (.seq (.seq (.seq (.w4 109848180282916963 103797078187509806 96197314029097634 124204220111326062) (.w4 104361553001383406 64530112032213746 110133615290159714 44965642612313530)) (.seq (.w4 44824900835280498 156573825338644470 64953256574914858 150663529443821362) (.w4 254810975877141574 123779941854679538 51583710567534002 274515959428089150))) (.seq (.seq (.w4 80996879237582190 252416016115633290 18366287361416866 151932705053802510) (.w4 110409640055737778 95213942570553698 132650088619640630 188521179389300922)) (.seq (.w4 161644781665587494 112914354274376322 269168853979698834 21610907686866334) (.seq (.w4 151932705053802510 238766082021461426 154321960992834542 164735199422646146) (.w4 33918018 0 0 0))))))))
def a9 : List (Nat × Nat) := [(564,1962703801382713354442168093369704161021812752),(540,224508667871546436065556726103326400057259194780590115),(536,60755016464261117571825699),(1855,11299862131523054425083739474103975156259625772417343555919903),(697,11437553349377414062115),(258,526793495748106606266943203995200847634463)]
noncomputable def s10 := ReplayFast.carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s9,ReplayFast.get4 s9 0) p9).1 a9 = true := by
  simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : ReplayFast.Good4 f s9) : ReplayFast.Good4 f s10 := ReplayFast.splice4 h ok9

def p10 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 164878685663727969 164031520571067026 108584545126518458 254813454116001006) (.w4 124065724654322699 105767476007344986 123782312731281506 151227054792966830)) (.seq (.w4 211945959524966 123361045161641206 164878685775662146 164031520571067026) (.w4 108584545126518458 161644781558240494 184476372446809526 32448381350251945))) (.seq (.seq (.w4 122658349817334834 493240595848854 44824900816405758 110412324295088118) (.w4 95213942570553698 161642758545147702 112946543990214070 204563891446814578)) (.seq (.w4 108583570152165942 35436235557379146 87048354977225489 70586118986991602) (.w4 72271378297199462 64389516254054190 119137249766999842 95213942570553698)))) (.seq (.seq (.seq (.w4 132650088619640630 188521179389300922 123749706452242726 196402392783461814) (.w4 205407448963292114 163325964872258914 98589043696274410 5565661347907374)) (.seq (.w4 215822310635406850 154604909212274910 64811595603710542 43422224739800302) (.w4 1900460904877494 63967145011776650 204565515028598194 150663529443822906))) (.seq (.seq (.w4 123645659659572294 184440220659321910 112942914768798346 154461345592317810) (.w4 132650088670238390 254808536404660410 153198039991291322 115194675791598922)) (.seq (.w4 70585844228885962 217376569266474406 35255846820318634 98591315870162402) (.seq (.w4 97181205012088838 123641519400488194 58054546818533014 151932705053671434) (.w4 154604909212274098 64811595603710542 182611489027068470 254809936569502734)))))) (.seq (.seq (.seq (.seq (.w4 154323683355857394 39447559881034782 51581610342814470 195415151600405514) (.w4 82686012552320650 87049488846884258 246785339829198470 87754524972354986)) (.seq (.w4 64671622625561330 65093079159080746 97185478546888642 494232670244154) (.w4 353001252390142 123361045161641210 164878685775662146 164031520571067026))) (.seq (.seq (.w4 108584545126518458 161644781558240494 122657430686731702 80435165122890806) (.w4 58617222131813514 123780036429153670 250589091742027210 82825096405392218)) (.seq (.w4 153901067189554230 64530112040210634 123641519400488194 54114859222368298) (.w4 40604575761104910 54958777371000842 151932705053409282 154604909212274098)))) (.seq (.seq (.seq (.w4 64811595603710542 182611489027068470 254809936569502734 154323683355857394) (.w4 192602995911232542 82867427830989834 172899313931455625 64530112012026986)) (.seq (.w4 40606126356632174 151932705053671434 154604909212274098 64811595603710542) (.w4 182611489027068470 254809936569502734 154323683355857394 274932837542824175))) (.seq (.seq (.w4 82826466573222810 35398809247878558 123644126421519618 64530112010325306) (.w4 95213942570553698 132650088619640630 188521179389300922 275923622210113830)) (.seq (.w4 91411662673249290 64671554041219030 164878685775660842 164031520571067026) (.seq (.w4 108584545126518458 192642213368501486 246364914046541141 196402100650316926) (.w4 128848875115842310 275077298772971098 98589795451998406 156575483114620718))))))) (.seq (.seq (.seq (.seq (.seq (.w4 64953256574914858 150663529443821362 77061319128454382 254810795488516034) (.w4 275107634039032882 246364656348503381 99296291751138430 118997233745069262)) (.seq (.w4 275075082561981790 98589795451998406 213996378363594542 95213942570553698) (.w4 132650088619640630 247210112198316218 34134413747362890 192606392369775550))) (.seq (.seq (.w4 110413587017567578 95213942570553698 132650088619640630 188521179389300922) (.w4 117695666580689190 132650088749798754 254808536404660410 40606074699680051)) (.seq (.w4 82683285172980178 90988154280153954 224974787368392694 116887120646839142) (.w4 119982374688984374 151508615892240690 83107456176556478 164735216603040602)))) (.seq (.seq (.seq (.w4 154604909212275282 64811595603710542 188522463537992246 129134189778637094) (.w4 108585502835674162 34802673213838406 51582813007186978 178955234868792450)) (.seq (.w4 116889349764749574 64671553875022034 65093079159080746 120404273709254798) (.w4 54117217372150642 352915357106190 120124379282212090 154604909212275274))) (.seq (.seq (.w4 64811595603710542 182611489027068470 151933894893440014 225008769083575634) (.w4 120826163942071125 119704765280879562 154604909308743982 64811595603710542)) (.seq (.w4 182611489027068470 254809936569502734 129270413226449751 82829734972822554) (.seq (.w4 79876038877451618 78464502100333410 64530112010323862 154463991356002870) (.w4 182610204907604110 60588847183010890 161642281944417402 128426881682575582)))))) (.seq (.seq (.seq (.seq (.w4 156573825350570274 64953256574914858 150663529443821362 154465146679792710) (.w4 69598116522073162 172899313725279274 64108062729110642 150663529443821338)) (.seq (.w4 166007643654526022 126138098976100966 153760394126492362 269412650321514694) (.w4 131100447301371174 193729793634275826 212465613866134 69595918537523202))) (.seq (.seq (.w4 192601956578433518 150945665765410774 63967144879132950 154604909212275274) (.w4 64811595603710542 188522463537992246 77061319018484006 182610204959512514)) (.seq (.w4 95739059187555402 246368131116764234 273525462627193274 234264689870838334) (.w4 80153996206870170 108159141535090534 95915031476769054 164735199422646974)))) (.seq (.seq (.seq (.w4 164878685775662146 164031520571067026 154465146718981818 247208724782194338) (.w4 108587203770255502 175256311475541062 40604391200986378 492591992735234)) (.seq (.w4 215822456705713402 151927439492713738 118433300215173618 204286342120541466) (.w4 153901144501984102 164735199422646718 164878685775662146 164031520571067026))) (.seq (.seq (.w4 154465146718981818 213993702769101882 254810795488517618 204565531040516798) (.w4 164032495517765194 108584545126518458 96800628150967370 90995185240185325)) (.seq (.w4 218497079053191082 108438511905213634 40602995208291442 44826253693616134) (.seq (.w4 151931051679356918 96760684815781194 87754426190730082 70018998608398126) (.w4 64389516253529886 174625066090694434 0 0))))))))
def a10 : List (Nat × Nat) := [(258,576500339084386335),(251,6346256461695170215971),(1368,497708722206115265051980415011),(1954,20554608238084679422769332565014578602515951280157),(1877,20554608238084679422692570610028611959819495260189),(917,4543757459939737545812780393979934),(588,4564039869543389216271362261540892),(1598,20554608238084679219712483550202715206180743135260),(1749,20554608238084679443049247246714715717999077384222),(1376,11364113182690818621475),(1240,26453890943030681381622762168653167824602585401016815497999906635805966826229188202492064206994825246)]
noncomputable def s11 := ReplayFast.carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s10,ReplayFast.get4 s10 0) p10).1 a10 = true := by
  simp only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : ReplayFast.Good4 f s10) : ReplayFast.Good4 f s11 := ReplayFast.splice4 h ok10

def p11 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 156573825351488353 64953256574914858 150663529443821362 110135505065284846) (.w4 269729927002522634 35403254529723406 110694683933184867 51586253144262126)) (.seq (.w4 112665640203261782 248190906620517194 58055427303738378 53692659654525238) (.w4 492591984215214 265643381554479106 151931051489826806 219765249638337886))) (.seq (.seq (.w4 154182524986790178 64671884587503822 164738283303536426 164878685775662146) (.w4 164031520571067026 108584545126518458 110134860820190446 245801520731622446)) (.seq (.w4 97184958934224046 64530112040208278 154604909263786594 64811595603710542) (.w4 188522463537992246 108586748534657318 66645614286312518 11334644270042282)))) (.seq (.seq (.seq (.w4 39759287601666958 42152516321870134 44824892188984442 154323588952563070) (.w4 68332669974417618 165582721024067374 164878685775662146 164031520571067026)) (.seq (.w4 154465146718981818 247210047700405306 151931691500772426 4717980776039599) (.w4 70383780298910 1905232497673350 118152598291546582 130960233867187410))) (.seq (.seq (.w4 68332657089381550 132650088619378478 152351657750237370 182610204945619826) (.w4 169943117865452719 100424317662992154 64672086454634714 65234946238383914)) (.seq (.w4 213996387037546298 95213942570553698 132650088619640630 188521179389300922) (.seq (.w4 266102732797317414 53411413458748821 154182542073601422 253824744032243918) (.w4 153901470897082866 154604909212274978 64811595603710542 182611489027068470)))))) (.seq (.seq (.seq (.seq (.w4 269728110335167502 30196241342635082 109426934223543622 229901037529402298) (.w4 111824058658392634 31315652430070638 70375187087570 40322525254847486)) (.seq (.w4 43840232442368906 187540449316900002 130538953410022090 152349617608658554) (.w4 151367792398897442 105203478074954006 102248798269802286 164737952497076030))) (.seq (.seq (.w4 154604909212275282 64811595603710542 188522463537992246 36384001808732454) (.w4 108586748337396594 174588202401865202 119984951667757291 150663529443823226)) (.seq (.w4 154467169609389126 179230765755434159 118434223591200206 64671884714380574) (.w4 154604909262866218 64811595603710542 188522463537992246 213993702769103142)))) (.seq (.seq (.seq (.w4 179272152000957454 16959788655117413 44828435659423754 215827215706295118) (.w4 186972895141104514 126457566122674870 179233187997748902 104359027375018274)) (.seq (.w4 213996378363594542 164878685775662146 164031520571067026 108584545126518458) (.w4 110134860820190446 275916956208926942 75226572403088882 54120498608146654))) (.seq (.seq (.w4 120683768554782734 184583802415291226 96340271922615758 120826778183337166) (.w4 219765253933567226 32159802573392770 152351683396830110 68330445184504674)) (.seq (.w4 64530112040209302 154604909212275274 64811595603710542 188522463537992246) (.seq (.w4 247206508802150694 108587203770255502 174621119098459206 116883233717554305) (.w4 64670961310567774 150663529443821354 182610204945619826 24564397688262891))))))) (.seq (.seq (.seq (.seq (.seq (.w4 152353800907984162 109846599681639598 164031511980869526 254812766917693114) (.w4 126422919799835662 109565030256412762 210194984455177326 72402658329722)) (.seq (.w4 24285323598302602 131524115779486394 64670961227861626 63967144886601514) (.w4 166004465401139766 165864157440184614 108586748534656058 39871992912876614))) (.seq (.seq (.w4 76353517066191310 64108268920575190 150663529443821338 166007643654526022) (.w4 187008380170998378 108446019504901301 96200037014115002 151367874003930222)) (.seq (.w4 109706841475713778 31603672886609018 215822306340308594 110413586980082162) (.w4 95213942570553698 132650088619640630 188521179389300922 154462866092530762)))) (.seq (.seq (.seq (.w4 92120181950222626 259310581231852378 186973208611196090 40322254662732906) (.w4 112802464863944714 151926859762441598 113789693268005362 151367792402173094)) (.seq (.w4 110413586957797558 77061319086115898 97182583738013634 95213942570553698) (.w4 181064531938182966 265366777092576466 64530112010326310 182611489027068470))) (.seq (.seq (.w4 127832923270614030 75226500483711778 39902421651884158 161645112126932090) (.w4 5140919228501390 76773049606275758 132650088618854174 165864157440577722)) (.seq (.w4 108586748534656058 119521469927461958 109564995896805482 164031494800476294) (.seq (.w4 108584545126518458 118998608177994826 39899419422393123 151508516973118242) (.w4 16256396464983098 187675770848611370 31596513186482266 70379505648762)))))) (.seq (.seq (.seq (.seq (.w4 215829045254489338 152352967712375474 265364195865464158 154322004075544722) (.w4 64108268991484114 165864157440575258 164878685775662146 164031520571067026)) (.seq (.w4 154465146718981818 108586748534656058 173147765865387078 114915846571361574) (.w4 75229915094386866 64530112021465550 108158711923411078 44824900790586678))) (.seq (.seq (.w4 164736896025040886 164878685775662146 164031520571067026 108584545126518458) (.w4 119983345477424366 114882703426392358 39902387236182746 187677085219095330)) (.seq (.w4 353082829117474 24280517624661242 119701883289801202 154322317553110366) (.w4 64108062756114626 64248628446299930 110413617092170350 95213942570553698)))) (.seq (.seq (.seq (.w4 132650088619640630 110131798540226746 108585502835678066 179232522404959302) (.w4 112384607603823831 164031511980869526 108584545126518458 216666579898833994)) (.seq (.w4 161637900919965062 154322132863093946 216701043905334330 187534737073442185) (.w4 64530112022644630 77058372760572470 254810795488516034 113792871542201183))) (.seq (.seq (.w4 85926363438062426 112803409827924182 87048840306695006 70582640181712226) (.w4 87752257229626214 64108268910610222 65234362122831642 164737952591054650)) (.seq (.w4 164878685775663722 164031520571067026 154465146718981818 108585502835674138) (.seq (.w4 113472390878794822 24561481419134162 164031511980869526 108584545126518458) (.w4 12282136615656522 46373395412752418 1901324163022858 803))))))))
def a11 : List (Nat × Nat) := [(1890,347129557137418148156911117819936887824414),(357,110016824868412175078228012),(299,7416023504979258228764),(1240,433317702032734679026320637987),(1082,33400403244151660053716319194413514780),(1273,273616103376016122757687022584132136099870),(1333,18362065869675992098050977293781083222095065014302),(1751,33400707505059656390435624572053422115),(649,1232261122834174447340331529976988177923984764855742955555),(200,2078252544125664444902521800135109667227511068509799063562)]
noncomputable def s12 := ReplayFast.carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s11,ReplayFast.get4 s11 0) p11).1 a11 = true := by
  simp only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : ReplayFast.Good4 f s11) : ReplayFast.Good4 f s12 := ReplayFast.splice4 h ok11

def p12 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 215823642090210081 151931996452621486 128850103549760722 154322656866143870) (.w4 64530112012030146 154604909212275274 64811595603710542 188522463537992246)) (.seq (.w4 213993702769103142 28260826995690510 213993702621123937 216708323903474702) (.w4 216669291245276313 28218615909648934 64530112012031190 182611489027068470))) (.seq (.seq (.w4 187714094972079118 187536635298909337 64530112012031330 247209996182164022) (.w4 182610204907604110 99295826816506954 33714692374728002 91412651698357194)) (.seq (.w4 179234918861704790 64671270506138654 150663529443821354 213993702572760738) (.w4 254810795488517618 246228298767631342 77057127216781562 254810795488516034)))) (.seq (.seq (.seq (.w4 79870820374583547 33715023143308794 192601780593038546 38070442055637242) (.w4 66500548527590450 132650088619378478 213993702682726586 38112451180563470)) (.seq (.w4 185710634258599453 113511306366361182 150804928323980870 164735199422646490) (.w4 164878685775662146 164031520571067026 154465146718981818 108585502835674138))) (.seq (.seq (.w4 108723066508743750 153194385195895006 193725528672375030 12738003319461922) (.w4 211121274815202 40322525254844418 71990599091553378 109566713915971306)) (.seq (.w4 82685587319883990 246785339958954410 151507224151137886 87752257231851714) (.seq (.w4 64108268917820070 65093079159080730 110130454194360942 213993702769101850) (.w4 275916956195949622 154604909199955638 64811595603710542 68333773784290542)))))) (.seq (.seq (.seq (.seq (.w4 132650088619378478 254808536404660410 213713592542797298 150804928309431682) (.w4 154604909212275274 64811595603710542 182611489027068470 254809936569502734)) (.seq (.w4 12743376284587963 5418395449360686 1901306864402582 265784552830437731) (.w4 121668449904297058 269728110277102754 107312452156361786 5565717126779378))) (.seq (.seq (.w4 70383780300018 150804928241927302 252134733339267266 29907633278225942) (.w4 165723428541108846 101970140961378922 132650088618854174 254808536404660410)) (.seq (.w4 154745582348865834 162911787280993322 213711394489042362 39482696015875462) (.w4 16544620003000434 164737939553322218 164878685775662146 164031520571067026)))) (.seq (.seq (.seq (.w4 154465146718981818 247208724782189626 108587203770255502 151928822598800454) (.w4 268177072084327810 59322090463888922 351845869748746 44966995518095374)) (.seq (.w4 161638420614158326 261001149037743238 88601376665440478 154320810087094286) (.w4 151227127925641414 164735182242252706 164878685775662146 188519843544894098))) (.seq (.seq (.w4 28224396984783142 187538946225406986 164031511980869526 108584545126518458) (.w4 69708353478663242 127159853407340454 39484572904522578 43276835666722930)) (.seq (.w4 128567159616770270 70025247973248578 164738296093411102 154604909212275302) (.seq (.w4 64811595603710542 109004545686967534 275916956195949622 64530112012031186) (.w4 182611489027068470 273566724532800526 37936344514495533 109423412228982274))))))) (.seq (.seq (.seq (.seq (.seq (.w4 215823461728060666 151931051560208810 88596944241493974 117728195461975166) (.w4 204567662623131954 87751909337272610 65234362090981166 156573825350567738)) (.seq (.w4 64953256574914858 150663529443821362 77057101470569710 254810795488516034) (.w4 275916956195949622 54115193393749490 44967145848504334 88600835374915250))) (.seq (.seq (.w4 161638326220036358 130400432152186454 154319517377302154 64530112030118174) (.w4 154604909212275274 64811595603710542 188522463537992246 247206508802150694)) (.seq (.w4 108587203770255502 273561849744921670 243968494061420677 31595899049809266) (.w4 234820514353578142 107314368579831034 151934238419523574 28083354632520910)))) (.seq (.seq (.seq (.w4 154322652570128026 151367874003407058 110413586934073134 247206508647751330) (.w4 164878745855395982 154465146722653730 164031520571067026 246364037965483706)) (.seq (.w4 182610204959512514 107320453459057738 16537593336499198 114634311545192502) (.w4 151367874003931426 213994497209994306 246367057340731746 95213624774562090))) (.seq (.seq (.w4 132650088619640630 254808536404660410 109003622353902987 114498324215793887) (.w4 116995483612020778 1907898760140730 243974958145801518 49758869166035474)) (.seq (.w4 54114528546856330 492591951840438 43283364043490554 156573825340871154) (.seq (.w4 64953256574914858 150663529443821362 154465146679792710 151927229165936114) (.w4 30047576207170955 131237765888804074 266067827466898822 154604909212275274)))))) (.seq (.seq (.seq (.seq (.w4 64811595603710542 182611489027068470 269728110335167502 109002295082818634) (.w4 4012222330540254 43418432134906326 122093802085354670 164737866784902798)) (.seq (.w4 164878685775662146 164031520571067026 108584545126518458 254813454116001006) (.w4 266102732593892410 130679690954349613 266068196849552770 204567662551304414))) (.seq (.seq (.w4 199357716892287774 273524393327266674 151227127925248290 64672086479144854) (.w4 156573825350567722 64953256574914858 150663529443821362 247213818723374318)) (.seq (.w4 108587203770255502 273561849744921670 24172400234532013 24139921692102029) (.seq (.w4 208088101260822374 246364119615212326 64530112046368986 65093079176907510) (.w4 156576986446762286 64953256574914858 150663529443821362 154465146679792710))))) (.seq (.seq (.seq (.w4 208118891754101834 114491757156700941 86062492443410442 215823272814380282) (.w4 75790571388210322 192605865066959070 113367489516345006 154322119978847394)) (.seq (.w4 76774269200566718 164738296093411102 154604909212275306 64811595603710542) (.w4 188522463537992246 108585502835675430 127690321766454342 24283451060984670))) (.seq (.seq (.w4 35537313200145082 68336397967103770 132650088619378478 247206508802150586) (.w4 108587203770255502 273561849744921670 76491007537253569 275214471429948118)) (.seq (.w4 35962081255824230 87754447662547954 64108268910610222 77058836648101658) (.seq (.w4 71156973115330 120124379282212082 154604909212275274 64811595603710542) (.w4 80056886 0 0 0))))))))
def a12 : List (Nat × Nat) := [(1240,52895227298917807498297379),(270,273616103376016122757687027088830939553822),(600,956384981415913050869043262780642644831306543101913448458),(567,4315541325473137566590317229357358669375021182),(1733,10669161520560461786666601363562512),(1943,3549850055952159086225174938746915),(610,3673230801531618714440162824151635819720618887604704543814473520484150557321006923805)]
noncomputable def s13 := ReplayFast.carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s12,ReplayFast.get4 s12 0) p12).1 a12 = true := by
  simp only [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : ReplayFast.Good4 f s12) : ReplayFast.Good4 f s13 := ReplayFast.splice4 h ok12

def p13 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 182611489027066249 151933894893440014 118998255979924818 197950342059690379) (.w4 156576986522520434 64953256574914858 150663529443821362 154465146679792710)) (.seq (.w4 76459148565093450 85923885317687402 76775931399701502 165864196000253726) (.w4 80153356334598286 64670961272556794 150663529443821354 178990676955305030))) (.seq (.seq (.w4 110975196992967833 194437007273041550 35960002491780422 64671553884455922) (.w4 63967144885552938 109992877719228718 44965642612311246 164736896025040886)) (.seq (.w4 164878685775662146 164031520571067026 151931871928585914 108724419329985874) (.w4 254812766889509554 190881153323043854 246364119613901606 24285594187404694)))) (.seq (.seq (.seq (.w4 107455518509829138 213993320347012014 120409341776038966 493141703859058) (.w4 120124379282212094 154604909212275274 64811595603710542 182611489027068470)) (.seq (.w4 151933894893440014 269728110414335314 186796278620947466 190632615319111046) (.w4 103096251185305038 64672086479149914 43283484459992874 215822310635406850))) (.seq (.seq (.w4 110413586985849330 95213942570553698 132650088619640630 188521179389300922) (.w4 154463055071091786 96201706699067682 246791584752142806 51583942463265830)) (.seq (.w4 64671553844478974 494232726603562 120124379282212094 154604909212275274) (.seq (.w4 64811595603710542 182611489027068470 151933894893440014 35576109757304146) (.w4 197950341905321269 35543734327511922 219765262486015106 174588210857188958)))))) (.seq (.seq (.seq (.seq (.w4 156576986523306126 64953256574914858 150663529443821362 154465146679792710) (.w4 36389061260549618 16536797852042222 3590130971770934 162344379009043586)) (.seq (.w4 246368895616093534 154178994416325438 64530112043092722 58056024479963074) (.w4 5560292620435466 161643591750320142 164878685775662146 164031520571067026))) (.seq (.seq (.w4 108584545126518458 154323292636124398 154463055083015510 34136625665580639) (.w4 246364660665486694 257346037502516346 22592041336376066 273531522845180558)) (.seq (.w4 40603927374924810 44824905073885342 46801801319351550 215261628565754354) (.w4 154325362684792150 64671979076126614 63967144886601514 166001853998237814)))) (.seq (.seq (.seq (.w4 110415090265952866 95213942570553698 132650088619640630 188521179389300922) (.w4 126418878302851366 258748168038450110 131522904565422946 210194748198946830)) (.seq (.w4 52009994573646826 151227050618850418 64530112043091862 76211302066751622) (.w4 132650088619902782 213996404227903674 110134860846402574 54684701563395710))) (.seq (.seq (.w4 34132704372261702 220610048188812218 122091998271705778 60032057365565082) (.w4 98587252711948930 76774269200567114 65234151637059358 213996412817835834)) (.seq (.w4 95213942570553698 132650088619640630 188521179389300922 22626882237567270) (.seq (.w4 58619459610938829 24278735125028390 259593520761081330 164031511980870474) (.w4 108585502904225466 125752276829934662 124483491959702195 218496147039127462))))))) (.seq (.seq (.seq (.seq (.seq (.w4 217374335733533902 34129582037472238 220611942302289398 125188961634949090) (.w4 150945579933827714 70018998640120014 21608261846107934 59321815603806222)) (.seq (.w4 60869296585639042 71156912422922 55662516317652210 161643591750057990) (.w4 164878685775662146 188519843544894098 177826526110093606 64530112012027186))) (.seq (.seq (.w4 182611489027068470 260437993056439310 165582721117391902 107315725766656643) (.w4 72977775944471498 22591946846437974 151227050576778174 64530112043091862)) (.seq (.w4 46801745530131054 215822310635405926 154604909212275186 64811595603710542) (.w4 182611489027068470 254809936569502734 267582577644212446 196402779325531586)))) (.seq (.seq (.seq (.w4 64530112040212150 215822310635406850 36247421735473650 156573825338645986) (.w4 64953256574914858 150663529443821362 154465146679792710 70306391165475914)) (.seq (.w4 259598464261888506 109987423072754522 101685513392430562 213996378363594542) (.w4 164878685775662146 164031520571067026 108584545126518458 151933894861722862))) (.seq (.seq (.w4 125192238736245379 150663529443820162 22631327392535622 177970738161192305) (.w4 245799541783332482 153901067189554666 1481022898901194 494232663687690)) (.seq (.w4 353082874201342 72045952959738 110413492585694450 215120624791654622) (.seq (.w4 72978317031703498 154604909226035914 64811595603710542 165723445711279342) (.w4 164031511980870386 108584545126518458 46800641590369354 275916926267491338)))))) (.seq (.seq (.seq (.seq (.w4 68893196353379826 124487593492417742 179513662252980258 260442240658770918) (.w4 1480237098011606 194291476488455114 72979352202057854 150945579909974730)) (.seq (.w4 72271803476152526 165582721024067374 31602096787886666 44824900788748654) (.w4 215822302045209358 154604909212275186 64811595603710542 182611489027068470))) (.seq (.seq (.w4 254809936569502734 177822506022932702 35400806262179122 87010998597787298) (.w4 209913896003635346 211883679643932506 228212251968867306 154041886285301786)) (.seq (.w4 72271708976777110 161642058559720366 110413196282629174 199359683955329906) (.w4 95213624774562090 246368895493539638 64530112043096002 182611489027068470)))) (.seq (.seq (.seq (.w4 205795590534401038 233984511919720918 36247421833512958 1485957855118314) (.w4 154183345205480450 64530112043092414 156573825396445770 64953256574914858)) (.seq (.w4 150663529443821362 154465146679792710 35400806271884362 151934350241367050) (.w4 54684706930725823 131383146361848646 205801586322641482 87753747527567822))) (.seq (.seq (.w4 132650088619378478 108585502917333178 168363503145784390 188240108045142106) (.w4 268460613962630122 64108268948885138 65093079152658202 125048619370091118)) (.seq (.w4 110413161875051046 220612977429909794 118150163204213830 194292112072840886) (.seq (.w4 46799211435722778 275916956202636130 95213942570553698 154465146639025974) (.w4 215155444102140514 0 0 0))))))))
def a13 : List (Nat × Nat) := [(1240,6456936926137427525667),(332,4077195185759528513522599651991582),(1901,2676395711353982156532761820991801399921893404),(511,168383350675239319736395606852452439206226487606009886),(1263,359041299933920328258534342691),(1907,343025895958677514723557696148063492939811),(1462,5172512155537245308145540568399907),(1528,1846915562072290119554627110601197533774659394093918799433474301591587)]
noncomputable def s14 := ReplayFast.carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s13,ReplayFast.get4 s13 0) p13).1 a13 = true := by
  simp only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : ReplayFast.Good4 f s13) : ReplayFast.Good4 f s14 := ReplayFast.splice4 h ok13

def p14 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 164031511980873697 108584545126518458 269728423857822794 36241481849542627) (.w4 154319358409120602 154604909212274894 64811595603710542 125049894964761838)) (.seq (.w4 130958460050934762 174586282534835134 64670961362863114 150663529443821354) (.w4 166007643654526022 215153515758686818 111113353214238309 81706034223455066))) (.seq (.seq (.w4 210194713971592846 177825813120485402 101684920687071454 165582721024067374) (.w4 156573825396445770 64953256574914858 150663529443821362 154465146679792710)) (.seq (.w4 35400806271884362 177865232470836234 41312545445846193 2886920260092266) (.w4 269864784711057414 151367775127018306 42154689645973706 161644751492552374)))) (.seq (.seq (.seq (.w4 154323352681778806 68334465230113858 72978317036425838 174586282502851274) (.w4 156578876112569326 64953256574914858 165723445742995250 164031511980870386)) (.seq (.w4 108584545126518458 177830047985638474 115903607463910903 35262529771340602) (.w4 78694575840194 245517199143141382 105627468714542530 34137076755406034))) (.seq (.seq (.w4 153760389789978246 228212569925162386 161639971118980142 130256524876383406) (.w4 151367878257873854 98588695940370710 64530112015698762 165723419951829614)) (.seq (.w4 154604909212276674 64811595603710542 182611489027068470 254809936569502734) (.seq (.w4 35400806271880250 177865232470836234 126142939334515469 88313978789233474) (.w4 71849152870287378 70582206285152262 34135805335248458 112100555721477766)))))) (.seq (.seq (.seq (.seq (.w4 64671081456798142 211461437265086250 97183047643370058 156575783745818234) (.w4 64953256574914858 150663529443821362 254810975877141574 113786764026911798)) (.seq (.w4 36381927248171302 183141622336790178 128425988405528722 109846651221118598) (.w4 21180994182513770 228213355742174870 97186990288213018 124905807364036278))) (.seq (.seq (.w4 66500415370235514 165579624352778994 154604909308744294 64811595603710542) (.w4 182611489027068470 254809936569502734 35400806271880250 177830048098747402)) (.seq (.w4 54677414045326391 113226807739351998 112526122554952662 204564905105754202) (.w4 114071065080566450 263398617106156678 93665422173471750 64530112040208194)))) (.seq (.seq (.seq (.w4 76211302066751622 165582721024591678 493240641196646 44543417235997950) (.w4 154604909212276726 64811595603710542 182611489027068470 254809936569502734)) (.seq (.w4 12287385107763698 34130256285079586 179550470147215570 31178943642537429) (.w4 30189396027444274 106187184543305202 195419150216398866 125751976034506158))) (.seq (.seq (.w4 181058836766594030 113088814718979334 63967145060404710 64530112040208226) (.w4 110133615290159714 12878719312004402 215822306340307254 154604909212274910)) (.seq (.w4 64811595603710542 182611489027068470 254809936569502734 257029877357679090) (.seq (.w4 191758652655864602 216109850133860870 34130256129362942 117308534099214806) (.w4 125189447088805326 64671979104964802 59322279617693482 44824900788748654))))))) (.seq (.seq (.seq (.seq (.seq (.w4 156573825338644470 64953256574914858 150663529443821362 154465146679792710) (.w4 243726855041522762 22869899855200389 114174218365764818 110416773926158990)) (.seq (.w4 95213942570553698 132650088619640630 188521179389300922 257027949010948390) (.w4 191758313353448218 64671979117416966 150663529443821354 254810795488516034))) (.seq (.seq (.w4 191760821617726795 114073843935810366 64671884667454306 44965642567092010) (.w4 44824900832659094 156573825338644470 64953256574914858 150663529443821362)) (.seq (.w4 154465146679792710 246365682948185162 114073977151723067 182611489027068470) (.w4 267583002939558926 70306391165471678 104787227071027706 245519904985648214)))) (.seq (.seq (.seq (.w4 191754937427107478 103096294268409402 493240732031834 254106171843740926) (.w4 151367874006553074 64672086469054666 110415090265949994 95213942570553698)) (.seq (.w4 132650088619640630 188521179389300922 174586282618720550 269731816750253038) (.w4 70586130962813886 249465390879673862 105768227678127494 125050685200993210))) (.seq (.seq (.w4 196403174395020234 164878685775666010 188519843544894098 118151090777033458) (.w4 132650088681248438 254808536404660410 36381721086723378 164740984804679330)) (.seq (.w4 27341486105891110 39766503083280058 92010493926640182 131103823255637573) (.seq (.w4 99998862638909806 157418078544794350 167834602449734198 196403174383619006) (.w4 98589288734460786 64530112046368774 165579615762581426 224271641081877094)))))) (.seq (.seq (.seq (.seq (.w4 110413161875051058 97183936694783606 95213942570553698 154465146639025974) (.w4 118149626249413258 132650088681248438 254808536404660410 36381721086723378)) (.seq (.w4 164740984789474978 216070457904799218 108016024513872174 180923815901861002) (.w4 206817748521911590 36243294176349838 16539882654080610 204562637366689846))) (.seq (.seq (.w4 130256542046031330 174586282547026998 64671979153720302 156573825350567722) (.w4 64953256574914858 150663529443821362 154465146679792710 36389061260549618)) (.seq (.w4 12315945545139183 237079817677247950 98591216960738326 156573825257244462) (.w4 64953256574914858 10625747118393138 633716000227330 19773632184255030)))) (.seq (.seq (.seq (.w4 130255867650708422 118150154554642726 132650088681248438 254808536404660410) (.w4 10665484133666134 131386406263001605 72979395132328938 10629157400419902)) (.seq (.w4 70392420304542 22171589715231290 154182529284377626 98588640028594382) (.w4 165723445627520814 97183210802973762 95213942570553698 154465146639025974))) (.seq (.seq (.w4 130962475759633346 182611489027068470 164736896111807502 113929224004601503) (.w4 204566966643787566 182611489027068470 168920495979564046 80576212892058858)) (.seq (.w4 121813645623887970 153901144386110298 20055115759158798 252557316344054882) (.seq (.w4 178103894957032582 151367779517402742 10626185051571138 35398800534080994) (.w4 275919842578205982 27890230 0 0))))))))
def a14 : List (Nat × Nat) := [(216,673482905615685372750111940625),(1362,60754389148821680914923536),(251,576500339084460067),(423,4077081272001140468150187889811486),(75,557133772657991891171294863376),(212,154165862613460766984241399200756331028364617079570457)]
noncomputable def s15 := ReplayFast.carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s14,ReplayFast.get4 s14 0) p14).1 a14 = true := by
  simp only [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : ReplayFast.Good4 f s14) : ReplayFast.Good4 f s15 := ReplayFast.splice4 h ok14

def p15 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 182611489027064657 36384306731748366 235208441419338314 29910257543743398) (.w4 493824837488170 23714771612402226 33849184984564014 120123442968857886)) (.seq (.w4 68754882439614070 164031494800476102 108584545126518458 269728423836064842) (.w4 35398800512458402 118859004659664543 164031511980870474 108585502904225466))) (.seq (.seq (.w4 129091786775008326 164737935474493590 154604909212276674 64811595603710542) (.w4 182611489027068470 254809936569502734 120829329355480075 50039884439033526)) (.seq (.w4 18932544435848130 493184670046694 151926181157602558 101687454714761506) (.w4 110415090172626734 95213942570553698 132650088619640630 188521179389300922)))) (.seq (.seq (.seq (.w4 108863808292065574 48625198447428258 16537241305416246 42158623767461938) (.w4 153901062894588194 164878685775662146 164031520571067026 108584545126518458)) (.seq (.w4 254813454116001006 117274776750328854 164033182779512502 108584545126518458) (.w4 38216315176197194 33848849864007138 492750878868002 43417839628649726))) (.seq (.seq (.w4 23719530411786298 110413178992791842 95213942570553698 132650088619640630) (.w4 188521179389300922 108868223532339494 251009336100491762 254810795488513690)) (.seq (.w4 272581647888843987 196405304847566033 109846646927203906 493184702550982) (.seq (.w4 35255846828972890 22174368741919798 154319942369611998 101685844102287558) (.w4 110415090172626734 95213942570553698 132650088619640630 188521179389300922)))))) (.seq (.seq (.seq (.seq (.w4 161640327770607910 19493991162086575 154323292564690934 48663308897030342) (.w4 262410559661871933 193302942423254634 130820200706671146 172477264528479634)) (.seq (.w4 130394393321999050 98591668071112354 22167638387263278 110409639854543346) (.w4 95213942570553698 132650088619640630 188521179389300922 193345900917625126))) (.seq (.seq (.w4 130675863919992117 81982840634150274 19071452359628758 194291377708930422) (.w4 211178828423174526 130396944526805706 151367779394192742 66500548514088734)) (.seq (.w4 165579624352778994 154604909212275302 64811595603710542 182611489027068470) (.w4 269728110335167502 161640327635868746 275916956225180454 220642277584866306)))) (.seq (.seq (.seq (.w4 113084055906359153 33854098421779934 63967144854359042 164878685775662146) (.w4 164031520571067026 108584545126518458 254813454116001006 59607589951441942)) (.seq (.w4 42194482451776494 114071232751930541 164031511980870474 108585502904225466) (.w4 120372470588183622 50179647156590334 108156826390563922 63967144956072134))) (.seq (.seq (.w4 164031511980870474 213996064911199930 108868223451204622 50176185233741951) (.w4 79448560662813078 151088400449736030 64530112012030158 109004507042615918)) (.seq (.w4 44965642580334718 23859713849366518 156573825242434590 64953256574914858) (.seq (.w4 150663529443821362 154465146679792710 191726351428426826 19780349679836714) (.w4 109142650258391054 154323292444104694 164878685775662146 164031520571067026))))))) (.seq (.seq (.seq (.seq (.seq (.w4 108584545126518458 254813454116001006 204569817573723158 130396944526805018) (.w4 132650088619378478 254808536404660410 204569817572938022 64530112201558042)) (.seq (.w4 182611489027068470 271872965524917262 224831524329161241 120826073726779438) (.w4 271838025833581898 44973334848799282 32300290843673126 151932851241815090))) (.seq (.seq (.w4 161642268897777766 36381721025513118 151367779517271098 110410528917489646) (.w4 95213942570553698 132650088619640630 188521179389300922 275923622210113830)) (.seq (.w4 109846625541325835 131941457656873494 80859925606373462 151088404747850410) (.w4 64671979076784334 213996404227901226 44965642580332134 110412539043452918)))) (.seq (.seq (.seq (.w4 95213942570553698 132650088619640630 188521179389300922 130961165921882406) (.w4 219237144786440778 18795444785712713 151084972958882114 19775680919965902)) (.seq (.w4 151932705053802510 164878685775662146 188519843544894098 154323683362804210) (.w4 204425228414684182 64530112043096002 182611489027068470 154463372994481166))) (.seq (.seq (.w4 118296239354452291 87754529158529970 213996378363594542 164878685775662146) (.w4 164031520571067026 108584545126518458 229093222852531438 2183503459716385)) (.seq (.w4 234827489397640166 204425228414687554 68332669974546682 166001836817845066) (.seq (.w4 19777575125586530 151932705053802510 154604909212274298 64811595603710542) (.w4 182611489027068470 161644781589957646 108865156827909770 154466577006922758)))))) (.seq (.seq (.seq (.seq (.w4 269731816750258678 22313096203241723 215264493268831262 64530112011372794) (.w4 254808536404660790 108302095175455306 233840050848208982 227545565860267018)) (.seq (.w4 105911254408960173 111119765614696178 109848966213207062 227503634088269702) (.w4 219201105770643562 87754524974846242 64530112046369610 110415090267001442))) (.seq (.seq (.w4 95213942570553698 132650088619640630 188521179389300922 161640963407682634) (.w4 130397919531830922 269728110193482230 3730167489601186 111118958141441066)) (.seq (.w4 209636973843389274 493240690871738 161641641994290430 235387445862141562) (.seq (.w4 154327076298889718 64671979153985742 110415090265949994 95213942570553698) (.w4 132650088619640630 188521179389300922 275958806582202662 154462754474236449))))) (.seq (.seq (.seq (.w4 232149603159802891 109987436019783202 269164473240849754 62981922389822386) (.w4 64672086617293454 275919271356335914 215822310635405926 156573825318588638)) (.seq (.w4 64953256574914858 150663529443821362 154465146679792710 164737226737523786) (.w4 114035765940395506 111114740513701990 105346023845205926 93665413583801370))) (.seq (.seq (.w4 44965642582034242 110412539043452918 95213942570553698 154465146639025974) (.w4 154323683362804210 275919271190924902 64671979264350146 150663529443821354)) (.seq (.w4 114110694823498822 104782987930571573 157138213996009634 273245443748466186) (.seq (.w4 102952503019244326 62139623468637018 247209412173039358 36384598658452966) (.w4 33916530 0 0 0))))))))
def a15 : List (Nat × Nat) := [(345,27204004128119994351722531),(1960,8590524451),(748,67704015294965043150839843),(258,65157085232319800447457828645654759637319952166098092974316605882830453374970821880397859)]
noncomputable def s16 := ReplayFast.carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s15,ReplayFast.get4 s15 0) p15).1 a15 = true := by
  simp only [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : ReplayFast.Good4 f s15) : ReplayFast.Good4 f s16 := ReplayFast.splice4 h ok15

def p16 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 44824900808016905 123642816431593462 151508615768116858 99012007917195550) (.w4 64530112046369610 156573825396445770 64953256574914858 150663529443821362)) (.seq (.w4 154465146679792710 275919271394352626 352807969915915 129268751010694042) (.w4 92115480205790570 118859824886647862 196404566038351494 62981922496517626))) (.seq (.seq (.w4 98591229971337506 156573825257244462 64953256574914858 150663529443821362) (.w4 154465146679792710 275919271394352626 9922938925849078 91550803586649678)) (.seq (.w4 132226484627245626 197953271163459974 64671884664836306 164878685775660842) (.w4 164031520571067026 108584545126518458 254813454116001006 92155006845783158)))) (.seq (.seq (.seq (.w4 120404853339784049 118433562228230614 96200230283578246 61573804477319942) (.w4 352808026839898 125331369998615802 154319646086860414 213994535903498450)) (.seq (.w4 36385552252734530 154604909366414454 64811595603710542 98591668060755182) (.w4 132650088619378478 254808536404660410 246328601374954082 62981922389431758))) (.seq (.seq (.w4 64530112040210062 164878685775663690 164031520571067026 108584545126518458) (.w4 254813454116001006 114600648703155874 3589881954895870 43283243993208986)) (.seq (.w4 196402955430334686 51863686514678618 151367874006549134 64671884664705306) (.w4 156573825350567722 64953256574914858 150663529443821362 154465146679792710))))) (.seq (.seq (.seq (.seq (.w4 233843757423074802 168678812649589786 102108948746175498 105204629095782854) (.w4 132650088619378478 254808536404660410 114210698852993023 71995439675283670)) (.seq (.w4 132226484583206570 233841377956795302 275919271306924706 64530112040211046) (.w4 493240588243554 130538657067762942 164878685775662146 164031520571067026))) (.seq (.seq (.w4 108584545126518458 254813454116001006 72027119254573554 3733028875341149) (.w4 220325691447647894 493240553773914 130538657067762942 92116012621041086)) (.seq (.w4 151367878314889714 167836591054721226 64530112040207370 275919271311381090) (.w4 95213942570553698 132650088619640630 188521179389300922 168716840455442726)))) (.seq (.seq (.seq (.w4 121671409148567197 99152045209099862 123360396542410758 153760394126492254) (.w4 213994536013208866 154604909259328578 64811595603710542 98591668060755182)) (.seq (.w4 109146975308678958 112246378425292710 132650088620165734 108586748474495162) (.w4 275916999176685278 130220173264493046 154041783206090798 154604909212275274))) (.seq (.seq (.w4 64811595603710542 182611489027068470 254809936569502734 124342462184200239) (.w4 125612046164888946 151089237951842570 64530112045584586 112244647498028994)) (.seq (.w4 132650088620165734 108586748474495162 49470723970107094 153899838939402858) (.seq (.w4 99189446017091294 101686578589797833 132650088619378478 182610204907606202) (.w4 44972212977245258 99153372330266846 217794074475043698 112243058361307426))))))) (.seq (.seq (.seq (.seq (.seq (.w4 95213942570553698 154465146639025974 64530112040211046 182611489027068470) (.w4 269728449699318798 233843757243110074 262971661758596106 81704071363496650)) (.seq (.w4 161640774332259186 98588489676294714 164738283209033518 164878685775663718) (.w4 188519843544894098 213007299092615462 275919271408243386 132650088620165734))) (.seq (.seq (.w4 108586748474495162 120964749599607355 122652731914126466 161643591959119098) (.w4 124201875117641950 109988952162241974 104782266437930242 197953271091762086)) (.seq (.w4 213009519458720602 110130394067438682 36387776984322526 98588605692449058) (.w4 64530112046369610 213996408521691746 164878685775662146 164031520571067026)))) (.seq (.seq (.seq (.w4 108584545126518458 254813454116001006 124166760681245814 101685887144760214) (.w4 132650088619378478 108587203770257594 63546401466160198 233871631780480770)) (.seq (.w4 104782992225538869 154323451459344546 104361466996396242 112240116266109870) (.w4 156577974231572130 64953256574914858 150663529443821362 132225900553114862))) (.seq (.seq (.w4 182610204959512514 35260020577901642 98871910309891662 151508615802459710) (.w4 64671897549738270 156577974231566122 64953256574914858 150663529443821362)) (.seq (.w4 132225900553114862 182610204959512514 5982121874267210 274650671120843586) (.seq (.w4 45674436906782186 31597041511105246 351845899764326 44547278430601230) (.w4 273245447898727674 43139070468233206 130538055694356702 63122698627911102)))))) (.seq (.seq (.seq (.seq (.w4 151086403240264174 64530112045584594 154742854929812214 110839192467737666) (.w4 213998869480539146 95213942570553698 132650088619640630 188521179389300922)) (.seq (.w4 161644781665587494 143486239640551919 144189901313347542 144893580165845462) (.w4 145878725405249470 146160183202746286 146723115976691614 147426781944156046))) (.seq (.seq (.w4 148130452206849914 148834118174314346 149678530220199766 83532275790712714) (.w4 138702977519388762 150384133227352238 167695110616715306 148693750018934030)) (.seq (.w4 63825995189782290 492591994439282 215825334333801722 151927435233267730) (.w4 149395560689899102 154182542146473598 64109037790499022 65234151669434138)))) (.seq (.seq (.seq (.w4 137152876566087482 136026942298459954 134901008030830354 133352852707938030) (.w4 132931456285478598 215403332404711614 154745363284300386 154042216991625494)) (.seq (.w4 36384010285420706 161641435864304498 112244303891464686 64530112045588130) (.w4 164878685775665090 164031520571067026 108584545126518458 254813454116001006))) (.seq (.seq (.w4 3595121809068063 221597641591164262 75227922021162466 89022609819112898) (.w4 154182628045950450 93524676097937614 164735182242253650 99295230900636738)) (.seq (.w4 64672060722058854 164878685775660842 246925901212355218 111113357346152098) (.seq (.w4 65234838916372042 150663529443821370 213996228123497710 254810795488517618) (.w4 102108931708522718 109987461879372230 128289730547357658 200117722))))))))
def a16 : List (Nat × Nat) := [(230,68006246749876397495664675),(1547,110506690592803),(258,52781390331939),(123,4648935330532150312995),(1031,42041703573368180212841058429550559267),(1392,2843689419778894233859902486192798096603578403),(1526,285599309620587893665033627322855052907023962639757619099159389376266169792281932677062394395162679992349)]
noncomputable def s17 := ReplayFast.carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s16,ReplayFast.get4 s16 0) p16).1 a16 = true := by
  simp only [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : ReplayFast.Good4 f s16) : ReplayFast.Good4 f s17 := ReplayFast.splice4 h ok16

def p17 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 89019165266742549 105205891924036658 201754707993629258 64672060874493046) (.w4 193163167187142442 154604909212272242 64811595603710542 182611489027068470)) (.seq (.w4 269728110335167502 88634142867004490 102108172461217029 63967144886603978) (.w4 164031529161263222 108584545126518458 165864166030515274 27097139915036635))) (.seq (.seq (.w4 102671354374195598 234122337554602438 202596405718878302 273244537420712838) (.w4 27515877816079810 151932705053540358 151227132220608802 75649610540976310)) (.seq (.w4 165720344660740970 161640151542469226 112244303891464686 156572425098038166) (.w4 64953256574914858 200770447652226866 65093079173632302 246365571252032054)))) (.seq (.seq (.seq (.w4 213996228123497710 254810795488517618 209774399858054595 251290258128177262) (.w4 130683002210556958 151223086402834014 64109063490963558 165019771081525018)) (.seq (.w4 201750219672982122 64530112045583478 95213942570553698 275923381501101878) (.w4 65234838916372042 150663529443821370 159812131929660250 182610204959512514))) (.seq (.seq (.w4 169524082548776010 202593931790980938 89024190412430282 215825574930615938) (.w4 159808073010316538 66503078333978186 64109063490963558 65234151669434138)) (.seq (.w4 165019427567765306 161644523819176554 112244303891464686 213993320347011990) (.w4 95213942570553698 132650088619640630 188521179389300922 275923381678051622))))) (.seq (.seq (.seq (.seq (.w4 60588275809754610 128423961022503834 210336026992249910 251291477853278574) (.w4 130678359501904926 151086403301612590 102811945874952402 103093579681695518)) (.seq (.w4 275919271344937818 213993320347011990 95213942570553698 132650088619640630) (.w4 188521179389300922 210375137008619814 115757410959164105 151082636613193210))) (.seq (.seq (.w4 196016751990214866 115757410960081657 115796383627808286 248192143413548305) (.w4 115757518337281286 151367775219684802 69178528391860426 195980244808566722)) (.seq (.w4 77197868959337310 156995685572479914 104078540280893810 99017161819494894) (.w4 64108062756113326 64248628446299930 246364119583887982 104360273039788806)))) (.seq (.seq (.seq (.w4 21609735020414766 10908119609573390 27515538330682078 44824900832662898) (.w4 212805075144990 210336812965233910 164878685775662146 164031520571067026)) (.seq (.w4 108584545126518458 246931699501569262 154042114026053282 157000331810279714) (.w4 64672060738574146 275919271310722858 156576986522520434 64953256574914858))) (.seq (.seq (.w4 150663529443821362 154465146679792710 173004262553755122 104782975045536822) (.w4 157563282679601314 88602587785269618 44824900808017522 21468885944309750)) (.seq (.w4 154321686216252266 104361466996396242 64530112046369534 103098630608194626) (.seq (.w4 154604909308746586 64811595603710542 182611489027068470 269728110335167502) (.w4 145206434189614154 227786053787785593 77056839408224786 79729765046225946))))))) (.seq (.seq (.seq (.seq (.seq (.w4 65234151637583662 150663529443821370 182610204907606610 269728110335171658) (.w4 129239151417560182 120830325679265042 151227050566291846 213993320347011518)) (.seq (.w4 215822310635405926 156573825318981854 64953256574914858 150663529443821362) (.w4 154465146679792710 97922817105402954 20480991797511013 109989119671468794))) (.seq (.seq (.w4 151367792356038830 64530112046371018 246364119686515830 164878685775665090) (.w4 164031520571067026 108584545126518458 254813454116001006 248162161434234426)) (.seq (.w4 10345023604457850 129268497626895158 151227050615705810 154323361298189882) (.w4 109148683692248566 213290350217074286 158967870130032218 125750528632101038)))) (.seq (.seq (.seq (.w4 58055053792581962 211765539438902 44687556314857482 253265182728324346) (.w4 43562889186580470 130115843228113770 151367874006552606 64671729978118346)) (.seq (.w4 102811847017826090 164737952496027422 110415090267001446 95213942570553698) (.w4 132650088619640630 188521179389300922 112245923252867366 161644523750235810))) (.seq (.seq (.w4 15411172795711982 118430710311355426 77201897671298046 64671554010028586) (.w4 352288449300266 130538657067762938 164878685775662146 164031520571067026)) (.seq (.w4 108584545126518458 161644781558240494 13166889238237474 7113820946629942) (.seq (.w4 26811318537489398 27520688116401166 31597041499570390 125326744117903366) (.w4 111535827510166774 264522695815272778 132086769278852126 62841197784534654)))))) (.seq (.seq (.seq (.seq (.w4 150804928339577966 102811847088214226 165723114914514718 154604909212275306) (.w4 64811595603710542 182611489027068470 269728110335167502 110839192467741770)) (.seq (.w4 17386012811265034 199356806401133647 221592290070433194 122654304049372642) (.w4 151227050618720546 64530112046369214 156573825396445770 64953256574914858))) (.seq (.seq (.w4 150663529443821362 254810975877141574 154463158150303166 89162063157829139) (.w4 123082323167091154 157841884337477934 229334505479019474 122794423062432550)) (.seq (.w4 251286796310354826 124063886335613982 43143575759558646 123219435709206750) (.w4 93524680393165902 67627547954710746 64672086463941450 102811078218680106)))) (.seq (.seq (.seq (.w4 65234151637059358 110413587018090298 103091320726293622 154604909308746586) (.w4 64811595603710542 182611489027068470 269728110335167502 110866487030914122)) (.seq (.w4 253265324455038373 151929904807480634 123358317868424734 109147306076736942) (.w4 111259485071023070 65375421657975886 102810704546302794 110415090172102430))) (.seq (.seq (.w4 95213942570553698 132650088619640630 188521179389300922 112245923252867366) (.w4 17423782558113442 101686836191892373 132650088619378478 269729927084183738)) (.seq (.w4 112245923171732494 12603565527244450 251990475056942306 102394109950105094) (.seq (.w4 104782266376063510 70018869759511470 103092170932815794 154604909308746586) (.w4 64811595603710542 128564698631312622 102812744829570566 105100725273298718))))))))
def a17 : List (Nat × Nat) := [(123,567496988590178339),(787,9408618661905292656675),(746,3885799155549874771757042105804272607650611497620537059375024165696959833329677656093)]
noncomputable def s18 := ReplayFast.carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s17,ReplayFast.get4 s17 0) p17).1 a17 = true := by
  simp only [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : ReplayFast.Good4 f s17) : ReplayFast.Good4 f s18 := ReplayFast.splice4 h ok17

def p18 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 182611489027066793 275919271394348046 189330313728037450 202597140158288594) (.w4 200766904144960458 156997472400772010 201469320423214150 99296454953212898)) (.seq (.w4 131382399132965862 246925841081503378 103090740763757646 104359525668428634) (.w4 68752232364312418 64109063490963558 65234151669434138 164737952591054650))) (.seq (.seq (.w4 156576986447549010 64953256574914858 150663529443821362 154465146679792710) (.w4 275919271394352626 210476866295268362 64671979135504014 150663529443821354)) (.seq (.w4 182610204907606602 78889140223974474 181065180575766126 100846049194608866) (.w4 93522455559868862 76774608536930146 165019732499960430 99292198662115946)))) (.seq (.seq (.seq (.w4 154604909206640230 64811595603710542 251289502169109742 206536299340697258) (.w4 213993320347011914 36381171225528034 164031494800477034 108584545126518458)) (.seq (.w4 269731816820907082 162903997145189171 32862828477612746 125330665471411226) (.w4 100841427807701138 51299778749728158 351845888492726 44966995518095374))) (.seq (.seq (.w4 111397585399386482 251290399770089462 89021097842120998 132085274682529382) (.w4 154324958969269886 151367874003931334 99012007917064470 102810704546302794)) (.seq (.w4 65234946206009118 165864187504428858 154604909212276674 64811595603710542) (.seq (.w4 182611489027068470 254809936569502734 161638888823655542 61433805658199902) (.w4 269724506938999278 113645631565895407 211320669616147930 130118308581809010)))))) (.seq (.seq (.seq (.seq (.w4 161643308361127838 154041886285305694 64671979074030182 156573825350567722) (.w4 64953256574914858 150663529443821362 154465146679792710 61435339140832754)) (.seq (.w4 36381171226314466 221454072739241634 204422518357827082 123360177492528586) (.w4 61996764339572142 154319766246852306 64671979153985742 150663529443821354))) (.seq (.seq (.w4 269729927084183846 275923622128978958 3596114099209227 154325122306740746) (.w4 164735908175483166 227643997765176386 93667299009956894 156577939926353730)) (.seq (.w4 64953256574914858 159810809001346866 98732384174019262 154465146639288126) (.w4 64671979270114422 150663529443821354 182610204959512514 251290579240197194)))) (.seq (.seq (.seq (.w4 117306579919244786 102810219406626278 36384010201270046 109148869431729314) (.w4 93669218888390566 156577939926353730 64953256574914858 104361561517655858)) (.seq (.w4 64671979200519002 150663529443821354 182610204959512514 247487016332401738) (.w4 43699099657634266 124908122351404354 201191758196051578 101686020198701882))) (.seq (.seq (.w4 110415090172626734 95213942570553698 154465146639025974 227646248466842634) (.w4 269729896942472222 65375421898755190 182611489027068470 270467201117920330)) (.seq (.w4 101542701394625049 211881661064478734 151926180959950838 270431076163980474) (.seq (.w4 154182529284379122 64671979156607182 110413621387921194 95213942570553698) (.w4 154465146639025974 227646282620275734 269729896942472222 65375421898755190))))))) (.seq (.seq (.seq (.seq (.seq (.w4 182611489027068470 174276448910515274 214960983966670 47925119886892006) (.w4 246362384278292186 201185586078092574 113931989875366714 217795272698301830)) (.seq (.w4 151371421627125386 64530112043092886 164735182242253674 164878685775665090) (.w4 188519843544894098 257902557761573158 82127044143680570 275919271408244646))) (.seq (.seq (.w4 132650088620165734 108586748474495162 120119934034157063 125048735236955678) (.w4 164737943967829642 110134955199499286 269729896942475590 65375421898755190)) (.seq (.w4 182611489027068470 262167009314675786 112803006075444537 49476346067098130) (.w4 44543430096912946 154323292599813374 153901144499228870 156573825351619146)))) (.seq (.seq (.seq (.w4 64953256574914858 150663529443821362 154465146679792710 108868867763543538) (.w4 60588134274532362 37226528350733654 119982597959516614 130682276530822174)) (.seq (.w4 46515614797464794 124912266994845426 262128505050435194 220187131355536902) (.w4 154322051351648582 102810730343108886 156573825256720158 64953256574914858))) (.seq (.seq (.w4 150663529443821362 154465146679792710 275919271394352626 218466714585472162) (.w4 17944852252393678 55529024449222098 70383783445258 28367019916067562)) (.seq (.w4 151086295950626178 127442410791571666 80293053174746626 108722353377973586) (.seq (.w4 63967144886603978 164031529161263222 108584545126518458 165864166030515274) (.w4 34272849034384723 17804905256780314 492673568145970 28358829646217962)))))) (.seq (.seq (.seq (.seq (.w4 126177018906739358 253264779078212490 130823013909729550 62841180720139906) (.w4 251712981656214378 151367775219290402 102811043929329942 164737952496027422)) (.seq (.w4 164878685775662146 164031520571067026 108584545126518458 275919271394350318) (.w4 227650070781430806 251752413744270394 151508516888314573 253969080699880143))) (.seq (.seq (.w4 68331506007083050 64530112011372526 156575483208733294 64953256574914858) (.w4 150663529443821362 154465146679792710 90290349876812874 117590082207025106)) (.seq (.w4 2185307307967182 50034094830848998 64671553952354502 164878685775660842) (.w4 275917823813552786 227650070781430806 493184886574138 44543417235997950)))) (.seq (.seq (.seq (.w4 65234362171984174 150663529443821370 269728110335169606 263221540959882254) (.w4 165863826716951922 49470586514120178 235919249707565070 117590082207025106)) (.seq (.w4 8656817995320394 6122628359717086 151227054910807518 64530112046369214) (.w4 164878685775665090 164031520571067026 108584545126518458 18374018412516590))) (.seq (.seq (.w4 353319084032014 44543417217910010 6440103744570126 153901153051936277) (.w4 237636247673800215 15696866609008154 227650070806073930 275924077369297978)) (.seq (.w4 18933862962760678 44965642580329870 151364279076589766 90848893193788402) (.seq (.w4 114634311433788466 54821128156416406 62839866323566654 151367779618719118) (.w4 127052831408196194 0 0 0))))))))
def a18 : List (Nat × Nat) := [(258,4832198691),(1668,37221791683355572300448321573646368803),(1617,132504103747619),(1364,75263048731423092348583971),(1788,106107972943907),(179,762625470141569259870653538324),(1870,6876152839763023144887434673938448),(389,13724936103172250435619),(902,11321854531169698536855972094166999691626359777308203259494072975665534832417366927829320483762524313292917719213039400804368)]
noncomputable def s19 := ReplayFast.carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s18,ReplayFast.get4 s18 0) p18).1 a18 = true := by
  simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : ReplayFast.Good4 f s18) : ReplayFast.Good4 f s19 := ReplayFast.splice4 h ok18

def p19 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 166001836817845785 275919271310463586 227650070781430806 251713634484554810) (.w4 54959361445265970 253260462558871554 63967144910855666 182611489027068470)) (.seq (.w4 116989715691146254 107171664191096874 53551192106409474 112806446345160442) (.w4 154041800382942606 64670939694698774 275920899104245546 235383928197024790))) (.seq (.seq (.w4 217796290591660358 494232670241330 156573825398146302 64953256574914858) (.w4 150663529443821362 154465146679792710 251713634578013682 73543087112163618)) (.seq (.w4 243972479886237218 64670939697579926 164738283303536426 95213942570553698) (.w4 132650088619640630 188521179389300922 227650070806076490 275924077369297978)))) (.seq (.seq (.seq (.w4 50032754785455078 151366491024065074 54930251464639498 243970328226502098) (.w4 154038665167838522 227650070781435554 55663048887045178 110415145988718598)) (.seq (.w4 95213942570553698 132650088619640630 188521179389300922 151933894969069862) (.w4 18761520025508850 77339903568315314 229474903614096570 100418966107264206))) (.seq (.seq (.w4 154182529245060126 64671309141709006 63967144910849834 165016691579750518) (.w4 108868867630766018 110134267985462282 42855168849941066 63825823211652566)) (.seq (.w4 110415145988849674 95213942570553698 132650088619640630 188521179389300922) (.w4 151933894969069862 125330764350954482 73542232221391174 34270577104719438))))) (.seq (.seq (.seq (.seq (.w4 164031511980870242 108584545126518458 36389061127773258 241829086222289978) (.w4 107594714046597174 126600266369015242 61435313256864742 46937900363618598)) (.seq (.w4 203300432367652190 22028902416584170 68332674269512350 102810872049895214) (.w4 65234946206009118 64248628446299962 165723428541764206 108868867630764650))) (.seq (.seq (.w4 110134031966864394 44543417236002862 154604909212276726 64811595603710542) (.w4 182611489027068470 269728110335167502 154326337672125514 273068049853123614)) (.seq (.w4 115054307629269966 121247590407408894 246364669419396870 62841180504657306) (.w4 70020626445962646 63967144910855682 36383963154025590 12880841208437282)))) (.seq (.seq (.seq (.w4 110415145988849674 95213942570553698 132650088619640630 188521179389300922) (.w4 151933894969069862 164424820473273330 192041596495006034 90712310128380318)) (.seq (.w4 93524671910972198 75648369293724590 63967144910850182 154742854929812314) (.w4 112243208736674386 110128194988482210 156576986389089298 64953256574914858))) (.seq (.seq (.w4 150663529443821362 154465146679792710 279265361229323762 75512661222558758) (.w4 76213964988416638 132650088619902782 254808536404660410 108720820104925778)) (.seq (.w4 227650070805289818 275924077369297978 113085069656755239 64530112011372438) (.seq (.w4 182611489027068470 229305077576567822 51865035336648938 246364312752947738) (.w4 151367779420145378 15693340302057122 164736591143836194 175290193179908142))))))) (.seq (.seq (.seq (.seq (.seq (.w4 494091141975058 156573825398146302 64953256574914858 150663529443821362) (.w4 154465146679792710 251713634578013682 49509108219187490 93381919904827501)) (.seq (.w4 102670327928129874 203297945551965026 49472712645871894 151227042136919058) (.w4 75648369293724258 63967144910850182 164031529161263222 108584545126518458))) (.seq (.seq (.w4 165019427567770698 112246378422669926 110128194988482210 270995043085556038) (.w4 168395679792303078 108722207467314326 64670939692992406 63967144886601514)) (.seq (.w4 164031529161263222 108584545126518458 164737944001125450 36383963148259946) (.w4 107173622612528147 68330904842078806 64530112011372386 182611489027068470)))) (.seq (.seq (.seq (.w4 269728110396902414 36383963154025590 219343306810428474 253961843592597006) (.w4 66500548620913958 166001836817844098 156576986446500450 64953256574914858)) (.seq (.w4 150663529443821362 154465146679792710 36383963134369266 271419995518897202) (.w4 68188324825074662 269163798803979414 108723435659134310 67626542914276842))) (.seq (.seq (.w4 165582721024067374 217792373580304970 35115375587164722 110415145988849674) (.w4 95213942570553698 132650088619640630 188521179389300922 154326337672125514)) (.seq (.w4 132226355733273434 235391697817896690 275924077369297978 46233726320089414) (.seq (.w4 108440479001283878 35117068064069442 246364458855107442 61715319274014450) (.w4 353319293881446 165019414729262330 154604909212276674 64811595603710542)))))) (.seq (.seq (.seq (.seq (.w4 182611489027068470 112245923177237518 257902557761576610 235391130837913822) (.w4 164737943949089094 8516079659884018 54817799465272014 18367717719605786)) (.seq (.w4 71161183929886 27373447928021002 26952068712039186 192040020413186854) (.w4 253264680292912682 131241717472762854 246925450238822114 163612318970089102))) (.seq (.seq (.w4 151089942384677426 75651015074320594 164031494800477034 108584545126518458) (.w4 275919271301160010 151933989241031702 227650070981968318 269728423836060730)) (.seq (.w4 121809161632514495 127578535520437002 163889400273767942 217791841137007646) (.w4 131241717472762086 62841180731933354 150804928434341262 151227050616230086)))) (.seq (.seq (.seq (.w4 63967144910850150 156573825350570286 64953256574914858 150663529443821362) (.w4 254810975877141574 235386771688459382 269728110262163782 251710108187164730)) (.seq (.w4 118437075529145751 156997472271145522 18932544509119366 87754443367581030) (.w4 64530112046369686 2044015995325558 493184686031294 131101903373927678))) (.seq (.seq (.w4 110413587085991318 103094919886344414 164878685775665090 164031520571067026) (.w4 108584545126518458 254813454116001006 229335462305172590 109142602993700330)) (.seq (.w4 266486913301677066 233279587584743799 108865066620885366 19774727377584186) (.seq (.w4 161643591750320142 164740177477701262 164878685775662146 164031520571067026) (.w4 108584545126518458 254813454116001006 229371631313162462 118469395127929733))))))))
def a19 : List (Nat × Nat) := [(111,106107704205328),(1893,106110455971875),(1629,140200685142051),(841,5664737771612411882318089895900023312208912412)]
noncomputable def s20 := ReplayFast.carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s19,ReplayFast.get4 s19 0) p19).1 a19 = true := by
  simp only [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : ReplayFast.Good4 f s19) : ReplayFast.Good4 f s20 := ReplayFast.splice4 h ok19

def p20 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 109846655589223717 151367779418833434 108862416545581974 19774727377584186) (.w4 161643591750320142 151929488234843790 156573597707607026 64953256574914858)) (.seq (.w4 126599901448963890 132224753776008166 235390448152938194 64109063563316282) (.w4 150663529443821338 112245923102790726 227651020186525346 122098011221826547))) (.seq (.seq (.w4 109142602993704486 132089801716603890 246362848176705198 235383928411330934) (.w4 76774608545323334 164031494800477034 108584545126518458 269728118893386826)) (.seq (.w4 36383963154025590 131104939837266247 120401632141447754 114209148374425130) (.w4 227646849544162326 269726727378502666 65375421898755190 182611489027068470)))) (.seq (.seq (.seq (.w4 246329464513305674 111538133924121510 127860014638891778 75788501204797638) (.w4 122092075599206034 161641641910013102 38915115995693718 129834333891396214)) (.seq (.w4 151508615747803046 105203267645149386 110413586934073134 36383963154025590) (.w4 156573597668153670 64953256574914858 150663529443821362 269729927074616558))) (.seq (.seq (.w4 38956876110695438 83669014600157153 70442284969167954 19777441854331906) (.w4 269164378640026294 33848390552453134 44968979787219862 161641641994290534)) (.seq (.w4 154322618211044990 87752003826421958 154742837749418902 275919271259869770) (.w4 111963619130149910 164878685775661934 164031520571067026 154465146718981818))))) (.seq (.seq (.seq (.seq (.w4 182610204959512514 250830414080973898 226519923220351822 124908354290255206) (.w4 102247737412488042 165723428448175934 36384066079101546 154604909205326958)) (.seq (.w4 64811595603710542 61856026799052014 101688975221923490 132650088619378478) (.w4 108587203770257594 103760602239145030 130401604549938226 161638893264900318))) (.seq (.seq (.w4 36384066079099798 154604909205326958 64811595603710542 65234838925942026) (.w4 62281052499412794 201191758201160754 164031511980870474 269729927071076026)) (.seq (.w4 61897086712613902 109845616122074053 96194706895209054 61858101246365154) (.w4 151367779431547954 108865474599260362 156573597668148234 64953256574914858)))) (.seq (.seq (.seq (.w4 213997490929469234 165022687450565718 188519852135090934 101691255724642598) (.w4 132650088619378478 254808536404660410 157421616465157618 109987474675273278)) (.seq (.w4 151927602841455666 129552807369708018 261568140615422654 102950660321646166) (.w4 101686020136701038 65234838832351022 213996387046852410 164878685775662146))) (.seq (.seq (.w4 164031520571067026 108584545126518458 254813454116001006 227643997920758902) (.w4 110971571862803027 125751417765956794 38350980859888178 161643591753729278)) (.seq (.w4 130819504899428574 101687454714761506 110413586934073134 95213942570553698) (.seq (.w4 154465146639025974 165021652240108566 275919271408244646 132650088620165734) (.w4 108586748474495162 28783618953481719 121670520079715234 105205887628676730))))))) (.seq (.seq (.seq (.seq (.seq (.w4 154604909169542958 64811595603710542 182611489027068470 269728110335167502) (.w4 246369393753922634 38635243268768563 121811257568070562 161642007018016394)) (.seq (.w4 18086264076567910 774062653900162 19492754188337154 61574564581153626) (.w4 151367779432334306 105205887631298842 165864157346072366 164878685775662146))) (.seq (.seq (.w4 164031520571067026 108584545126518458 254813454116001006 36383963154025590) (.w4 129413053531328791 159108427372629602 80999889969417298 64530112043092766)) (.seq (.w4 227649418065940774 275919271408244646 132650088620165734 108586748474495162) (.w4 157843828866256374 109846625518685758 48628158839720730 161641642043972442)))) (.seq (.seq (.seq (.w4 129552807369705170 101685513489026662 164735199422647214 154604909212276674) (.w4 64811595603710542 182611489027068470 269728110335167502 36389061127773258)) (.seq (.w4 109989543736351046 125050650825523790 151227132223098506 103092136666532782) (.w4 95213942570553698 154465146639025974 19492144333521498 99997084398715422))) (.seq (.seq (.w4 112244677518498650 164031511980870474 108584545126518458 269728458206157898) (.w4 100136597750615062 36385251504365218 109989543843696846 130397094835068194)) (.seq (.w4 21186384479454566 110972091554398210 246364119522675526 61433839992506070) (.seq (.w4 151367779490663198 64530112046369610 110415090267001442 95213942570553698) (.w4 132650088619640630 188521179389300922 112245923252867366 101719130059251362)))))) (.seq (.seq (.seq (.seq (.w4 132223937759741285 101686797566152318 154604909212275274 64811595603710542) (.w4 182611489027068470 269728110335167502 227643997920762954 78745821358953042)) (.seq (.w4 160936279503604518 114212197754805082 23293933493489130 132224796623307426) (.w4 101686166282243690 98588605692449362 165579624352779182 154604909308744294))) (.seq (.seq (.w4 64811595603710542 182611489027068470 269728110335167502 108868867630767178) (.w4 164421629380854794 257623144338885454 42577744068807730 46935967545099458)) (.seq (.w4 102950845188082598 107314737978740046 271697692196673526 61999796531959442) (.w4 124767492201580282 129552807374556318 23575146594897510 23997363163824766)))) (.seq (.seq (.seq (.w4 151086403282731714 64530112046369686 64109063490963558 164737952591054618) (.w4 156573825396445802 64953256574914858 150663529443821362 154465146679792710)) (.seq (.w4 36383963001592906 275920903474583878 82967271759519218 128284370480994022) (.w4 159388313088623522 117870590794337162 493184669777982 48631388661417214))) (.seq (.seq (.w4 161641641839889262 129552807374556786 151367792399159586 64530112045582782) (.w4 164735216603040058 154604909212276674 64811595603710542 182611489027068470)) (.seq (.w4 254809936569502734 227643997765176438 269731816870714218 91556029605974634) (.seq (.w4 233979684376346670 48628154478822338 130396497894772198 87754529309134474) (.w4 164735199422647026 154604909212276674 199332430 0))))))))
def a20 : List (Nat × Nat) := [(1177,7516782627),(1178,4832239651),(1754,68174553284643),(1520,12866159482751256178726112616613255666483350580099894699142894536295292963)]
noncomputable def s21 := ReplayFast.carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s20,ReplayFast.get4 s20 0) p20).1 a20 = true := by
  simp only [s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : ReplayFast.Good4 f s20) : ReplayFast.Good4 f s21 := ReplayFast.splice4 h ok20

def p21 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 64811595603711937 182611489027068470 269728110335167502 165860240377191498) (.w4 246925819776927502 269127159563624098 161637995411342402 130819504901132510)) (.seq (.w4 164740765699213030 164878685775662146 164031520571067026 108584545126518458) (.w4 254813454116001006 165864187384635042 62841210767708779 275920903348228714))) (.seq (.seq (.w4 93211634293084454 128425210914998790 34411331772550658 64671730007344090) (.w4 150663529443821354 130401059100628038 269728024380775146 108444451984149083)) (.seq (.w4 110415923540069402 5701532779873778 633342361404882 19492749893763074) (.w4 182611596378837282 111257930350402634 97321525932922094 242424303036341082)))) (.seq (.seq (.seq (.w4 161358895647497174 93239166948449778 93278389785529366 203724113666703513) (.w4 235105893571560470 156575813977708742 98589043832852690 98729317383998382)) (.seq (.w4 64953256481982270 150663529443821362 165301220393030726 243410410393246678) (.w4 246365683034950670 130395514308463626 235145390115724010 54119781462509041))) (.seq (.seq (.w4 44965642567091670 119985883668617226 161782448102115358 151648623093682686) (.w4 254808536461286122 266593622877081890 18373502948149662 216531392597524494)) (.seq (.w4 158123410845669578 65658747957090382 65234838868002950 93808783921710906) (.seq (.w4 132650088618854174 254808536404660410 250731233707625166 269728320715690198) (.w4 37232433799662443 104782871939583062 90289947283754534 86350435805502958)))))) (.seq (.seq (.seq (.seq (.w4 34552073563475522 53554275888729138 123359546085148722 63967144833780314) (.w4 64530112046369378 182611489027068470 112243191556281582 107454977298990502)) (.seq (.w4 154326432121035526 61298694609636958 151652295412878970 50920017867639870) (.w4 221739087742705049 191617288068074546 86626997216283218 23155081486601694))) (.seq (.seq (.w4 50879932809937590 246364961343212238 112240017479768838 64672086474428706) (.w4 64108268911658794 65093079173629722 182611489027068470 250729588851018766)) (.seq (.w4 242424303129529406 50920017858596446 104782979342342993 124907594048936294) (.w4 352013401527966 216525998118469646 235105635867102274 151507215554906162)))) (.seq (.seq (.seq (.w4 64530112046371022 182611489027068470 154326432121035526 242424303208696526) (.w4 161358895647497174 242566980938079730 104779805403843970 100700441174805074)) (.seq (.w4 154181730501462242 64108844474108514 98592999583450906 132650088619378478) (.w4 54115168563433658 110415167463817230 182612644487043150 242424303208696526))) (.seq (.seq (.w4 161358895647497174 92997005113625614 232434178986416753 92960437532432490) (.w4 44965642564731038 235108655222036490 243413004550867662 182611497594589474)) (.seq (.w4 188522802867936330 130398207243918294 151648408362228458 67068977931460082) (.seq (.w4 37087624687717714 57632944255468562 210617463316221506 492591997059970) (.w4 96904368581707002 223003375858289730 72273319648891170 65234838832351022))))))) (.seq (.seq (.seq (.seq (.seq (.w4 64811595603707706 182611489027068470 130399036307213326 250728880097925866) (.w4 269728320715690198 37085292430530403 44828809199158886 164599100586007174)) (.seq (.w4 151508615791447106 64670905344397518 63967144902461226 182611489027068470) (.w4 151652295424412686 238945302310358078 126171443952426081 82549136374431750))) (.seq (.seq (.w4 109989166881902118 223990883337834050 226242489777330458 238906664797802858) (.w4 151508615762479330 64671884598120654 83108499871958826 95210897355507830)) (.seq (.w4 237500264768669494 164031494800476778 108584545126518458 250728880097926218) (.w4 115900631083191358 118010615333193790 151652041905473586 3314685247069682)))) (.seq (.seq (.seq (.w4 73116786873139858 130397898003650402 210657067226435798 37512577323172421) (.w4 109002763336487758 101122769594683598 132650088619378478 254808536404660410)) (.seq (.w4 165299575496186602 57639055104511090 233419972874407490 21604168895630814) (.w4 44966995477069834 157138196887574538 175010668247192654 94935036047987830))) (.seq (.seq (.w4 235108401822107714 68330445181751586 64671081456797678 64108844463490858) (.w4 150663529443821338 188525641791378502 130398207243918294 123357961294650090)) (.seq (.w4 246051490085015766 355762907973222 216529451272181994 154323417055695430) (.seq (.w4 64108788682526930 150663529443821338 250731611644433478 269728320715690198) (.w4 212959727753059 110693953950518822 210057601337723402 175576177947515414)))))) (.seq (.seq (.seq (.seq (.w4 249037028011612002 151367792402172554 64671309064767670 63967144902461226) (.w4 95210897355508470 132650088619640630 254808536404660410 165162840787588334)) (.seq (.w4 110272450187170394 210656354287292906 56791427170766045 198369496516072938) (.w4 92678395799865642 226097195376512054 100559287135312350 156575813913088314))) (.seq (.seq (.w4 154321961155107462 64671309139218642 83108499871958826 64389516254578494) (.w4 64811595603707682 64108788762744046 150663529443821338 165163218724394054)) (.seq (.w4 161358895739769434 130677994425223250 80016660332612570 69356628833144286) (.w4 44825828491854721 128426254713292390 175576865115540546 97463474722637682)))) (.seq (.seq (.seq (.w4 154322467829648722 72271133510406354 65234838832351022 64811595603707706) (.w4 182611489027068470 165161195930979342 161358895739769434 130396519448512594)) (.seq (.w4 69356628917686486 197813379765179705 107315807465310858 173884497631707782) (.w4 218640513575092806 156010875333972550 98591225676239138 64530112042568318))) (.seq (.seq (.w4 63967144904165994 182611489027068470 111257616904424462 250728880169881210) (.w4 269728320715690198 173923869623520282 151222532191099585 61152273939668466)) (.seq (.w4 21891351671670370 246369204812189986 12597854247487179 57491571246696110) (.seq (.w4 57638819861661283 60875923764219430 57497871842082826 121669558098395562) (.w4 110691900774089350 180502243459271654 236035106 0))))))))
def a21 : List (Nat × Nat) := [(1916,589859),(730,42540468496122041011022078623739150371),(361,7526852615152488415267),(660,42539433905052068222148469999714811939),(1670,633886959943110007209941368867),(492,5213084406011561680491439414689827),(1235,42207431219012151283284903094382878755),(1712,38690312209595454581891089),(434,750268435319415468843977916451),(408,190079615999993815929779740805876455232569556500455436),(1800,27827191997030011885174899402745192256477874899914363998525049687038166358484957584541277108839219025677959692896463861166916926729286188143905377345552)]
noncomputable def s22 := ReplayFast.carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s21,ReplayFast.get4 s21 0) p21).1 a21 = true := by
  simp only [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : ReplayFast.Good4 f s21) : ReplayFast.Good4 f s22 := ReplayFast.splice4 h ok21

def p22 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 94935035916262433 155169989591108770 219903470325928290 130676873310832062) (.w4 106048955278236506 151227050618853914 93522455516219174 64530112014911382)) (.seq (.w4 95210862994721386 132650088619640630 254808536404660410 129415518745335022) (.w4 161358895739769430 269728024375133606 75226818271681051 61151072219237762))) (.seq (.seq (.w4 98450659963112522 191900343711630294 94935036002241818 37513895884163138) (.w4 151366495226501226 98588790361886922 95211485765371694 188521282358806326)) (.seq (.w4 63967144902466142 182611489027068470 242424303216561166 110275473764453982) (.w4 151648408289087978 112104584320196082 73824412801209167 156856713249230106)))) (.seq (.seq (.seq (.w4 226099553405046338 78466245892180674 64671034194593774 63967144902461226) (.w4 164031520571067026 108584545126518458 242424303154830410 110272450187170390)) (.seq (.w4 208753972611715562 155170010935138594 63967144960922494 70722617344853998) (.w4 65234838832351022 64811595603707706 182611489027068470 165161195930979342))) (.seq (.seq (.w4 161358895739769434 130396884360039902 227123353364009174 198235240051316025) (.w4 37091687725599742 128423922398069674 158823623765065738 96339833945133454)) (.seq (.w4 107178527457610818 154322257380447766 64671884590385334 188521282387511082) (.seq (.w4 63967144902466142 182611489027068470 110275473847946254 109853007863943658) (.w4 108302589047671922 198975855608401374 191620994642155809 224408676262418982)))))) (.seq (.seq (.seq (.seq (.w4 33430679079424714 93522455641656322 64671884585797850 63967144902461226) (.w4 182611489027068470 110275473847946254 109853007863943658 151648593041623266)) (.seq (.w4 224409843451796978 180499430293046198 198934709768887206 71426669885461126) (.w4 64108788601653038 150663529443821338 250731611644433478 242424303129529406))) (.seq (.seq (.w4 269728024376577630 205130414910902919 67069631784752130 119981683172121302) (.w4 173884978721002118 72270729716762806 65234838832351022 64811595603707706)) (.seq (.w4 182611489027068470 130399036307213326 165301220337982186 123361332826151894) (.w4 235105326770753750 269583679118938959 90707564052942106 105205084415658798)))) (.seq (.seq (.seq (.w4 132650088619378478 254808536404660410 50881646633358574 250726805693861298) (.w4 246364209774136382 129415518745334606 20585695822811350 73566367059030)) (.seq (.w4 128423119436581382 151363630466274974 64530112046371018 182611489027068470) (.w4 97325017790616814 106050621758446550 242424951640759130 243405587063835674))) (.seq (.seq (.w4 269728106101935118 128423965411543971 166284252576159234 158825195721659786) (.w4 223005231216398734 104782661479372606 92960437532432490 246364252664171462)) (.seq (.w4 235105326681496326 105204281313922482 161921398843180846 64108788762744046) (.seq (.w4 150663529443821338 130401059100628038 250728875769666282 269728320715690198) (.w4 90286335255415403 128426237400521562 240453600409619506 218783136694868670))))))) (.seq (.seq (.seq (.seq (.seq (.w4 150945567009997438 64671386394759374 150663529443821354 161785519003866182) (.w4 242424303082869246 50884833486507614 128390285321636886 106053048516155750)) (.seq (.w4 243413004473141966 105205891923644706 132650088619378478 254808536404660410) (.w4 161358895739770094 269730794655387258 68051736231450983 107455969389905774))) (.seq (.seq (.w4 224689549984466922 71426360634051250 68752232364312418 164031494800475978) (.w4 108584545126518458 161358895739771978 151648623058816002 65691913738066666)) (.seq (.w4 226382608793802541 175574752082463530 64108616804012386 66500896413386522) (.w4 65234838832351022 64811595603707706 182611489027068470 165161195930979342)))) (.seq (.seq (.seq (.w4 161358895739769434 151648623058816478 265609517020551914 255791516827846330) (.w4 228495509389774162 23996461277580674 88175955643275966 151367779442301286)) (.seq (.w4 164031511980869526 108584545126518458 188522794268302410 130398207243918294) (.w4 151648455587732202 24000987206491634 118015356897660066 82264873940227030))) (.seq (.seq (.w4 129409673260764182 151367779607055994 64530112010323862 182611489027068470) (.w4 110272746543713294 242425269497565398 110415166581743090 73987295613282)) (.seq (.w4 181486237586752474 95213530250416418 132650088619640630 254808536404660410) (.seq (.w4 24003973220340214 156576664338337375 112240017598913370 98729317383998382) (.w4 64953256481982270 150663529443821362 154889382074455110 112349510250467638)))))) (.seq (.seq (.seq (.seq (.w4 108446049483817158 44824900792159362 177263644837484554 95213951157080254) (.w4 132650088619640630 154884919672377530 203475933472562250 195557422303480977)) (.seq (.w4 198516594720838982 113365187373503210 231586288089368682 75954401905662) (.w4 112661718934032810 67064855819260974 96900692147769998 109142641729407602))) (.seq (.seq (.w4 171915620340274178 150806543364592558 64110545323757766 66500896433964826) (.w4 94366644252642034 65234151637583662 64811595603707706 182611489027068470)) (.seq (.w4 161923417558948938 155025760295653886 243126899653282838 154886646256438878) (.w4 154322051404471254 14995621810244622 255932481943440622 19918084781441042)))) (.seq (.seq (.seq (.w4 171918648151048746 118577598181477730 228489354775170022 94651769982748918) (.w4 68332669974548770 132650088619378478 254808536404660410 269728342238499310)) (.seq (.w4 237360003064896470 231026920211944166 79729872530116942 64530112020679410) (.w4 108584545109742134 110272420049656906 161359007244683918 86206729383419378))) (.seq (.seq (.w4 167553084703967362 155868836595437970 64108268920967366 65093079173629722) (.w4 108584545109742134 150664749206150218 269728320726436926 94228556828412039)) (.seq (.w4 170084297807301290 99856127823251230 132650088619378478 254808536404660410) (.seq (.w4 269730794664956118 60594104153248054 194570717971547722 86204329517846058) (.w4 85819612140998946 0 0 0))))))))
def a22 : List (Nat × Nat) := [(1781,918803051044143139),(1352,306288527918173931486489967545220889681955),(1298,2509114261570420289566426821404486738020425744),(545,306288362008107945503603409521301470380067),(708,188590895143655013532819468237640042529812885885780003),(609,12455032763769494419628849775532642404008516851100963903315982)]
noncomputable def s23 := ReplayFast.carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s22,ReplayFast.get4 s22 0) p22).1 a22 = true := by
  simp only [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : ReplayFast.Good4 f s22) : ReplayFast.Good4 f s23 := ReplayFast.splice4 h ok22

def p23 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 269728320692883089 25543860603095431 194569760215074382 131242331564346886) (.w4 216495380579815914 52426516201544782 70375187088626 154320384758842970)) (.seq (.w4 56826177821151518 127581292781180709 131240325726804646 231027336779336666) (.w4 14991585641567534 107314678013562082 74387074889487434 23577006188989070))) (.seq (.seq (.w4 61296422582944426 118156532472683354 151087502853477958 64671081428619470) (.w4 65093079161308970 164031503390673518 108584545126518458 161781108121607242)) (.seq (.w4 111261216075485694 49894762012675182 128706192119204223 72833692685375278) (.w4 107178295610512678 19070503151927978 492591965078402 100563543278945530)))) (.seq (.seq (.seq (.w4 182893865855683650 85502042239736570 151086403282470282 79729872500887762) (.w4 132650088619378478 254808536404660410 269730794616852970 250728566555741274)) (.seq (.w4 248331308969789823 219621153408222458 241720564199525482 180076985840113218) (.w4 131663693655512066 99011256297918754 132650088619378478 254808536404660410))) (.seq (.seq (.w4 154889837465635902 15129431405072694 111819205345086618 180076650931754030) (.w4 94367507592712402 151649593712772910 155027843302363638 164035729733782506)) (.seq (.w4 492751000768186 44824900808017150 254810804080154634 269726710144504902) (.seq (.w4 225113359140884770 191620148529008070 27095482041174078 14005203360743622) (.w4 75790889168077190 108023089765353686 159390061135598674 236796482791342774)))))) (.seq (.seq (.seq (.seq (.w4 256358512723958674 54114008856986382 44684167585529862 96059943651575034) (.w4 107317422415350850 186131515420644354 93524676095578402 70723515010582746)) (.seq (.w4 132650088619378478 254808536404660410 242425269497565398 154885022685142514) (.w4 9924881351643446 185460130491074942 45108158209529865 31877043260556938))) (.seq (.seq (.w4 57633133434576254 154324314716443626 64671553952354514 150663529443821354) (.w4 151793157330637894 85501441073549806 67063604881098446 184016497350871566)) (.seq (.w4 156433500249460066 64671081430845886 150663529443821354 184057226536096838) (.w4 4997119297652357 107171767063217814 181765878562881546 200481924445965642)))) (.seq (.seq (.seq (.w4 112666967403334410 166705601611631930 202737933453691882 9927651719845034) (.w4 99013442436403490 164031511980870266 108584545126518458 161782370842778698)) (.seq (.w4 155027070139178482 185458695818124246 58758251439390861 5560095065441130) (.w4 128563710645306982 216532754102158586 151508615748981874 64530112022646990))) (.seq (.seq (.w4 182611489027068470 162203320673700878 161359007279682038 155733144415477234) (.w4 170088648679035214 199217189690216802 120121677769935374 72271708968128702)) (.seq (.w4 64953256481457966 182610939300480818 172619256316627982 161359526969151674) (.seq (.w4 239643200237148906 167977740905683313 78464497767090690 164031511980870078) (.w4 108584545126518458 77056809343458378 58759303896796207 70388126385410))))))) (.seq (.seq (.seq (.seq (.seq (.w4 37091838179345290 151367792402171494 111964903441895642 158546344864548491) (.w4 76915788491986034 239608878957137478 185426908800551138 64530112014256346)) (.seq (.w4 164031529161263862 108584545126518458 269726761690143818 61293785604886838) (.w4 158546344864552087 76915788491986034 64530112014256346 164031529161263862))) (.seq (.seq (.w4 254808536404659898 110272420049654070 185248733115522546 216531246629586202) (.w4 41870779365399202 31737276434677778 98731271587568466 151367792402172934)) (.seq (.w4 185324319238066666 64530112174035297 164031520571067026 108584545126518458) (.w4 155310330869947466 108017141349682730 352807969686382 96059943757087994)))) (.seq (.seq (.seq (.w4 57639395370538098 151367792402173510 64530112015698674 111958624109005470) (.w4 172618195407408242 64811595603708990 182611489027068470 130960959763450894)) (.seq (.w4 242323002106384874 155871520951964253 90571967759195538 80014916566321182) (.w4 79733055052647862 93944242779917042 132650088619116326 254808536404660410))) (.seq (.seq (.w4 269730794616852970 79589362616145043 24421310780738870 5560095014716270) (.w4 119700646198181898 200482903698638074 216532084145195234 96058882863729794)) (.seq (.w4 166708655293008962 182893865923318410 154324271824705154 99011256297918674) (.seq (.w4 164031511980870266 108584545126518458 161782370842778698 184054181447409138) (.w4 239893656910894349 634596492379414 246080466934104078 248336072226178662)))))) (.seq (.seq (.seq (.seq (.w4 87754443367977250 132650088619378478 254808536404660410 94196143876542682) (.w4 182894690612349610 248335080095028866 185281206303134830 94366515486985298)) (.seq (.w4 132650088619378478 254808536404660410 250728562367729878 208646840905730430) (.w4 109142134894564678 37366247691714958 74120398438550 216531285258208506))) (.seq (.seq (.w4 110411856083747246 103238174091055758 180217104837580602 123080613849797710) (.w4 154322437815471522 64671553885637218 65093079152658218 182611489027068470)) (.seq (.w4 151790331378338830 154889837465637366 76247839447781686 493326403174901) (.w4 227362784785796474 77057616924449654 180219849352481546 154321097837581390)))) (.seq (.seq (.seq (.w4 87752218574655686 132650088619378478 254808536404660410 154889837390795266) (.w4 67065047984476470 123923131696617090 150663529443824618 242428099831469126)) (.seq (.w4 233136697288007154 192463272147224606 76915788529076982 130960001868171490) (.w4 34552073613021994 98589043753815090 64390267873330990 150663529443821346))) (.seq (.seq (.w4 161363306538800198 250732067035614270 242846531612412286 242425248109366286) (.w4 214139309672603122 105204242614260498 132650088619378478 254808536404660410)) (.seq (.w4 200450611100848434 182893865910995826 100702915048443322 99016341482707702) (.seq (.w4 132650088619378478 254808536404660410 155027070286109418 117030160196473835) (.w4 4856386116322218 492591951840130 37085700465429478 116921235509283946))))))))
def a23 : List (Nat × Nat) := [(1382,5030547667408184653936300384296985),(607,3914938379671241434848944745455651),(418,2596462903820308930780571099193373),(1764,2509115622699887970843794473017178502528753693),(472,32071175206267414740134906715802198045),(1725,9408767331828004937763),(1220,589327468415069724298049470499),(1274,7564034361164722176035),(830,1160126825619719099479838315481553855640859990128381862842081225405080805525592753508314110753286123470925109624012128264)]
noncomputable def s24 := ReplayFast.carry4 6 s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s23,ReplayFast.get4 s23 0) p23).1 a23 = true := by
  simp only [s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : ReplayFast.Good4 f s23) : ReplayFast.Good4 f s24 := ReplayFast.splice4 h ok23

def p24 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 117730184030656521 241719670831384718 112522991429552810 182893865991083650) (.w4 118573775716424122 66502038918204706 151508615725781994 79729872432992462)) (.seq (.w4 64530112036276990 182611489027068470 162204879746829326 269730794664825046) (.w4 85540860176568626 108019374598460229 190207649696386466 123078719634080798))) (.seq (.seq (.w4 71428894718758202 132650088619378478 254808536404660410 222583576042245230) (.w4 46661927125194318 353495165240982 216525998118469646 96904192677579738)) (.seq (.w4 212868820626904882 154324237459462802 95633328892480242 151648008869316382) (.w4 155027070286109418 68333365675625474 132650088619378478 254808536404660410)))) (.seq (.seq (.seq (.w4 94194996937820802 239186632236143230 34410915168850906 23997384749678598) (.w4 123926404437186126 99856127904649414 64108500838844206 150663529443821338)) (.seq (.w4 151652419842282566 242425269497696758 155025760173497842 73819701064962646) (.w4 160375249358752442 170364849398911439 97463474559977462 240316178512417666))) (.seq (.seq (.w4 160372809752581786 96622717615148210 64111241056028722 71426360634050330) (.w4 72270858583345598 132650088619378478 254808536404660410 250732067035615738)) (.seq (.w4 30862010571492354 33286174785471362 128708206271464478 209072640881924194) (.seq (.w4 182893865926203186 151508615808355998 72271378255646926 132650088619378478) (.w4 254808536404660410 154889837465635902 240842343277334838 209072073864449142)))))) (.seq (.seq (.seq (.seq (.w4 131665501834250966 23998509964792594 174170070215103466 87754443367584034) (.w4 132650088619378478 254808536404660410 155027070286109418 37091686696590294)) (.seq (.w4 239752524195367934 71428199000247734 132650088619378478 254808536404660410) (.w4 59321815712206474 44824900822047514 151648013248436234 46692962695453418))) (.seq (.seq (.w4 231446276563471797 494232667625658 216529739149149438 71428984874800242) (.w4 164031511980869850 108584545126518458 96618538568981578 269730794664431242)) (.seq (.w4 191581340422576986 18232778343909778 128563706467650050 240873858542404562) (.w4 123497878492746518 170087587823422630 246362843898515810 130963643949451962)))) (.seq (.seq (.seq (.w4 151084303104283434 98589464671752398 64953256481457966 150663529443821362) (.w4 161363306538800198 242425269497564222 85540860176440818 99431188094192245)) (.seq (.w4 200910583729949706 64671755779245774 151649593805440810 94649377669059062) (.w4 94086479296009218 242424281593875138 44965642612310174 175857073112815626))) (.seq (.seq (.w4 150663529431634110 250728562286599242 269726710150532706 23999500939399458) (.w4 241297570074793538 52567103320300378 107318942720000014 202735820264770162)) (.seq (.w4 175857171964564482 154321265294904934 99013528335225022 132650088619378478) (.seq (.w4 254808536404660410 111261216075485674 85540860176568626 246364252800358965) (.w4 94507287306115846 132650088619378478 254808536404660410 28643876878523890))))))) (.seq (.seq (.seq (.seq (.seq (.w4 198511002774867442 12318050011252798 181203310893269162 177684409818484082) (.w4 107179004211691950 111117124101151158 197813843575900790 243549966890637010)) (.seq (.w4 151508516961982030 70723596610242742 64671760057698178 150663529443821354) (.w4 111257930350399702 96900632123083782 44965642612312746 25826697060614510))) (.seq (.seq (.w4 110415167463424002 180220033990332706 182614667296183374 110272553229945474) (.w4 125048572115229418 85501831915573738 34695369685179350 222157396047895654)) (.seq (.w4 256356665808326002 74386447826617738 54119244390927502 216525998077182514) (.w4 180217723331087018 125049087455204430 154321265371319770 64248628522717382)))) (.seq (.seq (.seq (.w4 182611489027068470 110272746543713294 154885001357892330 120931297369198902) (.w4 22448323129840706 218636321686752286 182895390639590082 64392016005894434)) (.seq (.w4 150663529443821346 110275598265816134 154889837465637082 94788276961610778) (.w4 218637124883485763 112105640921207074 182471455905192007 64530112012027970))) (.seq (.seq (.w4 182611489027068470 182504230922554382 71388804488129 213570498056228362) (.w4 116185404547471326 73960919701719818 173746010852494346 200062357749172054)) (.seq (.w4 94792266947562890 94366571221946658 132650088619378478 151652419911225530) (.seq (.w4 241020600437117234 20759473190538270 61297848429513706 37511155730023870) (.w4 108581581560289386 112346594065062634 108446049636253866 12880914236643422)))))) (.seq (.seq (.seq (.seq (.w4 110415167463686154 150664083506926670 154887178892415170 44864784096103438) (.w4 113367540852790709 44831386387287002 75898567330962 159810714630556646)) (.seq (.w4 197814002476844274 96900692140431370 180221657533713010 219485522689594446) (.w4 107315227636599942 20480635323744902 37513895981810254 150804928261457342))) (.seq (.seq (.w4 78465764841427138 94508103272041058 132650088619378478 151652419911225530) (.w4 108305148918042930 108581581560289386 54503447696317162 189085735510803602)) (.seq (.w4 236655852765514838 97323209654735874 64672086475344514 150663529443821354) (.w4 246364299962553414 254808536461279890 238163640911991074 203717662753358254)))) (.seq (.seq (.seq (.w4 492673556219394 182891735721247998 162204561701015198 250728562267460086) (.w4 242427034581533330 93527489258134282 64530112011374882 182611489027068470)) (.seq (.w4 108581581560290378 21608973696474610 190911775298486286 97604594331359242) (.w4 131806239322606658 64672086531051166 150663529443821354 242428099831469126))) (.seq (.seq (.w4 54504615777738226 189088222296867986 236655852765514838 94648931088012290) (.w4 20480729850252962 107453778884500234 154321510214081370 64672086475343746)) (.seq (.w4 150663529443821354 154885001343996998 109007895851110710 269730794615277950) (.seq (.w4 34695061499447907 49892124687008282 151084973171346862 129692204853301454) (.w4 19809404931742442 0 0 0))))))))
def a24 : List (Nat × Nat) := [(35,475412501101128159013902770190),(1322,39050514738930729300289788876560007203),(607,563012080123625507),(1553,750230354119204119875407863839),(664,7637821309970897436707),(140,26415527713105227996334676143375763689001509127859970901098500)]
noncomputable def s25 := ReplayFast.carry4 6 s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s24,ReplayFast.get4 s24 0) p24).1 a24 = true := by
  simp only [s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : ReplayFast.Good4 f s24) : ReplayFast.Good4 f s25 := ReplayFast.splice4 h ok24

def p25 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 216525998077182513 93525427744083010 150663529431634110 250728562286599242) (.w4 19813511168855054 3314535788649305 180214957387750154 129694962169222222)) (.seq (.w4 67628969647606370 164031511980870270 254810795527704250 219909977183818034) (.w4 242423637338950682 10210074726342130 212066199345862 90284191968854622))) (.seq (.seq (.w4 106051738596215862 64811595603710242 108584545109742134 172617856064232522) (.w4 161359526969151674 240981002019216106 23154553321752270 109007895851109358)) (.seq (.w4 129556256213371262 23194732661639778 173741062903238069 37508810625456198) (.w4 243268225455293886 130960186632503954 109007895718464098 151367878391302526)))) (.seq (.seq (.seq (.w4 64670939694698698 150663529443821354 161363306538800198 20725681691892458) (.w4 51722133148866630 269728011516317890 68328752925181694 151088370500016827)) (.seq (.w4 62988257484804290 211039717652006806 191194792280788626 96618534262868718) (.w4 64530112040208366 164031494800476830 108584545126518458 95072900098235466))) (.seq (.seq (.w4 161359527007686262 231832829052918506 44543503123158570 40322525216964614) (.w4 118150163244450226 150945665726352106 68328752882323950 240738992356396198)) (.seq (.w4 110273090129563274 95213538820952370 132650088619640630 254808536404660410) (.seq (.w4 269728320816745910 111119456345168563 54543381203324486 21884685882426238) (.w4 107317078681780830 156575646432696074 151227050618719298 64530112040602354)))))) (.seq (.seq (.seq (.seq (.w4 164031520571067026 254808536404659898 172615231796481114 130257272187064506) (.w4 123504492802805974 240453664677632074 161359007401184906 68329092226817522)) (.seq (.w4 21610499640562403 216525998077182074 269728002929136354 240452084083133466) (.w4 53693200810676963 107315725897767746 127585742533888926 109987423072226886))) (.seq (.seq (.w4 64672086528168142 23013905856923434 64390268000077718 246367014326044450) (.w4 154884971202681530 164031520571067026 108584545126518458 218780194543705162)) (.seq (.w4 120121673393049206 113934395026774706 118121276378780138 123504484074984162) (.w4 240738992356399178 64811595603709094 108584545109742134 68328752882326602)))) (.seq (.seq (.seq (.w4 130959598161826602 161359505535867626 249144016861991126 120125787950220190) (.w4 237782594386594826 31456192304847058 211125559951442 154319306689413722)) (.seq (.w4 64530112015700162 107459525698327042 242424320343477274 95213637586588458) (.w4 132650088619640630 254808536404660410 151648618756770838 108903863070035230))) (.seq (.seq (.w4 230602379923754501 249598453249808642 72415873887044510 66220310461746518) (.w4 64530112040208366 118152070069423130 172621927670945274 161359505535863870)) (.seq (.w4 64953256672563414 150663529443821362 197990237883274310 151367779405206293) (.seq (.w4 62988257494766070 71014094702486 185986169312051790 151227050659486554) (.w4 123500622909343486 161357615627436998 72415872877960690 66223029176307030))))))) (.seq (.seq (.seq (.seq (.seq (.w4 34132764488829626 64530112014910366 182611489027068470 151648618932407310) (.w4 33991872497389194 269728320676627086 128565905569649831 66218089963130198)) (.seq (.w4 71427881149729466 132650088619378478 254808536404660410 242424320300355190) (.w4 68328752855322038 116006481726869994 275217709905283090 111115328844403826))) (.seq (.seq (.w4 267334052537504406 246364866938870330 36240992137580102 87753180540109802) (.w4 64530112046369594 109003162624133778 64390268000080682 108584545138968354)) (.seq (.w4 110272420012432458 130257272310140554 108164991247127018 91697682961566523) (.w4 120122837417399822 35818324413846546 493227849221634 172897234990596098)))) (.seq (.seq (.seq (.w4 123502821941119802 154885082811144058 172620652065001098 64672086528168142) (.w4 64248628469237546 164031520571067026 108584545126518458 151648008960023626)) (.seq (.w4 269730794664562906 33991429948640346 238446451435963022 105204294198694702) (.w4 132650088619378478 254808536404660410 60588134160239730 151368088630527478))) (.seq (.seq (.w4 20797290607874250 88320038959914253 211035878938706442 172899992555816070) (.w4 269304656546436402 102247737412487890 151648008870364990 91693778672623090)) (.seq (.w4 105206544869035122 132650088619378478 254808536404660410 204006507865117274) (.seq (.w4 105204070877699566 132650088619378478 254808536404660410 165301220320021614) (.w4 21570819564833506 216525263679194630 180221558749465578 154886336929666126)))))) (.seq (.seq (.seq (.seq (.w4 94509838513934626 132650088619378478 254808536404660410 189052837216198130) (.w4 4152406755056266 216243153005642874 150945579937111422 269728325049323726)) (.seq (.w4 128993112012983322 91697073000353354 269730794655386630 199603742334321610) (.w4 12736912563312286 211121306402898 40322525254844418 150664190956601778))) (.seq (.seq (.w4 269728325049192642 34132141629965254 120548862650845078 91695080215612754) (.w4 20762170457267034 111261216075485398 64248748662261502 238482734350109231)) (.seq (.w4 154181580064362806 164031511980870398 108584545126518458 119740649664355402) (.seq (.w4 107171612420151933 113510331350712790 99437643516286630 94086157122475714) (.w4 155027924901235778 99013528338370866 64530112036407930 182611489027068470))))) (.seq (.seq (.seq (.w4 269728024497556494 62983386955189338 100318163256805270 25404351506350817) (.w4 126172058157122658 269728024401350854 70585877463796794 275214673263659154)) (.seq (.w4 64530112030116302 182611489027068470 165301220454763534 105626601225619919) (.w4 16539350114438786 127446014376742050 98026720925126210 64530112046370122))) (.seq (.seq (.w4 182611489027068470 151648009047051278 23012501595167466 34130801732686422) (.w4 35678029221006390 68330848801463130 38498293704068427 56226028955698010)) (.seq (.w4 57216397083477574 44545109435154794 54113566420303886 132368527733229050) (.seq (.w4 112100632948575318 128989586877649826 246364626411261598 36100241686201334) (.w4 108157801416035382 100765986 0 0))))))))
def a25 : List (Nat × Nat) := [(753,42373321049636297783943771319727054879),(485,68727060561955),(698,302204972955930435571562407679274126802979),(241,563012079049875491),(456,927810250298744867),(147,38689795687258839042088995),(1677,5172613679919905310801018778673187),(768,14081052169669659334121008510464850036615904834995483656505350198569181188)]
noncomputable def s26 := ReplayFast.carry4 6 s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s25,ReplayFast.get4 s25 0) p25).1 a25 = true := by
  simp only [s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : ReplayFast.Good4 f s25) : ReplayFast.Good4 f s26 := ReplayFast.splice4 h ok25

def p26 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.w4 64672086469053441 150663529443821354 151793157330637894 242425269497696750) (.w4 68328752882327026 211039730414880546 128992945504846826 256219033737431994)) (.seq (.w4 71426485261241042 95633092640180978 132650088618854174 254808536404660410) (.seq (.w4 156151604246416446 242424341723941506 172092517056847346 183176324492498421) (.w4 64112843154725266 67626521442322202 64530112020679294 182611489027068470)))) (.seq (.seq (.w4 66219876873997326 108439087437224235 71004234081437598 164031511980869614) (.w4 108584545126518458 118574282585218122 188526097182559902 183174589364998651)) (.seq (.w4 67626315277080470 164031511980870270 108584545126518458 230604208372554826) (.seq (.w4 161921132558092334 89304853491289654 105627524623961618 246363943433344250) (.w4 36099799374300606 96618306698284386 188521883704298114 156153017335484874))))) (.seq (.seq (.seq (.w4 105204281236722070 64108844436227886 150663529443821338 110275598265816134) (.w4 110130480060898026 23011616682215166 105239134889641878 207664866581223517)) (.seq (.w4 64530112036280734 182611489027068470 162203320673700878 99433906934452726) (.seq (.w4 216525998077182110 207698058123217986 207665579545007185 246364364338698874) (.w4 54113635307952882 216525998077182038 155027924901235778 95917303594553650)))) (.seq (.seq (.w4 64530112014256894 182611489027068470 269728024497556494 23011616639355994) (.seq (.w4 105203950517553046 5279504816441307 15833068561433170 109009416176865486) (.w4 263496246864446094 128426946029355934 96342140239285634 191479381101578502))) (.seq (.w4 73678083219329422 97320456487504522 36099799318993754 70724567297494298) (.seq (.w4 71426669844170526 164031511980869790 108584545126518458 151649593755376714) (.w4 109003106980272874 165301220281090702 162238350271383330 96340761521886449)))))) (.seq (.seq (.seq (.seq (.w4 183734799129580622 71427554636269418 64530112015698674 182611489027068470) (.w4 242423689036237838 72412412124536306 27520842640558063 130675846739198166)) (.seq (.w4 95493678060208134 191199697109320950 96336956317043438 155169109105904706) (.seq (.w4 150804928372478350 72271709035892946 64108844436227886 150663529443821338) (.w4 110275598265816134 165301220320023022 130395492812655622 165339595976020182)))) (.seq (.seq (.w4 27233522215097809 212684658640430 44688041746039374 216532191486746226) (.seq (.w4 151508615748978638 64671081505820954 150663529443821354 161504044027155526) (.w4 108299582517479166 130395492781722322 108340913192112342 197385214393257509))) (.seq (.w4 40324827441071218 246360975529282490 32588071048254346 108018163473515498) (.seq (.w4 108302275644431146 71427747975336570 130396884382058506 64110541029183698) (.w4 64811595603707674 182611489027068470 151648009047051278 269730794664562906))))) (.seq (.seq (.seq (.w4 62983386955189338 64251703641965198 165195577004853694 188806755908655669) (.w4 103096466039704702 180784710692965462 3026025701244994 97748793511837710)) (.seq (.w4 182893865926199922 162204995617886518 95917307827522478 164031511980870270) (.seq (.w4 108584545126518458 111261215990946890 68328752855320318 70583485114320674) (.w4 220468292756768922 111115633734261302 180784710646307674 216525998077183490)))) (.seq (.seq (.w4 180217723328465578 123642610276045902 64249547619634626 154321982455219142) (.seq (.w4 99011750219157790 164031511980869790 108584545126518458 162064155047304266) (.w4 62983421461863146 23856040495777686 67067599050213270 122656490050883002))) (.seq (.w4 182611489027068470 242425248109366286 67067599253773810 182611489027068470) (.seq (.w4 238593004483709966 254808673782792662 230183203973303270 164031511980870266) (.w4 68332678564089530 3035560741490 0 0)))))))
def a26 : List (Nat × Nat) := [(507,599230988729208632615254499363),(447,68727060422691),(169,68727060406307),(1722,7563939776771085664291),(1810,73148314053876068920844323),(706,111906463807515912889664804530316763525565956740408827307071225891)]
noncomputable def s27 := ReplayFast.carry4 6 s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s26,ReplayFast.get4 s26 0) p26).1 a26 = true := by
  simp only [s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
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
  let v : Nat := (if page < 39 then (if page < 19 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x2808500ca01140128004ffc9ff13fd27f84fec9fd13f927f04fdc9fb13f527e84fcc9f913f127e04fbc9f713ed27d84fac9f513e921403aac7378e6d1c5834a85718a7d14ea29945320a6313c2254046c884f0e2e1c4c36a06b10b6616402b6854d0a7814ec29c053707120e2014f818e027e024c00c8018 else 0x2888510ca211441288050fca1f143d287850eca1d1439287050dca1b1435286850cca191431286050bca17142d285850aca1514292850509ca1314252848508ca1114212840507ca0f141d2838506ca0d14192830505ca0b14152828504ca0914112820503ca07140d2818502ca0514092810501ca031405) else (if page < 3 then 0x2908520ca411481290051fca3f147d28f851eca3d147928f051dca3b147528e851cca39147128e051bca37146d28d851aca35146928d0519ca33146528c8518ca31146128c0517ca2f145d28b8516ca2d145928b0515ca2b145528a8514ca29145128a0513ca27144d2898512ca2514492890511ca231445 else 0x2988530ca6114c1298052fca5f14bd297852eca5d14b9297052dca5b14b5296852cca5914b1296052bca5714ad295852aca5514a92950529ca5314a52948528ca5114a12940527ca4f149d2938526ca4d14992930525ca4b14952928524ca4914912920523ca47148d2918522ca4514892910521ca431485)) else (if page < 6 then (if page < 5 then 0x2a08540ca8115012a0053fca7f14fd29f853eca7d14f929f053dca7b14f529e853cca7914f129e053bca7714ed29d853aca7514e929d0539ca7314e529c8538ca7114e129c0537ca6f14dd29b8536ca6d14d929b0535ca6b14d529a8534ca6914d129a0533ca6714cd2998532ca6514c92990531ca6314c5 else 0x2a88550caa115412a8054fca9f153d2a7854eca9d15392a7054dca9b15352a6854cca9915312a6054bca97152d2a5854aca9515292a50549ca9315252a48548ca9115212a40547ca8f151d2a38546ca8d15192a30545ca8b15152a28544ca8915112a20543ca87150d2a18542ca8515092a10541ca831505) else (if page < 7 then 0x2b08560cac115812b0055fcabf157d2af855ecabd15792af055dcabb15752ae855ccab915712ae055bcab7156d2ad855acab515692ad0559cab315652ac8558cab115612ac0557caaf155d2ab8556caad15592ab0555caab15552aa8554caa915512aa0553caa7154d2a98552caa515492a90551caa31545 else (if page < 8 then 0x2b88570cae115c12b8056fcadf15bd2b7856ecadd15b92b7056dcadb15b52b6856ccad915b12b6056bcad715ad2b5856acad515a92b50569cad315a52b48568cad115a12b40567cacf159d2b38566cacd15992b30565cacb15952b28564cac915912b20563cac7158d2b18562cac515892b10561cac31585 else 0x2c0c5814b0216032c045804b0015ff2bfc57f4afe15fb2bf457e4afc15f72bec57d4afa15f32be257c0af715ed2bd857acaf515e92bd0579caf315e52bc8578caf115e12bc0577caef15dd2bb8576caed15d92bb0575caeb15d52ba8574cae915d12ba0573cae715cd2b98572cae515c92b90571cae315c5)))) else (if page < 14 then (if page < 11 then (if page < 10 then 0x2c8c5914b2216432c845904b20163f2c7c58f4b1e163b2c7458e4b1c16372c6c58d4b1a16332c6458c4b18162f2c5c58b4b16162b2c5458a4b1416272c4c5894b1216232c445884b10161f2c3c5874b0e161b2c345864b0c16172c2c5854b0a16132c245844b08160f2c1c5834b06160b2c145824b041607 else 0x2d0c5a14b4216832d045a04b40167f2cfc59f4b3e167b2cf459e4b3c16772cec59d4b3a16732ce459c4b38166f2cdc59b4b36166b2cd459a4b3416672ccc5994b3216632cc45984b30165f2cbc5974b2e165b2cb45964b2c16572cac5954b2a16532ca45944b28164f2c9c5934b26164b2c945924b241647) else (if page < 12 then 0x2d8c5b14b6216c32d845b04b6016bf2d7c5af4b5e16bb2d745ae4b5c16b72d6c5ad4b5a16b32d645ac4b5816af2d5c5ab4b5616ab2d545aa4b5416a72d4c5a94b5216a32d445a84b50169f2d3c5a74b4e169b2d345a64b4c16972d2c5a54b4a16932d245a44b48168f2d1c5a34b46168b2d145a24b441687 else (if page < 13 then 0x2e0e5c18b8297032e045c04b8016ff2dfc5bf4b7e16fb2df45be4b7c16f72dec5bd4b7a16f32de45bc4b7816ef2ddc5bb4b7616eb2dd45ba4b7416e72dcc5b94b7216e32dc45b84b7016df2dbc5b74b6e16db2db45b64b6c16d72dac5b54b6a16d32da45b44b6816cf2d9c5b34b6616cb2d945b24b6416c7 else 0x2e905d1cba317452e885d0cba117412e805cfcb9f173d2e785cecb9d17392e705cdcb9b17352e685cccb9917312e605cbcb97172d2e585cacb9517292e505c9cb9317252e485c8cb9117212e405c7cb8f171d2e385c6cb8d17192e305c5cb8b17152e285c4cb8917112e205c3cb86970c2e165c28b849708))) else (if page < 16 then (if page < 15 then 0x2f105e1cbc317852f085e0cbc117812f005dfcbbf177d2ef85decbbd17792ef05ddcbbb17752ee85dccbb917712ee05dbcbb7176d2ed85dacbb517692ed05d9cbb317652ec85d8cbb117612ec05d7cbaf175d2eb85d6cbad17592eb05d5cbab17552ea85d4cba917512ea05d3cba7174d2e985d2cba51749 else 0x2f905f1cbe317c52f885f0cbe117c12f805efcbdf17bd2f785eecbdd17b92f705edcbdb17b52f685eccbd917b12f605ebcbd717ad2f585eacbd517a92f505e9cbd317a52f485e8cbd117a12f405e7cbcf179d2f385e6cbcd17992f305e5cbcb17952f285e4cbc917912f205e3cbc7178d2f185e2cbc51789) else (if page < 17 then 0x30126020c039806300a6010c01980230026000bff97fe2ffa5ff0bfd97fa2ff25fe0bfb97f62fea5fd0bf917f12fe05fbcbf717ed2fd85facbf517e92fd05f9cbf317e52fc85f8cbf117e12fc05f7cbef17dd2fb85f6cbed17d92fb05f5cbeb17d52fa85f4cbe917d12fa05f3cbe717cd2f985f2cbe517c9 else (if page < 18 then 0x30926120c239846308a6110c21984230826100c1f983e307a60f0c1d983a307260e0c1b9836306a60d0c199832306260c0c17982e305a60b0c15982a305260a0c139826304a6090c11982230426080c0f981e303a6070c0d981a30326060c0b9816302a6050c09981230226040c07980e301a6030c05980a else 0x31126220c439886310a6210c41988231026200c3f987e30fa61f0c3d987a30f261e0c3b987630ea61d0c39987230e261c0c37986e30da61b0c35986a30d261a0c33986630ca6190c31986230c26180c2f985e30ba6170c2d985a30b26160c2b985630aa6150c29985230a26140c27984e309a6130c25984a))))) else (if page < 29 then (if page < 24 then (if page < 21 then (if page < 20 then 0x31926320c6398c6318a6310c6198c231826300c5f98be317a62f0c5d98ba317262e0c5b98b6316a62d0c5998b2316262c0c5798ae315a62b0c5598aa315262a0c5398a6314a6290c5198a231426280c4f989e313a6270c4d989a31326260c4b9896312a6250c49989231226240c47988e311a6230c45988a else 0x32126420c839906320a6410c81990232026400c7f98fe31fa63f0c7d98fa31f263e0c7b98f631ea63d0c7998f231e263c0c7798ee31da63b0c7598ea31d263a0c7398e631ca6390c7198e231c26380c6f98de31ba6370c6d98da31b26360c6b98d631aa6350c6998d231a26340c6798ce319a6330c6598ca) else (if page < 22 then 0x32926520ca39946328a6510ca1994232826500c9f993e327a64f0c9d993a327264e0c9b9936326a64d0c999932326264c0c97992e325a64b0c95992a325264a0c939926324a6490c91992232426480c8f991e323a6470c8d991a32326460c8b9916322a6450c89991232226440c87990e321a6430c85990a else (if page < 23 then 0x33126620cc39986330a6610cc1998233026600cbf997e32fa65f0cbd997a32f265e0cbb997632ea65d0cb9997232e265c0cb7996e32da65b0cb5996a32d265a0cb3996632ca6590cb1996232c26580caf995e32ba6570cad995a32b26560cab995632aa6550ca9995232a26540ca7994e329a6530ca5994a else 0x33926720ce399c6338a6710ce199c233826700cdf99be337a66f0cdd99ba337266e0cdb99b6336a66d0cd999b2336266c0cd799ae335a66b0cd599aa335266a0cd399a6334a6690cd199a233426680ccf999e333a6670ccd999a33326660ccb9996332a6650cc9999233226640cc7998e331a6630cc5998a))) else (if page < 26 then (if page < 25 then 0x34126820d039a06340a6810d019a0234026800cff99fe33fa67f0cfd99fa33f267e0cfb99f633ea67d0cf999f233e267c0cf799ee33da67b0cf599ea33d267a0cf399e633ca6790cf199e233c26780cef99de33ba6770ced99da33b26760ceb99d633aa6750ce999d233a26740ce799ce339a6730ce599ca else 0x34926920d239a46348a6910d219a4234826900d1f9a3e347a68f0d1d9a3a347268e0d1b9a36346a68d0d199a32346268c0d179a2e345a68b0d159a2a345268a0d139a26344a6890d119a2234426880d0f9a1e343a6870d0d9a1a34326860d0b9a16342a6850d099a1234226840d079a0e341a6830d059a0a) else (if page < 27 then 0x35126a20d439a86350a6a10d419a8235026a00d3f9a7e34fa69f0d3d9a7a34f269e0d3b9a7634ea69d0d399a7234e269c0d379a6e34da69b0d359a6a34d269a0d339a6634ca6990d319a6234c26980d2f9a5e34ba6970d2d9a5a34b26960d2b9a5634aa6950d299a5234a26940d279a4e349a6930d259a4a else (if page < 28 then 0x35926b20d639ac6358a6b10d619ac235826b00d5f9abe357a6af0d5d9aba35726ae0d5b9ab6356a6ad0d599ab235626ac0d579aae355a6ab0d559aaa35526aa0d539aa6354a6a90d519aa235426a80d4f9a9e353a6a70d4d9a9a35326a60d4b9a96352a6a50d499a9235226a40d479a8e351a6a30d459a8a else 0x36126c20d839b06360a6c10d819b0236026c00d7f9afe35fa6bf0d7d9afa35f26be0d7b9af635ea6bd0d799af235e26bc0d779aee35da6bb0d759aea35d26ba0d739ae635ca6b90d719ae235c26b80d6f9ade35ba6b70d6d9ada35b26b60d6b9ad635aa6b50d699ad235a26b40d679ace359a6b30d659aca)))) else (if page < 34 then (if page < 31 then (if page < 30 then 0x36946d24da41b47368c6d10da19b4236826d00d9f9b3e367a6cf0d9d9b3a36726ce0d9b9b36366a6cd0d999b3236626cc0d979b2e365a6cb0d959b2a36526ca0d939b26364a6c90d919b2236426c80d8f9b1e363a6c70d8d9b1a36326c60d8b9b16362a6c50d899b1236226c40d879b0e361a6c30d859b0a else 0x37146e24dc41b87370c6e14dc21b8337046e04dc01b7f36fc6df4dbe1b7b36f46de4dbc1b7736ec6dd4dba1b7336e46dc4db81b6f36dc6db4db61b6b36d46da4db41b6736cc6d94db21b6336c46d84db01b5f36bc6d74dae1b5b36b46d64dac1b5736ac6d54daa1b5336a46d44da81b4f369c6d34da61b4b) else (if page < 32 then 0x37946f24de41bc7378c6f14de21bc337846f04de01bbf377c6ef4dde1bbb37746ee4ddc1bb7376c6ed4dda1bb337646ec4dd81baf375c6eb4dd61bab37546ea4dd41ba7374c6e94dd21ba337446e84dd01b9f373c6e74dce1b9b37346e64dcc1b97372c6e54dca1b9337246e44dc81b8f371c6e34dc61b8b else (if page < 33 then 0x38167028e049c08380e7018e029c0438067008e009c0037fe6ff8dfe9bfc37f66fe8dfc9bf837ee6fd8dfa9bf437e66fc8df89bf037dc6fb4df61beb37d46fa4df41be737cc6f94df21be337c46f84df01bdf37bc6f74dee1bdb37b46f64dec1bd737ac6f54dea1bd337a46f44de81bcf379c6f34de61bcb else 0x3898712ce251c493890711ce231c453888710ce211c41388070fce1f1c3d387870ece1d1c39387070dce1b1c35386870cce191c31386070bce171c2d385870ace151c28384e7098e129c2438467088e109c20383e7078e0e9c1c38367068e0c9c18382e7058e0a9c1438267048e089c10381e7038e069c0c))) else (if page < 36 then (if page < 35 then 0x391a7230e459c8a39127220e439c86390a7210e419c8239027200e3f9c7e38fa71f0e3d9c7a38f271e0e3b9c7638ea71d0e399c7238e271c0e379c6e38da71b0e359c6a38d271a0e339c6638ca7190e319c6238c27180e2f9c5e38ba7170e2d9c5a38b27160e2b9c5638aa7150e299c5138a0713ce271c4d else 0x399c7334e661ccb39947324e641cc7398c7314e621cc339847304e601cbf397c72f4e5e1cbb397472e4e5c1cb7396a72d0e599cb2396272c0e579cae395a72b0e559caa395272a0e539ca6394a7290e519ca239427280e4f9c9e393a7270e4d9c9a39327260e4b9c96392a7250e499c9239227240e479c8e) else (if page < 37 then 0x3a1c7434e861d0b3a147424e841d073a0c7414e821d033a047404e801cff39fc73f4e7e1cfb39f473e4e7c1cf739ec73d4e7a1cf339e473c4e781cef39dc73b4e761ceb39d473a4e741ce739cc7394e721ce339c47384e701cdf39bc7374e6e1cdb39b47364e6c1cd739ac7354e6a1cd339a47344e681ccf else (if page < 38 then 0x3a9c7534ea61d4b3a947524ea41d473a8c7514ea21d433a847504ea01d3f3a7c74f4e9e1d3b3a7474e4e9c1d373a6c74d4e9a1d333a6474c4e981d2f3a5c74b4e961d2b3a5474a4e941d273a4c7494e921d233a447484e901d1f3a3c7474e8e1d1b3a347464e8c1d173a2c7454e8a1d133a247444e881d0f else 0x3b1c7634ec61d8b3b147624ec41d873b0c7614ec21d833b047604ec01d7f3afc75f4ebe1d7b3af475e4ebc1d773aec75d4eba1d733ae475c4eb81d6f3adc75b4eb61d6b3ad475a4eb41d673acc7594eb21d633ac47584eb01d5f3abc7574eae1d5b3ab47564eac1d573aac7554eaa1d533aa47544ea81d4f)))))) else (if page < 58 then (if page < 48 then (if page < 43 then (if page < 41 then (if page < 40 then 0x3ba0773cee71dcd3b98772cee51dc93b907718ee29dc43b867708ee09dc03b7e76f8ede9dbc3b7676e8edc9db83b6e76d8eda9db43b6676c4ed81daf3b5c76b4ed61dab3b5476a4ed41da73b4c7694ed21da33b447684ed01d9f3b3c7674ece1d9b3b347664ecc1d973b2c7654eca1d933b247644ec81d8f else 0x3c247844f081e0f3c1c7834f061e0b3c147824f041e073c0c7814f021e033c047804f001dff3bfc77f4efe1dfb3bf477e4efc1df73bec77d4efa1df33be477c4ef81def3bda77b0ef51de93bd0779cef31de53bc8778cef11de13bc0777ceef1ddd3bb8776ceed1dd93bb0775ceeb1dd53ba8774cee91dd1) else (if page < 42 then 0x3ca8794cf291e513ca0793cf261e4b3c947924f241e473c8c7914f221e433c847904f201e3f3c7c78f4f1e1e3b3c7478e4f1c1e373c6c78d4f1a1e333c6478c4f181e2f3c5c78b4f161e2b3c5478a4f141e273c4c7894f121e233c447884f101e1f3c3c7874f0e1e1b3c347864f0c1e173c2c7854f0a1e13 else 0x3d287a4cf491e913d207a3cf471e8d3d187a2cf451e893d107a1cf431e853d087a0cf411e813d0079fcf3f1e7d3cf879ecf3d1e793cf079dcf3b1e753ce879ccf391e713ce079bcf371e6d3cd879acf351e693cd0799cf331e653cc8798cf311e613cc0797cf2f1e5d3cb8796cf2d1e593cb0795cf2b1e55)) else (if page < 45 then (if page < 44 then 0x3da87b4cf691ed13da07b3cf671ecd3d987b2cf651ec93d907b1cf631ec53d887b0cf611ec13d807afcf5f1ebd3d787aecf5d1eb93d707adcf5b1eb53d687accf591eb13d607abcf571ead3d587aacf551ea93d507a9cf531ea53d487a8cf511ea13d407a7cf4f1e9d3d387a6cf4d1e993d307a5cf4b1e95 else 0x3e2a7c50f899f123e227c40f879f0e3e1a7c30f859f0a3e127c20f839f063e0a7c10f819f023e027c00f7f9efe3dfa7bf0f7d9efa3df27be0f7b9ef63dea7bd0f799ef23de27bc0f779eee3dda7bb0f759eea3dd27ba0f739ee63dca7b90f719ee23dc27b80f6f9ede3dba7b70f6d1ed93db07b5cf6b1ed5) else (if page < 46 then 0x3eac7d54faa1f533ea47d44fa81f4f3e9c7d34fa61f4b3e947d24fa41f473e8c7d14fa21f433e847d04fa01f3f3e7c7cf4f9e1f3b3e747ce4f9b9f363e6a7cd0f999f323e627cc0f979f2e3e5a7cb0f959f2a3e527ca0f939f263e4a7c90f919f223e427c80f8f9f1e3e3a7c70f8d9f1a3e327c60f8b9f16 else (if page < 47 then 0x3f2c7e54fca1f933f247e44fc81f8f3f1c7e34fc61f8b3f147e24fc41f873f0c7e14fc21f833f047e04fc01f7f3efc7df4fbe1f7b3ef47de4fbc1f773eec7dd4fba1f733ee47dc4fb81f6f3edc7db4fb61f6b3ed47da4fb41f673ecc7d94fb21f633ec47d84fb01f5f3ebc7d74fae1f5b3eb47d64fac1f57 else 0x3fac7f54fea1fd33fa47f44fe81fcf3f9c7f34fe61fcb3f947f24fe41fc73f8c7f14fe21fc33f847f04fe01fbf3f7c7ef4fde1fbb3f747ee4fdc1fb73f6c7ed4fda1fb33f647ec4fd81faf3f5c7eb4fd61fab3f547ea4fd41fa73f4c7e94fd21fa33f447e84fd01f9f3f3c7e74fce1f9b3f347e64fcc1f97)))) else (if page < 53 then (if page < 50 then (if page < 49 then 0x402c805500a201340248045008200f401c8035006200b401480250042007400c80150022003400480050001fff3ffc7ff4ffe1ffb3ff47fe4ffc1ff73fec7fd4ffa1ff33fe47fc4ff81fef3fdc7fb4ff61feb3fd47fa4ff41fe73fcc7f94ff21fe33fc47f84ff01fdf3fbc7f74fee1fdb3fb47f64fec1fd7 else 0x40ac815502a205340a48145028204f409c8135026204b409481250242047408c8115022204340848105020203f407c80f501e203b407480e501c2037406c80d501a2033406480c5018202f405c80b5016202b405480a50142027404c8095012202340448085010201f403c807500e201b4034806500c2017) else (if page < 51 then 0x412c825504a209341248245048208f411c8235046208b411482250442087410c8215042208341048205040207f40fc81f503e207b40f481e503c207740ec81d503a207340e481c5038206f40dc81b5036206b40d481a5034206740cc8195032206340c48185030205f40bc817502e205b40b4816502c2057 else (if page < 52 then 0x41ac835506a20d341a4834506820cf419c833506620cb4194832506420c7418c831506220c34184830506020bf417c82f505e20bb417482e505c20b7416c82d505a20b3416482c505820af415c82b505620ab415482a505420a7414c829505220a341448285050209f413c827504e209b4134826504c2097 else 0x422c845508a211342248445088210f421c8435086210b421484250842107420c841508221034204840508020ff41fc83f507e20fb41f483e507c20f741ec83d507a20f341e483c507820ef41dc83b507620eb41d483a507420e741cc839507220e341c4838507020df41bc837506e20db41b4836506c20d7))) else (if page < 55 then (if page < 54 then 0x42ae85590aaa15442a685490a8a150429e85390a6a14c429685290a4a148428e85190a2a144428685090a0a140427e84f909ea13c427684e909ca138426e84d909aa134426684c9098a130425e84b9096a12c425684a9094a128424e8499092212342448485090211f423c847508e211b4234846508c2117 else 0x4330865d0cb21954328864d0c92191432086390c6a18c431686290c4a188430e86190c2a184430686090c0a18042fe85f90bea17c42f685e90bca17842ee85d90baa17442e685c90b8a17042de85b90b6a16c42d685a90b4a16842ce85990b2a16442c685890b0a16042be85790aea15c42b685690aca158) else (if page < 56 then 0x43ba87710eda1da43b287610eba1d643aa87510e9a1d243a287410e7a1ce439a87310e521c54388870d0e121c1438086fd0df21bd437886ed0dd21b9437086dd0db21b5436886cd0d921b1436086bd0d721ad435886ad0d521a94350869d0d321a54348868d0d121a14340867d0cf219d4338866d0cd2199 else (if page < 57 then 0x443c887510e221b4434886510c2217442c885510a221344248845108220f441c8835106220b441488251042207440c881510222034404880510021ff43fc87f50fe21fb43f487e50fc21f743ec87d10f9a1f243e287c10f7a1ee43da87b10f5a1ea43d287a10f3a1e643ca87910f1a1e243c287810efa1de else 0x44c0897d12f225d44b6896912ca25844ae895912aa25444a68949128a250449e8939126a24c44968929124a248448e8919122a24444868909120a240447e88f911ea23b447488e511c2237446c88d511a2233446488c5118222f445c88b5116222b445488a51142227444c8895112222344448885110221f))))) else (if page < 68 then (if page < 63 then (if page < 60 then (if page < 59 then 0x45408a7d14f229d45388a6d14d229945308a5d14b229545288a4d149229145208a3d147228d45188a2d145228945108a1d143228545088a0d1412281450089fd13f227d44f889ed13d227944f089dd13b227544e889cd139227144e089bd137226d44d889ad135226944d0899d133226544c8898d1312261 else 0x45c88b8d17122e145c08b7d16f22dd45b88b6d16d22d945b08b5d16b22d545a88b4d16922d145a08b3d16722cd45988b29164a2c8458e8b19162a2c445868b0915fa2be45788aed15d22b945708add15b22b545688acd15922b145608abd15722ad45588aad15522a945508a9d15322a545488a8d15122a1) else (if page < 61 then 0x464a8c91191a32246428c8118fa31e463a8c7118da31a46328c6118ba316462a8c51189a31246228c41187a30e461a8c31185a30a46128c1d183230546088c0d181230146008bfd17f22fd45f88bed17d22f945f08bdd17b22f545e88bcd17922f145e08bbd17722ed45d88bad17522e945d08b9d17322e5 else (if page < 62 then 0x46d28da11b3a36646ca8d911b1a36246c28d811afa35e46ba8d711ada35a46b28d611aba35646aa8d491a8a350469e8d391a6a34c46968d291a4a347468c8d111a1a34246828d0119fa33e467a8cf119da33a46728ce119ba336466a8cd1199a33246628cc1197a32e465a8cb1195a32a46528ca1193a326 else 0x47568ea51d423a7474c8e951d223a347448e851d0239f473a8e711cda39a47328e611cba396472a8e511c9a39247228e411c7a38e471a8e311c5a38a47128e211c3a386470a8e111c1a38247028e011bfa37e46fa8df11bda37a46f28de11bba37646ea8dd11b9a37246e28dc11b7a36e46da8db11b5a36a))) else (if page < 65 then (if page < 64 then 0x47d68fa91f4a3e847ce8f991f2a3e447c68f891f0a3e047be8f791eea3dc47b68f691eca3d847ae8f591eaa3d447a68f491e8a3d0479e8f391e6a3cc47968f291e4a3c8478e8f191e2a3c447868f091e0a3c0477e8ef91dea3bc47768ee91dca3b8476e8ed91daa3b447668ec91d8a3b0475e8eb91d6a3ac else 0x485690a9214a428484e9099212a42448469089210a420483e907920ea41c4836906920ca418482e905920aa41448269049208a410481e9039206a40c48169029204a408480e9019202a40448069009200a40047fe8ff91fea3fc47f68fe91fca3f847ee8fd91faa3f447e68fc91f8a3f047de8fb91f6a3ec) else (if page < 66 then 0x48d891ad235246948d0919d233246548c8918d231246148c0917d22f245d48b8916d22d245948b0915d22b245548a8914d228a450489e9139226a44c48969129224a448488e9119222a44448869109220a440487e90f921ea43c487690e921ca438486e90d921aa434486690c9218a430485e90b9216a42c else (if page < 67 then 0x495892ad25524a94950929d25324a54948928d25124a14940927d24f249d4938926d24d24994930925d24b24954928924d24924914920923d247248d4918922d24524894910921d24324854908920d2412481490091fd23f247d48f891ed23d247948f091dd23b247548e891cd239247148e091bd237246d else 0x49da93b1275a4ea49d293a1273a4e649ca9391271a4e249c2938126fa4de49ba937126da4da49b2936126ba4d649aa9351269a4d249a29341267a4ce499a9331265a4ca4992931d26324c54988930d26124c1498092fd25f24bd497892ed25d24b9497092dd25b24b5496892cd25924b1496092bd25724ad)))) else (if page < 73 then (if page < 70 then (if page < 69 then 0x4a5a94b1295a52a4a5294a1293a5264a4a9491291a5224a42948128fa51e4a3a947128da51a4a32946128ba5164a2a9451289a5124a229441287a50e4a1a9431285a50a4a129421283a5064a0a9411281a5024a02940127fa4fe49fa93f127da4fa49f293e127ba4f649ea93d1279a4f249e293c1277a4ee else 0x4ada95b12b5a56a4ad295a12b3a5664aca95912b1a5624ac295812afa55e4aba95712ada55a4ab295612aba5564aaa95512a9a5524aa295412a7a54e4a9a95312a5a54a4a9295212a3a5464a8a95112a1a5424a82950129fa53e4a7a94f129da53a4a7294e129ba5364a6a94d1299a5324a6294c1297a52e) else (if page < 71 then 0x4b5a96b12d5a5aa4b5296a12d3a5a64b4a96912d1a5a24b4296812cfa59e4b3a96712cda59a4b3296612cba5964b2a96512c9a5924b2296412c7a58e4b1a96312c5a58a4b1296212c3a5864b0a96112c1a5824b0296012bfa57e4afa95f12bda57a4af295e12bba5764aea95d12b9a5724ae295c12b7a56e else (if page < 72 then 0x4bde97b92f6a5ec4bd697a92f4a5e84bce97992f2a5e44bc697892f0a5e04bbc97752ee25db4bb497652ec25d74bac97552ea25d34ba497452e825cf4b9c97352e625cb4b9497252e425c74b8c97152e1a5c24b8297012dfa5be4b7a96f12dda5ba4b7296e12dba5b64b6a96d12d9a5b24b6296c12d7a5ae else 0x4c5e98b9316a62c4c5698a9314a6284c4e9899312a6244c469889310a6204c3e987930ea61c4c36986930ca6184c2e985930aa6144c269849308a6104c1e9839306a60c4c169829304a6084c0e9819302a6044c069809300a6004bfe97f92fea5fc4bf697e92fca5f84bee97d92faa5f44be697c92f8a5f0))) else (if page < 75 then (if page < 74 then 0x4cde99b9336a66c4cd699a9334a6684cce9999332a6644cc69989330a6604cbe997932ea65c4cb6996932ca6584cae995932aa6544ca69949328a6504c9e9939326a64c4c969929324a6484c8e9919322a6444c869909320a6404c7e98f931ea63c4c7698e931ca6384c6e98d931aa6344c6698c9318a630 else 0x4d629ac1357a6ae4d5a9ab135526a94d509a9d35326a54d469a89350a6a04d3e9a7934ea69c4d369a6934ca6984d2e9a5934aa6944d269a49348a6904d1e9a39346a68c4d169a29344a6884d0e9a19342a6844d069a09340a6804cfe99f933ea67c4cf699e933ca6784cee99d933aa6744ce699c9338a670) else (if page < 76 then 0x4e129c1d38327054e069c09380a6ff4dfc9bf537d26f94df09bdd37aa6f44de49bc537826ee4dda9bad37526e94dce9b99372a6e44dc49b8136fa6de4db89b6536c26d74dac9b4d36926d14da09b3d366a6cb4d929b21363a6c64d8a9b11361a6c24d829b0135fa6be4d789aed35d26b94d709ad535a26b3 else (if page < 77 then 0x541eb505526ae28508ca3954e2ac685f14b3653fbad3c5d709f913c0a77f4ef09dc53b2275e4eba9d613ab27554ea69d393a6274b4e869cfd39f273d4e6e9cc9398a7304e589ca9394a7284e4e9c99392a7244e469c89390271f4e3c9c7138da71a4e329c6138ba7164e2a9c5138927114e1e9c39386a70b else 0x5552bbe5750a890534ca789550a9cc55b0b7e1688aea45d96a6256a6a97f5332bd8d45faa1e547ea5315502a52588eb55970828ad)))))))
  (v >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := outDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet) i)
noncomputable def outRhs (i : Nat) : Nat :=
  let r := outRef i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r)
  else if r<10215 then prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet) (r-5054)) else get4 s27 (r-10215)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg1 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg2 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg3 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg4 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg5 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg6 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg7 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg8 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg9 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg10 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg11 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg12 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg13 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg14 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg15 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg16 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg17 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg18 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg19 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg20 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg21 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg22 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg23 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg24 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg25 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg26 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg27 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg28 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg29 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg30 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg31 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg32 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg33 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg34 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg35 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg36 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg37 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg38 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg39 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg40 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg41 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg42 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg43 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg44 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg45 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg46 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg47 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg48 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg49 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg50 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg51 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg52 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg53 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg54 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg55 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg56 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg57 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg58 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg59 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg60 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg61 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg62 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg63 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg65 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg66 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg67 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg68 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg69 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg70 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg71 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg72 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg73 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg74 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg75 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg76 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg77 : ∀ i : Fin 28, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outEq (i : Nat) (hi : i<4956) : wantedMask i=outRhs i := by
  by_cases he0_39 : i<2496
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
    · by_cases he19_29 : i<1856
      · by_cases he19_24 : i<1536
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
            · by_cases he22_23 : i<1472
              · have h := outPg22 ⟨i-1408,by omega⟩
                rw [show 1408+(i-1408)=i by omega] at h
                exact h
              · have h := outPg23 ⟨i-1472,by omega⟩
                rw [show 1472+(i-1472)=i by omega] at h
                exact h
        · by_cases he24_26 : i<1664
          · by_cases he24_25 : i<1600
            · have h := outPg24 ⟨i-1536,by omega⟩
              rw [show 1536+(i-1536)=i by omega] at h
              exact h
            · have h := outPg25 ⟨i-1600,by omega⟩
              rw [show 1600+(i-1600)=i by omega] at h
              exact h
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
      · by_cases he29_34 : i<2176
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
            · by_cases he37_38 : i<2432
              · have h := outPg37 ⟨i-2368,by omega⟩
                rw [show 2368+(i-2368)=i by omega] at h
                exact h
              · have h := outPg38 ⟨i-2432,by omega⟩
                rw [show 2432+(i-2432)=i by omega] at h
                exact h
  · by_cases he39_58 : i<3712
    · by_cases he39_48 : i<3072
      · by_cases he39_43 : i<2752
        · by_cases he39_41 : i<2624
          · by_cases he39_40 : i<2560
            · have h := outPg39 ⟨i-2496,by omega⟩
              rw [show 2496+(i-2496)=i by omega] at h
              exact h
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
        · by_cases he43_45 : i<2880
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
      · by_cases he48_53 : i<3392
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
            · by_cases he51_52 : i<3328
              · have h := outPg51 ⟨i-3264,by omega⟩
                rw [show 3264+(i-3264)=i by omega] at h
                exact h
              · have h := outPg52 ⟨i-3328,by omega⟩
                rw [show 3328+(i-3328)=i by omega] at h
                exact h
        · by_cases he53_55 : i<3520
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
    · by_cases he58_68 : i<4352
      · by_cases he58_63 : i<4032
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
      · by_cases he68_73 : i<4672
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
        · by_cases he73_75 : i<4800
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

end CollectiveLeaf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  unfold OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2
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
