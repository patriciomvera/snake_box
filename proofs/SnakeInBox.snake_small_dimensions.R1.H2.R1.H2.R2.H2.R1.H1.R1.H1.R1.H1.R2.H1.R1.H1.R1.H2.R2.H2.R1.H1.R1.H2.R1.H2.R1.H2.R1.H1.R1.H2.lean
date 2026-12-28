import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
def prevDec (w : Nat) : Nat := (List.range 39).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
def refAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 19 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x3180c503100b702d80b202c40af02ac0a702880a1028009f026809502500930248091024008b02280890220087021408201fc0630184060017805d0168059015404d013004b0128049012004701180450110043010404000fc03e00f403c00ec02b00a0024006c01a00640180058014 else 0x5a0166059015e057415c055c151053c14e053414604d813304c813104c012f04b812d04b01270498124048c122047411a04641170444110043810d043010a04241080410103040810104000ff03e00f303c80f103c00e8039c0e303700db03680d603540d403480d103380cd03280c8) else (if page < 3 then 0x7fc1fc07ec1f907d81f507cc1f207c01ef07b81ed07b01eb07a81e807941e4078c1e207841e007741d407341cc072c1ca07241c8071c1c607081c006fc1be06f41b106981a506901a306841a006681990660197065819506501930648191064018f063018b061018205f417705b816c else 0xc903140c4c3060b5c2d60b502d30b442cf0b002be0ae82b70ad82b50ad02b30ab02ab0aa82a90aa02a20a842a00a7c29e0a742980a5c2960a5429309c426d09b02660994258094c24d0920247090824108fc23b08e423808d823408c423008bc22e0870211083820b08182050810202)) else (if page < 6 then (if page < 5 then 0x102840910203fb0f603d70f503cf0f383c40f083c10ef43bc0ee43b50ed03b30eb03ab0ea83a90e7839d0e683990e5838b0e283890e203870e183780ddc3760dd43730dc036d0da83670d983630d883600d7c35e0d443500d3c34e0d343410cf833d0cd83340ccc3320cc43300ca0325 else 0x12d44b312c84b012bc4ae12b04a1127049b12684961250492124048f1238488120c47e11f447c11ec47a11e447811d847511d047311c445a114444f113844d113044b1128449110843e10ec43a10e443810dc43610d443410cc43210c442f10b442c10ac41e107041b1060416103040b) else (if page < 7 then 0x153854d1530546150454014fc53e14f453c14ec53a14e453814dc52c149c51a1450511144050f143850d143050b142850914205071414504140c4fb13b84ed13ac4ea13a44e8139c4e613904e313884d413484d113384cb13284c813184c513084c012fc4be12f44bc12ec4ba12e44b8 else (if page < 8 then 0x183060218045fd17f05fb17dc5f317c85f017b85ed17b05ea17a45e817985e517905d917545d117385c317085bb16d85b516d05b316c85af16b05aa16a45a8168c59e16585931644590163c58e161c57e15e057715b456c15ac56a15a4568159c56615945641584560157855d1548550 else 0x1c887211bc46f01bbc6ee1bb46e91ba06e71b986e41b846d21b306cb1b286c01af06bb1ae86b61ad46b41acc6b21ac46ad1aac6aa1aa06a61a886961a546921a446871a1067c19dc67419c467019a866919a0666199466318cc63218c463018bc62e18b062a18a4628189c626189460d)))) else (if page < 14 then (if page < 11 then (if page < 10 then 0x1f147c41f0c7c01ef87bd1ef07bb1ee87b91edc7b51eac7971e587951e507921e447901e3c78e1e3478a1e247881e1c7861e107831e087801dfc77d1dec7791de07741dc876f1d9c7631d847601d7c75c1d647581d587551d0c73d1cec7381cd07331cbc72e1ca87281c9c7251c90723 else 0x215c856214c848211883920e083620d483420ac82a20a4828209c8262094824208c8222084820207c81c206c8192060815204c812204080f203480c202c80720188031ff87f61fc07ed1fa87e51f787dc1f647d81f5c7d61f547d41f4c7d21f447d01f3c7ce1f347cc1f2c7ca1f247c7) else (if page < 12 then 0x247091b246891924609172458914244c912244490e2434907241890124008fe23e88f223ac8e923a08e4238c8dd23688d923608d4234c8d223408cf23388cd23308cb22f88bd22f08bb22e88b722d88ad22b08ab22a48a8223888d222c88a2210883220888121d087221c486f218085f else (if page < 13 then 0x27549d427409ce27349cc271c9c327049b926d89b526c89b026b89ab26a89a5268099f267899d267099b26689982654994264c97d25f097b25e897025b496b25989652588961257895d257095b25689582558954254094d250494024f893d24e493824bc92e24b492c24ac92a247891d else 0x29bca6d29b0a6a29a4a68299ca64298ca622984a60297ca5e2970a5b2968a592960a512934a48291ca452910a4228f8a3a28dca3328c4a3028bca2e28b0a2b28a8a2928a0a122844a10283ca0e2834a0c2828a09281ca0227b49ec27ac9e8278c9e227809dd27709db27649d8275c9d6))) else (if page < 16 then (if page < 15 then 0x3184c5f3164c3f30d4c223034c012fdcbe72f74bc32eb4b7b2dc4b4f2cb4b262c88b212c80b1e2c74b1b2c68b132c38b092c0cafd2bd8af12b7cac32aecab12a9ca8f2a38a8d2a30a8b2a28a892a1ca862a14a842a0ca822a04a7f29f8a7d29f0a7a29e4a7829dca7629cca7229c4a70 else 0x3cc4f303cb8f2d3ca0f233c78f143c10efd3be4ef83bd4ef43bc8ef13bb0ee73b68ed53a6ce993a5ce933a3ce8d39ece6938a0e0e37c8d693594d64358cd613580d5e3574d573548d4234f4d383498cf633d4cf233c4cef33b8ce93390cd93350cbd328cc973234c7b31bcc673194c63) else (if page < 17 then 0x41b505b41610574159052413d04e413504b4111043410904040f503c40ed03940e1019406101740510114004ffa3fd8ff53fd0ff23fc4fef3fb8fe93f40fcf3f30fcb3f24fc33ef8fa43e80f9f3e58f903decf743dc0f6f3db8f6c3dacf693da0f613d6cf563d44f403ce4f353cd0f33 else (if page < 18 then 0x45d517045b916c4589161457d15e4561154453d14d4525145450d14144ed13544d113344c512d44a1126449111c4465117445110d443110a44190ff43f90f543c90ee439d0e643890dc43690cf43350c6430d0c142ed0ba42e10b342c50ae42ad0aa42a10a742990a542890a14281081 else 0x4a1d2854a0d27649d127249992654991263498525849552534945246490d242490523a48e5238488d221487d213484520f480920148011fe47d91f247c11ee478d1e1477d1d5474d1d147251c747151bb46e91b746bd1ab46a11a7468119d4669199465d193463d18b462518245f517b))))) else (if page < 28 then (if page < 23 then (if page < 21 then (if page < 20 then 0x4e213874e0937f4df537b4dd13724dbd36a4d913634d8935c4d593554d513524d393484d193444ce93384cdd3364cc132e4cb132a4c9d3224c8131f4c793184c593144c2d3084c1d3064bfd2fa4be12f64ba52e84b952dd4b612d44b212c44ae52b64ac92a74a912a24a692964a5528d else 0x50bd42e50b142b50a94295095424508d4225085420507d41e507541c506d41a505d416504d412504540e503140b5029408501d40650054004ffd3fe4ff13fb4fdd3f54fcd3f24fc53f04fbd3ee4fb53ec4fad3ea4ee93b64ed53b14eb13ab4ea13a44e8939d4e7139a4e5d3934e4538a) else (if page < 22 then 0x524d4925245490523d48d523148b522948952214875219485520d47f51f947c51e947851dd47651cd47251a946951a1465518145f517945d516d45951614575159455514d450513544c512d44a5125448511d4465115444510944050f943c50ed43a50e543850dd43650d543450c9431 else 0x543950c542d50a5425508541d5055411502540550053fd4fb53e94f953dd4f653d54f453cd4f253c54f053bd4ee53b54ec53ad4ea53914e353894e153814db53694d953614d753594d553414cf53394cd53154ba52dd4b652d54b252c54ac52a94a652954a452894a1528149f5279495)) else (if page < 25 then (if page < 24 then 0x57815da57655d657555c8571d5c656e15af56a559a5661594564958d563158a5621586561158155f557a55c956d55a1563557d55e557155b553154b552154454fd53d54f153154bd52e54b552b549d52554915235489521547d51e547551c546d51954615165455514544d5125445510 else 0x5b616d75b556d45b4d6d25b456d05b2d6c45af16b65ac56aa5aa16a75a956a45a8d6a15a8169f5a7969d5a716945a4d68b59e567359c166c59a5667599965d597165b5965656592d644590963f58f963958e163758d963258b562a5881617584160d582d5fd57e95eb57a55e857955e1) else (if page < 26 then 0x5fb17df5f657d85f597d45f397cd5edd7b25ebd7ae5ead7aa5ea579a5e657985e5d7965e557925e4578b5e297885e1177a5de57775da57645d597515d3174a5d257475cf17385ca57225c5d70e5c297075c197025bfd6fb5be56f85bbd6ec5ba56e85b996e55b916e15b816dd5b716da else (if page < 27 then 0x64659186459915645190f6439907641990363fd8fc63ed8f363c58eb63a58e463858dc636d8da63658d8635d8cb63058b862cd8a4626d893623987d61f187a61e18716199863618185560fd83e60f583360c9829607d819605d811604180d60318075ffd7fe5fe97f95fe17f45fcd7ed else 0x69a9a676981a58695da48691da3b68e5a1e68119f567c59ef67b99e8678d9dc67619cf67319c066f59bc66ed9af6655994662998565f997b65e597565d196a65a1967658995e657595765559546549951654194e652d94a651d9466515943650993f64f593964e193364c9927649991e)))) else (if page < 33 then (if page < 30 then (if page < 29 then 0x6e21b876dfdb7e6df5b756d81b5e6d55b546d4db516d35b4c6d29b476d11b3f6cedb3a6ce5b316cbdb2d6cb1b2b6c85b1d6c55b0e6c31b096c19b046c09b006bfdafe6bedaf96be1af76bd9af46bcdadc6b55acc6b29ac76b0dac26afdab16abdaae6aadaa06a39a896a05a7669c9a71 else 0x73b9cea73a5ce37385cdd7365cba72ddcaf72b5caa7291ca07275c9c726dc997249c877219c8571fdc7c71e1c7671d1c7271bdc6a7189c497119c45710dc3b70e1c3770c1c2d70adc20706dc187049c0e6fd1bf06fb1bd56f4dbd06f35bcc6f29bbc6ed9bb46ec9bab6ea1ba56e49b8c) else (if page < 31 then 0x7795de4778dde27785ddf7779ddb7769dd57749dd17741dc97719dc57709dbe76c1daf76b5da67691da1767dd9b7649d8275edd7975c9d667579d5b7551d517539d4c7519d437505d3b74ddd3474c5d3074add28749dd267491d237489d197459d0d742dd097421d0573d1cf373c1cef else (if page < 32 then 0x7acdeaf7ab1ea57a7de9c7a55e927a45e907a31e8379f5e7c79d9e7579c5e6a79a1e677979e5c795de547945e507939e4d792de4a7925e48791de4678f9e3d78f1e3978dde3678cde3278bde2e78b5e297871e0477fddfe77eddfa77e5df477c5df077bddee77b5dec77adde9779dde6 else 0x7e6df907e3df8e7e31f8b7e29f887e19f837de9f737dc5f6f7db9f6d7da9f687d99f637d59f557d51f517d3df4c7d2df497d05f407cedf387cddf337cc5f2b7ca9f287c9df217c79f197c59f147c4df127c45f0e7c2df0a7c21efc7bd9ee57b61ed77b59ed27b35ec97b21ebe7af5eba))) else (if page < 35 then (if page < 34 then 0x8116044810a041810203f80fa03d80f203b80e603880d203380ca03180c202d80a6021807a019805e012803a00c7ffdffb7fe5fec7fadfea7fa5fe87f9dfe57f91fe17f79fdd7f69fd97f61fd77f55fd47f49fce7f2dfca7f1dfba7ee1fb77ecdfb17ec1fae7ea5fa87e9dfa07e7df9c else 0x83360cc832e0ca83160c482f20b882de0b582ce0b182c20af82aa0a7829a0a1827e09e827209b8266098825e0958252090823e08e822a084820e082820608081ee07981de07481ce07281c607081ba06c81ae06a81a6068819a065818a061817e05e816e055815204f81360498122047) else (if page < 36 then 0x8552152853614b85261468516144850e13f84fa13984e213784da13384ca12b8496123848a121848211e847611a8452112843a10d843210b842a106840e10183f60fc83ee0fa83de0f683d60f483ce0f283c20ef83ba0ed83ae0e6838e0e283860df837a0dd836e0d983560d283460ce else (if page < 37 then 0x86ae1aa86a61a7869a1a5868e1a1868219f8672199865e19586521928646190863618c862a1898622187861a1858612183860a181860217f85fa17d85f217b85ea17985e217785da17585d217385ca17185c216f85ba16d85b216985a2165858e1628586160857e15d856e159855e156 else 0x2216880a1d186be1ac))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def rhs (i : Nat) : Nat :=
  let r := refAt i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r) else prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet) (r-5054))

noncomputable def seedValue (i : Nat) : Nat := rhs (if i<2373 then i else 0)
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
theorem inPg0 : ∀ i : Fin 64, refAt (0+i.val)<8727 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg1 : ∀ i : Fin 64, refAt (64+i.val)<8727 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg2 : ∀ i : Fin 64, refAt (128+i.val)<8727 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg3 : ∀ i : Fin 64, refAt (192+i.val)<8727 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg4 : ∀ i : Fin 64, refAt (256+i.val)<8727 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg5 : ∀ i : Fin 64, refAt (320+i.val)<8727 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg6 : ∀ i : Fin 64, refAt (384+i.val)<8727 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg7 : ∀ i : Fin 64, refAt (448+i.val)<8727 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg8 : ∀ i : Fin 64, refAt (512+i.val)<8727 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg9 : ∀ i : Fin 64, refAt (576+i.val)<8727 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg10 : ∀ i : Fin 64, refAt (640+i.val)<8727 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg11 : ∀ i : Fin 64, refAt (704+i.val)<8727 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg12 : ∀ i : Fin 64, refAt (768+i.val)<8727 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg13 : ∀ i : Fin 64, refAt (832+i.val)<8727 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg14 : ∀ i : Fin 64, refAt (896+i.val)<8727 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg15 : ∀ i : Fin 64, refAt (960+i.val)<8727 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg16 : ∀ i : Fin 64, refAt (1024+i.val)<8727 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg17 : ∀ i : Fin 64, refAt (1088+i.val)<8727 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg18 : ∀ i : Fin 64, refAt (1152+i.val)<8727 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg19 : ∀ i : Fin 64, refAt (1216+i.val)<8727 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg20 : ∀ i : Fin 64, refAt (1280+i.val)<8727 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg21 : ∀ i : Fin 64, refAt (1344+i.val)<8727 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg22 : ∀ i : Fin 64, refAt (1408+i.val)<8727 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg23 : ∀ i : Fin 64, refAt (1472+i.val)<8727 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg24 : ∀ i : Fin 64, refAt (1536+i.val)<8727 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg25 : ∀ i : Fin 64, refAt (1600+i.val)<8727 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg26 : ∀ i : Fin 64, refAt (1664+i.val)<8727 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg27 : ∀ i : Fin 64, refAt (1728+i.val)<8727 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg28 : ∀ i : Fin 64, refAt (1792+i.val)<8727 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg29 : ∀ i : Fin 64, refAt (1856+i.val)<8727 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg30 : ∀ i : Fin 64, refAt (1920+i.val)<8727 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg31 : ∀ i : Fin 64, refAt (1984+i.val)<8727 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg32 : ∀ i : Fin 64, refAt (2048+i.val)<8727 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg33 : ∀ i : Fin 64, refAt (2112+i.val)<8727 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg34 : ∀ i : Fin 64, refAt (2176+i.val)<8727 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg35 : ∀ i : Fin 64, refAt (2240+i.val)<8727 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg36 : ∀ i : Fin 64, refAt (2304+i.val)<8727 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg37 : ∀ i : Fin 5, refAt (2368+i.val)<8727 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inEq (i : Nat) (hi : i<2373) : refAt i<8727 := by
  by_cases he0_19 : i<1216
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
    · by_cases he9_14 : i<896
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
          · by_cases he12_13 : i<832
            · have h := inPg12 ⟨i-768,by omega⟩
              rw [show 768+(i-768)=i by omega] at h
              exact h
            · have h := inPg13 ⟨i-832,by omega⟩
              rw [show 832+(i-832)=i by omega] at h
              exact h
      · by_cases he14_16 : i<1024
        · by_cases he14_15 : i<960
          · have h := inPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
          · have h := inPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
        · by_cases he16_17 : i<1088
          · have h := inPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
          · by_cases he17_18 : i<1152
            · have h := inPg17 ⟨i-1088,by omega⟩
              rw [show 1088+(i-1088)=i by omega] at h
              exact h
            · have h := inPg18 ⟨i-1152,by omega⟩
              rw [show 1152+(i-1152)=i by omega] at h
              exact h
  · by_cases he19_28 : i<1792
    · by_cases he19_23 : i<1472
      · by_cases he19_21 : i<1344
        · by_cases he19_20 : i<1280
          · have h := inPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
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
          · by_cases he26_27 : i<1728
            · have h := inPg26 ⟨i-1664,by omega⟩
              rw [show 1664+(i-1664)=i by omega] at h
              exact h
            · have h := inPg27 ⟨i-1728,by omega⟩
              rw [show 1728+(i-1728)=i by omega] at h
              exact h
    · by_cases he28_33 : i<2112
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
      · by_cases he33_35 : i<2240
        · by_cases he33_34 : i<2176
          · have h := inPg33 ⟨i-2112,by omega⟩
            rw [show 2112+(i-2112)=i by omega] at h
            exact h
          · have h := inPg34 ⟨i-2176,by omega⟩
            rw [show 2176+(i-2176)=i by omega] at h
            exact h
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedOk (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 3673, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet) j))) (i : Nat) (iok : i<2373) : Sat f (rhs i) := by
  have e := inEq i iok
  unfold rhs
  split
  · exact hr _ (by assumption)
  · exact hi _ (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem seedInit (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 3673, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet) j))) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  split
  · exact seedOk f hr hi _ (by assumption)
  · exact seedOk f hr hi 0 (by decide)

def p0 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 131800788865983761 282955883700620822 128147880696417014 195982881916393994) (.w4 129695194190518962 142049501104115094 320393077711111922 12743702704095686)) (.seq (.w4 72415305469378 81285535593076858 129414165813075858 121249269809221842) (.w4 121952068356087198 99574919179077518 61433805658196006 107034143497194494))) (.seq (.seq (.w4 124063177693923106 129693330091353362 272966567229596942 183456919028700314) (.w4 126884112260605186 127588594275001374 209490764551883650 192465673008256838)) (.seq (.w4 332779772139086602 333381802000194226 317154865736256101 126321677605998070) (.w4 61440840844118722 74389793577706130 4859216593358458 11048363158471174)))) (.seq (.seq (.seq (.w4 275495130560004574 130816738819638942 493283478411462 201330635983225994) (.w4 43987524077555978 194291996314898102 298435636443455926 65801876771800754)) (.seq (.w4 120262075792164702 98733221533260682 30057131460758618 242420631071425402) (.w4 66361735384334918 43990650936954546 124908564935413382 49056281088304158))) (.seq (.seq (.w4 18233912316730906 353662669619922 23011956090930310 185430537970974734) (.w4 234542935099379242 195982882031080798 323631792489309426 329687739290161418)) (.seq (.w4 292532371396336046 14566658816255247 60448337227124190 191620573703635802) (.seq (.w4 128147880523793074 191755749443803607 49752546857780678 128147880699168390) (.w4 4856940185328086 49752490178614874 310546947052077914 232718115155416386)))))) (.seq (.seq (.seq (.seq (.w4 4861596076412474 8908748981601650 317153774724913082 20484702691598970) (.w4 16404844598861958 232709881731155806 201610362753058018 18231279371223178)) (.seq (.w4 493957782373074 16818467027747978 9501023857346206 52285211727168666) (.w4 201333874154864646 152636710414099067 102109010142760518 248616039731366102))) (.seq (.seq (.w4 67768225332005106 202453125471733474 333769092211084850 103657053742632830) (.w4 74805056704417210 78182434373568290 332251954971742358 93099749160716973)) (.seq (.w4 17665821249309694 50174441659502186 250903689430505794 107595856457833293) (.w4 194434769428351838 157982638085868342 158827111217037618 158264148379636150)))) (.seq (.seq (.seq (.w4 161360440769220994 160090299755594394 162345630031220318 164456756784730642) (.w4 166145662481404494 166567608660070774 147286555451527526 103097599807264462)) (.seq (.w4 284361970049943458 46802870681931734 103657053744207254 81278182394369122) (.w4 124769712763898378 107597471526984667 250869235425152090 168257777076081302))) (.seq (.seq (.w4 170649399551398586 171212328032211710 126878747918669446 303641279399531202) (.w4 194292511552505202 102106433070863079 284367682381352918 248651241148323218)) (.seq (.w4 17805201397059401 124491200201461718 102108872486624310 250901679426439026) (.seq (.w4 242143343446524717 29907620498970582 144472639047533046 15980227067806511) (.w4 17812185049006602 204809105201365806 67069331068620266 62278264953441278))))))) (.seq (.seq (.seq (.seq (.seq (.w4 95915564079711970 129832182133364626 75653153853736342 24144135089359082) (.w4 100983080118722998 194292511534155854 93100488034255663 62562016206590070)) (.seq (.w4 74804043177854834 97042078185327447 122940675125879938 294745965215291198) (.w4 51440421751161670 147282814701211890 114918913303714594 102106922629793894))) (.seq (.seq (.w4 46796088928571350 194575511431352566 183738393952065354 90426316681579318) (.w4 28681192589299862 303362703529937141 170224017269529898 149395032247837922)) (.seq (.w4 159810431043571222 25403672850929482 15412307648906522 40743513631949114) (.w4 71633639112974 40602771840369790 156149495313793822 155027083064709454)))) (.seq (.seq (.seq (.w4 154464115957368610 196126574306332958 45113174823078150 291538954816520846) (.w4 172760526303727162 174590165193528118 176842029433426798 179093897968817070)) (.seq (.w4 180923549744174062 210196990273066018 331087224420242486 282960994763875358) (.w4 179801407881025966 209497812423480282 194297734317939210 275499408202734258))) (.seq (.seq (.w4 201330240755928618 185426891815589314 194439012980691210 76497577853035502) (.w4 93663257549281490 96899652871063410 61434162145593966 71434306518846010)) (.seq (.w4 74805056796430206 194292511534155554 152772216542370003 99578973727034950) (.seq (.w4 127866199631005394 100982311256528274 54823902613509975 29908591057898254) (.w4 10069145012870106 317156283075467474 320530254671577770 144469512309902854)))))) (.seq (.seq (.seq (.seq (.w4 100981430729908858 325318576362693826 98735983228160898 49056281088300874) (.w4 18231107783433754 32299723919786706 211348936130570 23011956090930306)) (.seq (.w4 185430537970974734 234542935099379242 195982882031080798 323631792489309426) (.w4 329687739290161418 108160480624875950 129699484924447614 107603858156461299))) (.seq (.seq (.w4 130403313943119570 31845016859121042 77723281923441434 212023377792404654) (.w4 32866204378400866 209772385351443642 40743513646372670 122375139685507166)) (.seq (.w4 194292090674023338 130252779845493947 317162025445820490 320530254764114670) (.seq (.w4 282958649662574230 271132268395430026 223140063045951126 40884255421039874) (.w4 201328870652846174 231308214795570746 209494148868545778 305022799653702390))))) (.seq (.seq (.seq (.w4 136765826884894938 141653087352455853 331933865391621874 95887544959702418) (.w4 160797474632435918 158545631946543562 156856726249607558 136168293847077222)) (.seq (.w4 158122779440912086 158156233063994770 10064755522339705 162486371816509838) (.w4 164738240351638038 166427146048311894 200344940873323150 170086423827780274))) (.seq (.seq (.w4 171916079897973490 173604972709483298 174167866830164818 46096473280157302) (.w4 20478109884425014 67067312648037270 81285535489662146 111537309352924670)) (.seq (.w4 120686096524447302 69177232295533982 111818011205635466 155587391536696078) (.seq (.w4 61433805658196694 107878581312622910 64249929901214706 260725674117630030) (.w4 331088899282242474 223144667397428082 32299543526445990 177013952559251894))))))))
def a0 : List (Nat × Nat) := [(2368,2509114256419032959576162781936863325553410095),(2372,34896183958799734436707492019810019936804459233314),(2371,1765648899446012151862029712612030649981723600108124225546),(471,86441664369572064660733966),(1653,10547128932817468576128948907123976339977900298022207772944357926352707607),(2020,740491819460583234847127237142342066602000),(1132,51730331495384452685853),(1766,27319503936257623836392462730939084771608643680780279083499536),(1508,38367194754867394863588598829677930954752462684224),(1852,42374132427733253960116555655656464523),(735,105324043782417957472303230630094575070569802132846440846956134416),(233,6369137147981765842136268695379994),(2350,17431606874070280752061659282980668278606971254030411040393159415967745891207047355708167953169104901),(971,257436938888798275169777903254416316053100715330142216),(1257,3789998940958496273688249843295592818099923400152082645912628757466361006920009440898330377846928518997272367473729096532276919199742240506759670224640719288640368858107287076205336101513642068049528984994037078001941790725)]
noncomputable def s1 := ReplayFast.carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s0,ReplayFast.get4 s0 0) p0).1 a0 = true := by
  simp only [s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : ReplayFast.Good4 f s0) : ReplayFast.Good4 f s1 := ReplayFast.splice4 h ok0

def p1 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 18226206992831397 492591946732466 40744737826083782 291542421021066378) (.w4 154183388297761562 183456919027127446 153478927764755714 49055289202905894)) (.seq (.w4 333342885308072074 209915446690516446 168959226864669686 127588594275001374) (.w4 98733333389314946 209634882179502526 315609691223035450 240460154487772562))) (.seq (.seq (.w4 260687420125025690 179691216223407018 246791344201995965 62982094156007282) (.w4 28926210985789518 33853844934427434 152773062745201442 223286779416349166)) (.seq (.w4 73396908805917890 71715923004295402 64249143862036654 149397368731273294) (.w4 194434769488646154 282958593802704282 35115066382028302 74805254368041163)))) (.seq (.seq (.seq (.w4 121390093115394870 122374452430445810 28083938872072394 634020966761274) (.w4 40463279885582338 183738449938809994 201614726466442338 34833600129603162)) (.seq (.w4 128147889209148398 98734505839368006 240459265426266542 325320642306581258) (.w4 103657053744080026 263079957427070194 271171885020284914 16123962266950677))) (.seq (.seq (.w4 199786771196354074 26529147682491926 234543703883846722 61715632946746770) (.w4 194576915787615250 216946844765558987 223285808639189242 234543703883715738)) (.seq (.w4 127584514117278386 4293986076921758 57773504755761906 291960518937223190) (.seq (.w4 26529147597038022 202140972679501566 186975489240800790 22312559129592838) (.w4 35683866048529014 71148301779922 47077293510039394 90568351386506498)))))) (.seq (.seq (.seq (.seq (.w4 127584518360341926 26529147597033374 212342072984539266 79278663081161) (.w4 189222156748920878 124764275203578002 127584518364927890 26529147597033374)) (.seq (.w4 107002155673392894 306180434179591710 313079453007815178 127584518351036870) (.w4 4296279549743006 306632294644122354 103656903347740169 188101389169106123))) (.seq (.seq (.w4 71457571935390 60307441887420422 306602393207115986 127582405304851994) (.w4 212726588502510466 26530509187126682 61574534610487338 148695970605897386)) (.seq (.w4 325324765475180758 209919230567850990 274620504495166918 227652793958729394) (.seq (.w4 59328570683786606 143771618624479906 185427304076745030 126880783768556610) (.w4 26529147682491946 148695970532366078 278139409726509270 291966673438446850))))) (.seq (.seq (.seq (.w4 140670991831728214 26529147667023214 138841443025491710 187956665131570578) (.w4 185704544012014818 57492632152773922 70375219856794 151505746876635398)) (.seq (.w4 74389840870448330 227649366489368662 61574534567103830 223286345439450794) (.w4 196127617958219906 112670227229117994 332780197358012114 140676751195313562))) (.seq (.seq (.w4 323631783816660334 329678376356479098 221309771577596107 153334303168471494) (.w4 217515369818265747 37372557264225826 4300905111683078 221703483466253678)) (.seq (.w4 306324053504229670 3701307395482054 127162280287608678 182894493004140054) (.seq (.w4 123785425601926742 312933071773306338 111261241803478518 187963185799171486) (.w4 189223239041359466 234264303337412934 6686136762829586 61713506788770238))))))) (.seq (.seq (.seq (.seq (.seq (.w4 128143362195914770 234404516729258710 196121562078977690 61435197266136618) (.w4 194292395675555742 26529147667023214 211873086210159 221350981793552038)) (.seq (.w4 273982391485539413 16259060699696953 59469429409382858 128141670015771298) (.w4 297033223010058246 185570738841919606 182471748018443414 4293303204118638))) (.seq (.seq (.w4 126882183986744774 61435197288424478 332783422875834270 151646136335013274) (.w4 223325270910113170 30758556508953533 151366967757047478 147707930607163826)) (.seq (.w4 220750674120088834 90713572924787286 131802150484386214 61574534610487806) (.w4 204141623145466166 333096379908429254 243828177480262289 291968292632461606)))) (.seq (.seq (.seq (.w4 303649543103382230 304240062311368046 153339624633213033 289713701291990647) (.w4 37366497078877802 274376145265557510 127866040636351738 267194745289121070)) (.seq (.w4 143765756003426314 128143362401044186 153340647021289502 128849042785111518) (.w4 66079414145062342 212726588502509446 194579733395347278 329682194345168798))) (.seq (.seq (.w4 223284047582268214 304249193570440594 288586843519131149 195556623546781014) (.w4 198379503654340410 128849042683534002 140671013181658562 194292125005451478)) (.seq (.w4 118155154066021903 267194745289121070 61717776026509322 204148555222030458) (.seq (.w4 126879383637399294 103657053744205390 61435197232711510 151648936703891358) (.w4 194292124981070646 47078375887511055 22597628978074890 125753333421507114)))))) (.seq (.seq (.seq (.seq (.w4 313640800747327338 194576915821306990 100980640527093270 182612820466141262) (.w4 333483511184270447 288586456998938422 203160768655074570 128150311707023482)) (.seq (.w4 185570640071694078 100981430953383062 124909148950564514 128855098524377526) (.w4 127584518413558938 107595877935942530 315610223778662098 194292395675559154))) (.seq (.seq (.w4 93242272399074286 297000569568169254 189509245246834282 143773413923952230) (.w4 185568037185851294 203999756045165731 297032565880198814 138841335701085711)) (.seq (.w4 203442239264725150 270714342255436690 185564261808153762 198374169304962198) (.seq (.w4 126880783768558090 4296279589457822 10350971293500146 234263719359878798) (.w4 15270784171841766 22171770288249723 212246567527670 19493600309615482))))) (.seq (.seq (.seq (.w4 306143610058772470 16123172213693954 127162280278560618 124066025318583266) (.w4 20342242867848439 291968168112619566 14989008821485574 137152919394648350)) (.seq (.w4 332918344852506690 194292395612507614 61574534567100538 182894535074617002) (.w4 185704522660780070 37366896270705670 247487652809605138 48625427449316658))) (.seq (.seq (.w4 126879233371477250 26529147732430750 66365755330170871 330109556619941518) (.w4 73539725147579554 197812585107361894 61575501007359582 204148413679209846)) (.seq (.w4 270714879091084858 195980738552464114 107596973209884102 304208618833776542) (.seq (.w4 112670227229772714 212726588515618382 106999969596642714 140671141942069326) (.w4 303647945206205354 103663221437568402 207981554 0))))))))
def a1 : List (Nat × Nat) := [(1276,184100796571090501243879382311437557121798024578269242),(2368,27319326154051963276124909043337576597592256078083708384575496),(1491,37388715988681211465241950480786522159),(1842,1257823552774058218793398132909),(1946,11601895932955769536835006681099515792170468622342),(1949,48966882355349881029255172),(2161,1262776220732454673027962511547),(1758,26113736385581484680953586650770020737043314924025662043963396),(1586,27319381336614080377621577796898936099176452299834425954779183)]
noncomputable def s2 := ReplayFast.carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s1,ReplayFast.get4 s1 0) p1).1 a1 = true := by
  simp only [s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : ReplayFast.Good4 f s1) : ReplayFast.Good4 f s2 := ReplayFast.splice4 h ok1

def p2 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 209916455782258889 323631792575292170 105064149384730827 34837156333686166) (.w4 303647945210135534 323348092798571922 209916455782255746 128855047047816434)) (.seq (.w4 38885546491454618 210623063768368370 49047162887406622 308254912807895794) (.w4 296885738151412810 39336937601175766 139543403940188291 314345613424922634))) (.seq (.seq (.w4 124061592899491218 140706197509571314 296463590100238373 313783272280919494) (.w4 195276372750569342 196123619325189058 139510058758376322 131804473992485270)) (.seq (.w4 227503874476675314 152771971964667278 127860427064679626 774105614320706) (.w4 12738282442129426 25690336318652590 321655531806982870 20619173979428706)))) (.seq (.seq (.seq (.w4 148693715686200578 107597742071160938 201330915082700498 26530513538848350) (.w4 61717054466884702 325178646401976022 140708289024691754 37366990969832513)) (.seq (.w4 25122421208186898 190070288246310114 4859315442226262 50033605329200055) (.w4 13761021650210206 13731931897537669 270286417383329802 783460064628158))) (.seq (.seq (.w4 148697503740265502 321664439676770610 26530217301184774 127584518411983538) (.w4 321692210808821346 56093164333635477 7952134119425690 304907775020433418)) (.seq (.w4 201471858807874182 310996007116144778 142503619824916913 330948608498540510) (.seq (.w4 129832624487075238 287070831794783602 74383737889951353 107033018231752782) (.w4 303961662569384938 82690226056662701 93100560941125114 131382485078706706)))))) (.seq (.seq (.seq (.seq (.w4 61717054482224582 62137501709174486 251603747836692783 17385303996695501) (.w4 311387304583045650 183908762534743930 233698969755389953 248059072620464726)) (.seq (.w4 183877933158697490 197668325758018710 240458153117819326 107595877970941330) (.w4 124913349523612598 194576069551523670 79027765549933550 209916193789380314))) (.seq (.seq (.w4 71418884719062 331654039731247414 190914352294855102 634506543307730) (.w4 25121648157065942 210614435156002474 315604949401665674 291969409342571890)) (.seq (.w4 223286010500419846 303651192397434410 75090178412027871 74808702361638290) (.seq (.w4 287044207374831282 127163968038835506 331649078923698750 211125560608038) (.w4 25122421231912346 37091258307510274 194297592580997706 4861591657057834))))) (.seq (.seq (.seq (.w4 325324765593798002 223286178088289506 66085517291102238 194579209313519314) (.w4 61574534610494446 196124096109680298 250592509653394674 775471413921450)) (.seq (.w4 25544637968220178 20338252876546762 315613307621809818 329679063272986446) (.w4 153342403755574498 332779776461051490 313493242918904455 289851939149909798))) (.seq (.seq (.w4 250624220361985670 131240549092756153 130678793143916874 100985875010653846) (.w4 194290394154077870 95915280644347187 287073301308968578 125047536953139917)) (.seq (.w4 287037189345026767 59469236197204686 49052944170680326 15983597545161954) (.seq (.w4 100987113038876502 194575506975432750 212920052452886 60307669779023494) (.w4 259312860946597234 220438057408073366 331655856420227150 201469608201887790))))))) (.seq (.seq (.seq (.seq (.seq (.w4 291961261816086666 250624267613442310 31881003337583277 30189104019998338) (.w4 14435271287574014 18085533960700822 313492761754272178 201328789152276954)) (.seq (.w4 43980613475178078 195282539293150726 122660978458826222 74808702336469890) (.w4 331657166414482230 10351032536604718 26395926373532226 79033589558870758))) (.seq (.seq (.w4 61715254882012502 204148555222025926 124909200554138118 66080144353334674) (.w4 107596767020124038 201471652571055826 321657026436732514 325324765604157262)) (.seq (.w4 223281367746946030 292529635483427254 30189777402300254 58759686003560022) (.seq (.w4 58512347393234246 313531021392283509 125758513128214149 108721593209521790) (.w4 234545078290814642 194295440859535830 201328870662673818 43981961911670366))))) (.seq (.seq (.seq (.w4 31740162684000727 30055049475332014 23997333078082382 20484702691599158) (.w4 333906792969085062 29063865499588806 32300308002309790 25404299953635766)) (.seq (.w4 70375203603086 40463267000680458 245243970521990278 310965053413856410) (.w4 61433981812671714 201471858712582046 321657026436732514 329687722118027466))) (.seq (.seq (.w4 303650762892190750 144467828724769415 219934561212538 245244133835481194) (.w4 194292146431923810 149400392436450263 329544978805362078 187962593082541878)) (.seq (.w4 57491270608551982 24277218912175094 144469267351542094 20619173973264074) (.seq (.w4 153342403742210166 201468877942233778 189223049894368866 132507426995241942) (.w4 66078319109150098 127584471184508626 289251778546832838 60314828297311922)))))) (.seq (.seq (.seq (.seq (.w4 233698900019088994 119276814712112822 260016252910504466 333763233838600106) (.w4 183173004456693270 139969009327215898 130536303318734970 228457719127410566)) (.seq (.w4 228526450290525518 137852676965073801 228491618163827862 16960699320962566) (.w4 57632334393573822 633342319985554 24985175639523334 61151205365842650))) (.seq (.seq (.w4 100981430875395294 313356697416958634 190071615340351102 43989955011482758) (.w4 126880779430599346 49047162931320262 212726588463847090 223289841539814810)) (.seq (.w4 325324765604157262 311003931579065326 245239482267411465 34554135099938938) (.seq (.w4 321665019497877174 67768994333922706 223281522076358238 61433930344637594) (.w4 194579733395347358 303644943105598446 143349161460147127 314345613664649674))))) (.seq (.seq (.seq (.w4 124061592899491218 73541490478220018 153339723470538458 196117838318347290) (.w4 27940250498409191 238762104654339586 46799769828917542 32158565759649082)) (.seq (.w4 25685641744547862 227080678343246538 314342954844357662 121248196049442302) (.w4 245525458610625950 194288912578711814 201471858650191302 129691092320065122))) (.seq (.seq (.w4 323348114068283846 61435626786327682 107005269586548638 130362620209989710) (.w4 198088974816451894 32303245872926302 121245966850525218 61150449452129694)) (.seq (.w4 273527988214112362 194436324370358746 201471858650191302 131382403237746274) (.seq (.w4 194291837246448070 778005686689375 291960703537579038 47083117416225602) (.w4 201471858555691066 290310211963000418 0 0))))))))
def a2 : List (Nat × Nat) := [(1586,37388715988681210542823672106411622447),(1077,34230197037288038048452319224367554571),(1056,18818773918350033422997568617577715808932085243915),(1787,5395462648389048957218437038456843),(939,101328624807149904986224535335728317976213915089914151147019643308792044912656),(2356,190086740809322707395677689902860759635495011802693643),(1854,691491158563083725469379469073962141958160),(1780,47525620721578902731620967329629847562),(2227,8113520976442916081878060751716368),(1452,14684536119864157397130),(2052,85737781903665902934731801407638446084),(1623,114852638899396575825977389),(2285,345764273507662160089331424819483842691119),(2233,57676348987285662219349400307955094547531736039373988240787295391207982882833),(1052,9736190503063184616791678003585120),(1943,944921124746387135798100402621067986374569818958021684614164149488704598443286544),(2062,7740795709535864759639570677596077721764608207039846497458344629315423224273609965582)]
noncomputable def s3 := ReplayFast.carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s2,ReplayFast.get4 s2 0) p2).1 a2 = true := by
  simp only [s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : ReplayFast.Good4 f s2) : ReplayFast.Good4 f s3 := ReplayFast.splice4 h ok2

def p3 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 3562481043841081 31462115090566590 775046177947762 46804447188680718) (.w4 10345337241275998 245525458593975670 201328870662803718 49047163055969886)) (.seq (.w4 20483079237078630 94796749986303638 284647959270590538 194292090734320134) (.w4 107597544419561586 103659098164102866 329431582988477627 329400070852119421))) (.seq (.seq (.w4 125196091435847310 243124743542869634 25404102638508978 40743517911581190) (.w4 302520890110706826 273523933806661254 194295440918908566 77479880910114326)) (.seq (.w4 201612600502193198 223281522354618506 128848609011769798 105065055623652506) (.w4 61435197469166998 194579209310902174 323635782599904130 137860399415725103)))) (.seq (.seq (.seq (.w4 32159484635448242 129414165777416198 121247212404805546 245523985194098078) (.w4 190071615340351378 304207429177250950 321659487562435498 325320638011611826)) (.seq (.w4 112670227229119942 332780197358012114 315607749980788122 223281522354618506) (.w4 81987744483222682 139545422446529038 125045750192609858 125608279500193954))) (.seq (.seq (.w4 6122117366222766 142639911996787759 152631431808749058 129832624487335306) (.w4 915056911289934 126173801991176654 252455572850937814 125047528569900925)) (.seq (.w4 144469791483436038 188242131073961006 52292667838635138 6122370700740086) (.seq (.w4 295487417035587590 148273092415524430 291967412200213958 284821802246541574) (.w4 80309459296413 141236222107388974 123786869797719087 294915829916178598)))))) (.seq (.seq (.seq (.seq (.w4 49050946855307350 153342403509420786 201606600364205082 14321119755965894) (.w4 250021997165748413 86626572158308594 294954901340359346 139549468198249609)) (.seq (.w4 14293855288494146 90431749887821106 20619173870112778 61152674332352414) (.w4 325178646483769462 126880779274355806 103657053744205390 107596934526601506))) (.seq (.seq (.w4 201612390059411154 141233932933333130 194292627455021206 242958013902029798) (.w4 122938858407527758 88989969073638814 197525367984033290 329541349567043058)) (.seq (.w4 90004035676217246 61573396389757434 50454941502084938 218259690684974) (.w4 296890411324342274 240453810866954446 103657053744205334 194576069551524850)))) (.seq (.seq (.seq (.w4 49047163055969886 26109087004168110 326977061942530058 35401407653676854) (.w4 152774149478982735 302938468066201690 79032254011474202 61152322101774846)) (.seq (.w4 291966149648385750 201612437224100102 149397154006761610 144468103529169886) (.w4 40433568408081810 22315788950111894 220330136681256086 26115495000080946))) (.seq (.seq (.w4 100981430875394058 325320633838538422 67768264005330074 66082489430775386) (.w4 332783422878451410 124910927160481178 35115066382028302 131353185886086070)) (.seq (.w4 304208601675932850 325177701416902554 223289841541383134 107597248082289638) (.seq (.w4 103659566315538130 329681498824840646 194297734421488670 256891029812614554) (.w4 202593115836321270 153479894081410654 107005737744537562 277332491673079266))))))) (.seq (.seq (.seq (.seq (.seq (.w4 194578023890488822 153479894059783774 113930284808869850 284474920296842970) (.w4 100841676962207154 208934342975333619 324480113001827830 332777607363891034)) (.seq (.w4 321237777801617850 105486224403407874 61718987306372086 215405282393395466) (.w4 140110103378988510 146302771873517278 124064543517773226 329718680182390910))) (.seq (.seq (.w4 17100547628401445 144893700408151498 312515510732785686 1056023063629658) (.w4 133915995815354602 312543664181546438 28394280081103349 267053814422641553)) (.seq (.w4 107036892466845302 74379833466885730 1760084169138867 295487661848723466) (.w4 2326062133352026 61715632894713962 153478910608475862 138246977605277282)))) (.seq (.seq (.seq (.w4 23292056761342966 46091551101747262 20197485323428142 81702430811161974) (.w4 113788503561145846 195554810994166770 61574526044802630 233417490466543426)) (.seq (.w4 234404516903984870 153338177496884298 133915995928204698 145599084431873626) (.w4 194292550207081898 259422869879066154 144893700354155558 243269208977120570))) (.seq (.seq (.w4 324896857822268494 64530318411241994 194576915782109942 195981400067345834) (.w4 138279025498590082 114211793101231506 277326860973706586 263253932395399746)) (.seq (.w4 107038777850400822 212726588502510754 16259399837620714 240457560261460426) (.seq (.w4 100842166396458394 49190915427733550 327538444232888362 327710319221082562) (.w4 110838650235620778 120264640073371706 49190915523286510 114916478136946730)))))) (.seq (.seq (.seq (.seq (.w4 113226781920136526 195984110292899646 100842166536706738 144998305473564718) (.w4 136595728992373146 114915975390101918 326867182564347830 123076275967954398)) (.seq (.w4 145593067110600750 114951181350016402 141519578539692085 143063039224778810) (.w4 113794718515403226 207101706015149186 233416962097616222 6544995450029726))) (.seq (.seq (.w4 40885483760713738 185429125160174966 194579638730956518 145597396363056730) (.w4 194292550207081898 22310716598166683 38358883527629878 59610360288055350)) (.seq (.w4 23011427638248570 492592082783682 128567078145296242 68329551725659270) (.seq (.w4 275502530782889734 103656173226494678 290702033300426282 327994315273082006) (.w4 153476191899031362 290560179284810250 130958515765978210 145737425234764954))))) (.seq (.seq (.seq (.w4 194579209339342302 201329063889014294 145597396363056738 303651007584871454) (.w4 122661704161862811 146300894920904298 289577507805241519 312229934009749562)) (.seq (.w4 183457464494137878 212585859572372634 322641514674063150 124066248668808286) (.w4 140104305085449578 194292189535997994 87752750226840242 16259399837616698))) (.seq (.seq (.w4 312235843986194890 27096332474458286 4443077212832510 140108604327003230) (.w4 153478695715407074 97042941552433114 133919058319705818 20059457141970322)) (.seq (.w4 138284707998535710 42300684345744030 211117239501954 274791760692970802) (.seq (.w4 146157722328442130 130958515749592366 107737766713172650 185427303885768746) (.w4 214842263665444570 140108604435402206 201612600502193886 9529504105698))))))))
def a3 : List (Nat × Nat) := [(2340,6369137147981765842136268695396381),(2311,4564052244712061833840779883708463),(2364,359202029115358234237386644437171747826341996785434720),(201,702363576053892535650873540673779504611332),(1977,96273316729034509518293793592366217825375208142003600737398038532),(2342,345764273507662160089331496890272557039678),(2091,12907278351808343077964373440177566076097455336864034041479173),(2218,856074579998755718008032637303640401574877105063688924803602414157855)]
noncomputable def s4 := ReplayFast.carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s3,ReplayFast.get4 s3 0) p3).1 a3 = true := by
  simp only [s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : ReplayFast.Good4 f s3) : ReplayFast.Good4 f s4 := ReplayFast.splice4 h ok3

def p4 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 194292546108985405 101826259435692715 136592683989405094 14707507782426714) (.w4 38634255212942454 201328788883177906 146298107392497250 116640636622275678)) (.seq (.w4 129834076299792441 50173479407623811 249598551931296038 140108535517085762) (.w4 22588553827651150 244778242660173210 212866405963499186 10346050131001754))) (.seq (.seq (.w4 145172512585220686 146164138973138526 59751449747726370 246079513436161490) (.w4 189222684992804062 40604133614100574 120123004691874706 72252196324962)) (.seq (.w4 293795895762945746 291967073051285406 124909200425163586 201329063884166554) (.w4 48766882080167518 39339291357548606 116642122812424318 87751698833017509)))) (.seq (.seq (.seq (.w4 138278750660797566 125045750192607290 6546112348103954 143063975503265802) (.w4 26952055839327366 322649675250208246 4436789436290202 140108604327003230)) (.seq (.w4 48766882080036442 127584462532055102 86490716854395562 217091894495480078) (.w4 256777151716857054 140108604423996822 294389219802811982 62560453037071777))) (.seq (.seq (.w4 125749764328722358 145175145289031854 146016808516650318 122935989281820730) (.w4 133915592204029342 220469641485684798 130960667538033462 227788080132101522)) (.seq (.w4 7815099140873422 138274885166104994 15271832384382102 212646031851746) (.seq (.w4 201333994652631042 146298107392497246 100982311257183682 145315015229245518) (.w4 4722044052642626 209773502158282858 85500131000130054 66082489323031234)))))) (.seq (.seq (.seq (.seq (.w4 329687095055419090 201611135912059658 323631783978405930 59708123456933342) (.w4 260442755981182378 122656472891723830 66364677435464939 60024785758654518)) (.seq (.w4 136585756071632078 1337493620195382 138274885106736202 37084944751994006) (.w4 220469641350288642 61433930254456498 291966411677302918 240453810781360394))) (.seq (.seq (.w4 133915995928204698 48766882080167514 312229281295306814 116605005639125814) (.w4 145320723412755610 7996728922416158 261282430745906509 33570059373452494)) (.seq (.w4 74809622560964826 145315917164646026 233698261076843779 52006958219201986) (.w4 212445427068241590 125473318601950854 303648554998366806 145315453263613662)))) (.seq (.seq (.seq (.w4 23016186596758598 11048363172888590 40602771881656798 353662950510650) (.w4 146300512804734086 192462791138546842 145136667797292346 126455401414197818)) (.seq (.w4 329263481401741282 259565170753211378 250586025123581390 145031667605377054) (.w4 145313301627471494 114636964632825918 77761037948363906 97182197147043546))) (.seq (.seq (.w4 209353415659162278 108159728806369094 86485241825527698 227785310812835266) (.w4 61434222321143862 26814810363864214 143061093614292470 182609174010203010)) (.seq (.w4 23018063497729118 11048363172888590 59612516264512926 127587430256803850) (.seq (.w4 185427304010024298 201470179240116450 98731782765482026 209632047407630114) (.w4 195982881916393994 315613745760772778 323631792489308598 266347829354464287))))))) (.seq (.seq (.seq (.seq (.seq (.w4 107603866576030374 61433835728079554 81279294782773810 126880719179940894) (.w4 130958515783797634 146159624891731186 40743513671804178 315613346140594270)) (.seq (.w4 185427304010024298 303645595786084578 329681842247898718 323631783978405922) (.w4 8937764865868831 136591919356380562 52006958193384706 58764384697781846))) (.seq (.seq (.w4 243265429394101574 145315453263613518 183597652220122182 50878004368708710) (.w4 11048363172888590 40462030058488286 146157120755271118 40743513671804178)) (.seq (.w4 185568522392641630 201470179240121494 245239439337262990 26820548329375003) (.w4 47084637734637046 220471303613911010 107600048532430226 212732614298634070)))) (.seq (.seq (.seq (.w4 59612516264510494 40743517911581326 185569862648530058 7957266753066134) (.w4 116605005663504462 48775068218887042 124908985574827162 194579209339347382)) (.seq (.w4 201329063884165154 194298030627034718 22878291439231982 44969550982480482) (.w4 190351290629693130 140110107707774510 113932659938102714 194292189533898458))) (.seq (.seq (.w4 6264581337030331 113227146940449402 319128635238979390 129693523455710526) (.w4 71285471849713094 21044083601248286 123645307391902662 21079804886586462)) (.seq (.w4 138275194649907229 15130691185350686 194992432234954754 284509712737179062) (.seq (.w4 100844554538392518 324334002371626306 240454085717069870 282958319000952534) (.w4 153484077452563610 140104305064744546 138245577502167082 202454693146862534)))))) (.seq (.seq (.seq (.seq (.w4 183451451478183822 194292546005963018 352241016411771 291545573398613550) (.w4 138284531632513102 125758890958719042 143061102358369914 4436308414764438)) (.seq (.w4 183597652312923298 201611135903536230 145743567080198186 240454085717069206) (.w4 86774665812350354 7678390162362394 318844604608481674 136589952557976278))) (.seq (.seq (.w4 74383660460084254 128288274508744778 277333165995793566 111114731960081890) (.w4 146164327898877426 121811640105633614 107736568224222518 61152893332686610)) (.seq (.w4 257910082585822938 215405282393397758 133917658186321374 122377398853244506) (.seq (.w4 4437017032592178 263924158898442282 61435197275578274 194574257161050014) (.w4 295029656297737622 209636444533261234 192461528463906626 263994324705678738))))) (.seq (.seq (.seq (.w4 125749759813291957 245101897368669410 107316026511788106 102389806394313698) (.w4 61438148002777242 93246641444691866 194575511372500262 122375204118269662)) (.seq (.w4 121357284974857090 277331289006083454 277362363183732550 107315880455244941) (.w4 258189770945137634 120122734214843582 108723019084269258 110834369373214214))) (.seq (.seq (.w4 100842145061867578 105063698481614894 209215280974302487 40884255405708894) (.w4 201328870652846174 145001183101653034 116329264679420122 74668717385256158)) (.seq (.w4 107314944158928354 204708919605005282 278034109063826574 143066174601897034) (.seq (.w4 284928639480043322 4439413585152938 133915592264194738 122375689456391770) (.w4 202632728197663538 234124665323327601 117904705679854398 0))))))))
def a4 : List (Nat × Nat) := [(1952,34713529838654320336086337156788129409029561188398),(2056,114852638899398226503098460),(2341,49693877019808835407230729083035020090662045089856),(832,21092631295672917325252454018788420260173404674269322055843876),(2342,42207552918415791026529714943784648766),(1966,105324947789291768791444380639000207534781521770350915285133148165),(149,2415437477509823350148602064746242285422959324031449677829),(2024,23295369903299372616697431096582494526348386680836),(2096,309519467970745247942431842309),(1875,2843674445028256035379050154826257156925571211),(1970,5192928284428313656716038739026128),(1439,12806722124398886970386195138944194812480774779711595812741137),(837,3341245147197069235123043213000230112981635403081900499040)]
noncomputable def s5 := ReplayFast.carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s4,ReplayFast.get4 s4 0) p4).1 a4 = true := by
  simp only [s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : ReplayFast.Good4 f s4) : ReplayFast.Good4 f s5 := ReplayFast.splice4 h ok4

def p5 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 327992189202926749 327716108828350986 202595611024230678 194436178250238770) (.w4 194292189471511962 48493910065909142 39339914196622470 87756293523341438)) (.seq (.w4 16259399837616698 318674705430151626 183457464602789218 39339914196750602) (.w4 125055103828459646 27096332474458646 140112010237641470 318739670084161802))) (.seq (.seq (.w4 263392423600524657 330668636798524758 129693815421868862 130958193636871574) (.w4 297174522293884306 13019504293380106 42863131731230722 245379618467676450)) (.seq (.w4 194573531213139042 128851099922140694 153479894138557534 311353998080284258) (.w4 233698767795200734 74805232912243182 13018688107122314 9782627683074526)))) (.seq (.seq (.seq (.w4 244925542724468754 245102185155332366 140113436267188278 74805232888779878) (.w4 46204209259941514 22308298527147670 48485192218903098 140111297333238710)) (.seq (.w4 183738389725517406 303641455513638042 119136966406085103 193453726048652042) (.w4 26812546805340978 106753815393799670 245380271367988446 282956592432614898))) (.seq (.seq (.w4 111959715039479690 209353415686163290 64253808169263086 250169765515561782) (.w4 201611135903533134 101262497760482906 318704039156194450 121812030845684422)) (.seq (.w4 257904735319428710 61716831361243114 303647313852045210 240460060109901858) (.seq (.w4 194298030616155542 231872263261496302 32299766846136978 190348825242960310) (.w4 280672813236158766 138278441376482966 127722451376216062 194292468633505302)))))) (.seq (.seq (.seq (.seq (.w4 59322136812028206 42855585482219306 36950185909620570 146156205978229182) (.w4 123925253519511582 81282627900089582 127868888233218018 74803936021912518)) (.seq (.w4 323354105571773238 107737989863116166 97040570611207510 61718987306374298) (.w4 212591846803443978 194436178315122650 201329063884164630 129694038850868830))) (.seq (.seq (.w4 329683749197778326 323635782470930466 22560311363707658 47781054057350806) (.w4 26951299918004790 248480931660926450 15270023940998274 101827741097984426)) (.seq (.w4 33433397730545718 303223138481937922 124912151024440750 61715632951725590) (.w4 19918720626656982 10348725969162298 153342403477180446 140110322341318366)))) (.seq (.seq (.seq (.w4 248480931893974418 15270023940998274 138274816636551594 125047536953134890) (.w4 130960182321552894 148134347717411110 107597522982080538 209489626256968286)) (.seq (.w4 234404778963959942 153338177453629546 133915995991248350 194292546005964378) (.w4 127584715913498214 96870821721869186 138284428827757906 125045750310703030))) (.seq (.seq (.w4 5844443345126146 124061296432716934 183456910396559394 291538954816520378) (.w4 145599075773125782 87193343562061202 15978126724368942 10063694649295642)) (.seq (.w4 81285535413109686 93383247111457890 145175179682584062 266771609404246794) (.seq (.w4 263955120306463718 97323694966115062 111822426433195146 61996764211907342) (.w4 107597102040680146 130959314623336562 352829428013974 183597712450454662))))))) (.seq (.seq (.seq (.seq (.seq (.w4 103656366618383454 202595546747571754 303651192208297366 126880783838550706) (.w4 325319147664511010 259846650212062610 316173143586316982 4437450992197710)) (.seq (.w4 332777787799701570 324339345481601082 107737766520097926 212588659880039574) (.w4 240453810839164890 201612596144444822 145736746650636330 290838015274227090))) (.seq (.seq (.w4 240454678364888806 123079376898166494 194292567428762418 121529055910795058) (.w4 89018430935206390 16118301561655130 145180367902933626 64569252118593662)) (.seq (.w4 86486165244938921 26673209476320438 312687962327420406 144892510648214565) (.w4 21886648713156078 103656237632390466 138278948278568950 316167263786172874)))) (.seq (.seq (.seq (.w4 64569252104175742 314620624564064313 312657979040403290 145736746671345066) (.w4 98731791229062698 209494140361707490 232434922288620315 136595454236098958)) (.seq (.w4 183314394730793026 40462030220629086 291538950521422194 316173924092581014) (.w4 194576915782116426 34977713409560078 195981417186136090 23018063497729118))) (.seq (.seq (.w4 185430537970974734 208928695110533518 145599075961348874 194291974890524706) (.w4 141486010169762798 113232850727803634 145738103940650818 237357611753972407)) (.seq (.w4 136593212149533090 244256145376353894 277186849441257994 112663832017180510) (.seq (.w4 96900765157624818 212726588468431230 194436178230059802 100842166473397658) (.w4 183316559459848238 76031829677150 18233229246792830 185430537970974734)))))) (.seq (.seq (.seq (.seq (.w4 14007655867548650 315610193634598630 145315900058051738 323631783793599518) (.w4 86630174569636278 68330981974149530 114492925427648262 234547900199536418)) (.seq (.w4 253120369350352962 127587026662654350 35259166991390146 315611155871240254) (.w4 201329063871845786 123084994645528618 194292550207082530 138245775191122974))) (.seq (.seq (.w4 71655310173366 21043950349524286 195560690781324818 81423030192117170) (.w4 235532869310025206 287323217085271602 129692673051006358 201611135903538338)) (.seq (.w4 123084831454990378 240454085717069870 326022610774365586 287319398625116558) (.seq (.w4 276764267321952078 121818194227564602 107736568224222518 153476114463131410) (.w4 124911094562887578 201329063871847090 126597814107051614 194292550207081898))))) (.seq (.seq (.seq (.w4 192466493473334331 108585464201022858 108017897123677930 14006646514191354) (.w4 127581696535371682 123078011105387578 315611155871240238 133916154841994650)) (.seq (.w4 325319147664774746 329681430096844178 27094605897570099 145597366496599530) (.w4 331792847780286350 35537991013995922 33995140794876282 96588139877696846))) (.seq (.seq (.w4 230602740580157962 42855052810193310 146160316514369826 33998250431259699) (.w4 127719281473816150 206962592010798214 326027271848403038 146157722328442070)) (.seq (.w4 130958515749592366 34977691955305962 124908985833030634 201329252867577238) (.seq (.w4 185428214473496158 201613008479523994 107736791546794026 240456486460656566) (.w4 247883851912253150 86626864066923062 145171778083038438 32345050))))))))
def a5 : List (Nat × Nat) := [(1825,4178458662836270379904206951817221),(2292,335256694477072256584740121903446535169359864593113105),(2181,4178520560141720622030209966923793),(2264,40924889470703998936385090735646095871936286679057),(1743,2339651949652576848998798871349754450499370406455433747246456424926950898122216660914109206131451250535030800),(141,1538921578825864513830319599043112006779518987),(1765,12806722124400074451633232650442751923722803852296497001537541),(2342,4564052244712061833840779883708478),(99,1379395662178266541278412740165892988711169002136020443141),(1484,4564052244712061833849577587408960),(1914,22498512019778414739416976160843190002270446491590144953556997),(2357,4594259799092919571857617886338271937955217436),(1638,41873278325176003638506019126639804421),(2316,1557190589662706257528102191604577986095207548957690806303),(246,81240309150354570719163848153656681169700923252368333495514527240328684307102588600226203509987502223636269289938938556699754527)]
noncomputable def s6 := ReplayFast.carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s5,ReplayFast.get4 s5 0) p5).1 a5 = true := by
  simp only [s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : ReplayFast.Good4 f s5) : ReplayFast.Good4 f s6 := ReplayFast.splice4 h ok5

def p6 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 124907697352934361 85782031230509494 97603559245416170 129693278693559114) (.w4 194432703621303702 143032327143493342 146163919916836042 287605937494367378)) (.seq (.w4 127863089879516962 121108291786184502 326022349701456738 118997263793857510) (.w4 107737590424603782 185424602351339562 257906131130451658 215405282393397758))) (.seq (.seq (.w4 194438471850992054 201612596144443426 323631783978405930 208928733813083662) (.w4 241999986070427627 141515764473865342 27092458297298914 140112010406462206)) (.seq (.w4 194292546005963018 50317489950720771 274792185888179922 138275903320558094) (.w4 282958593826164246 129834329534696246 194292537342758966 89440548686700163)))) (.seq (.seq (.seq (.w4 144891999560213762 22029254528798190 274790983504430682 146160337963517582) (.w4 145315418948439462 183459951282163598 100984810982020198 145175183978989346)) (.seq (.w4 274831059721454906 61433449235031297 90572044920620502 126879065598010582) (.w4 282958593826164770 194292099201436470 61434655158011570 90285618088708590))) (.seq (.seq (.w4 125750515772887062 33996493709705842 298435645844691758 140108604332115634) (.w4 183738389801276766 494133861356698 59603655664796810 212701850828810)) (.seq (.w4 100984806785877122 145034446490634018 194292468552634398 86063622211541807) (.seq (.w4 120404432513472642 120442043633437390 89723088788589245 125471892819872142) (.w4 183458739942917050 145173487478183014 89870134560395298 333338796368663926)))))) (.seq (.seq (.seq (.seq (.w4 73826938134924790 118152795876820882 274797417245510162 103657594860668218) (.w4 50877304531129694 43560020063092750 291538950521423518 64249745192064150)) (.seq (.w4 145172907659431562 52994163765646738 202311172477224390 60307420496987790) (.w4 128568156056652074 303369781618215406 80292977015855666 90430362781550290))) (.seq (.seq (.w4 43562085979981998 145038977694369782 146297961355477986 282955883769433998) (.w4 126875273272693858 234545421954516322 194576915785389406 494133883241062)) (.seq (.w4 40743513671795850 52285211727168314 634175581388806 153479889942414478) (.w4 145599075773126242 27095963035306806 329681429990021098 194297369360404514)))) (.seq (.seq (.seq (.w4 121914707508929566 148129889529039874 28081086853221290 209494148795928202) (.w4 240459265426266634 325319139068289802 208934862542280082 323632428017063362)) (.seq (.w4 81982350868382467 136589557246003614 5559163222557130 143060479401590946) (.w4 26990199525806114 138276573093110185 308431821572086434 289435705036440650))) (.seq (.seq (.w4 185708860578796766 259313282674399838 201610886740902654 1204491462446634) (.w4 50455478361456814 4442196627490402 39337470303077738 141477183910121514)) (.seq (.w4 266916895231122410 74663507668438874 73539003445349858 61572653360414894) (.seq (.w4 234545254467835722 269446601051807850 34974754197540894 240453810679514090) (.w4 201610538860875810 82263168807669262 212726588492548478 145593067031696794))))))) (.seq (.seq (.seq (.seq (.seq (.w4 245520230300751250 146300353850837930 133916163449094270 323348092613498258) (.w4 194576069551524994 64958499506851406 127438081359513399 190489970802755054)) (.seq (.w4 285071176624965194 41448828904218642 33989943951950838 295478973433158375) (.w4 86489927794073807 26820058703136498 220469641467596278 194292099211266870))) (.seq (.seq (.w4 33995067992736507 228242561606026930 122655489318128989 71187147984954) (.w4 138274885106737358 48769965814122294 126878657568637922 127584514053967758)) (.seq (.w4 100985876094454658 194292537350228046 284606530786103558 4719170592377770) (.w4 62137484510038058 234545254389581526 145316136322408554 195980816045641614)))) (.seq (.seq (.seq (.w4 133916163537706174 204423811093042578 194576069551523670 120365881875172830) (.w4 274935143939902750 73539196754267994 26812374932855554 261426286326122214)) (.seq (.w4 133919058340157098 85500130953860546 100985876094454510 204425636511811662) (.w4 194576069551523670 90004339321312658 197526948367633902 108727133626242546))) (.seq (.seq (.w4 273810837468814158 204708919740668566 145034412033906350 240453956700275682) (.w4 103659141033563542 107596934515984354 100985876094454998 204425636511811662)) (.seq (.w4 194576069551523670 183738389718699486 122374452455965667 493283468972094) (.seq (.w4 245243970527757450 220469641347273878 4437227444308046 61433930254456498) (.w4 103653987153026238 329683942551916074 145315899995264602 323631783856645150)))))) (.seq (.seq (.seq (.seq (.w4 315611155871239646 246360992729572335 308568285442410150 134618171620623443) (.w4 222013690685361866 16259262519640622 317020587878451466 135604540729922914)) (.seq (.w4 19639654158013842 59322025228337890 253683224773466970 136029489126906950) (.w4 269164374346894418 9931388294600946 317015008668094154 2464102230857602))) (.seq (.seq (.w4 310823431110722570 135888197552246186 269307744656887566 207241881088363998) (.w4 65515545040197386 111959869695921142 61152601307678426 303047144915143690)) (.seq (.w4 307729164890213870 224691237800977266 35402584639739762 113929743647313510) (.seq (.w4 108721593202707566 97603353179262378 3170409815804958 185285587150905290) (.w4 196126411135193338 217795092252235495 123641716802655942 307723319433402415))))) (.seq (.seq (.seq (.w4 94791266301839506 201188055769221726 90426222205507447 775831214329350) (.w4 315182625256965714 316313954105102494 144750991662714438 125051123360274478)) (.seq (.w4 153476501208367194 217831122816275602 232572528470595637 205125681731012362) (.w4 149678246746591250 217795126585401266 236936236837049826 206257251060882446))) (.seq (.seq (.w4 189649488745136218 90003567469205262 121811712924124998 76353396762019990) (.w4 61997958368402738 125051376699771926 123081356759605194 285773798840145666)) (.seq (.w4 66217119328966034 310825041703536346 97603353175070278 206289785589664798) (.seq (.w4 125748960883972461 129699012530210466 125474004882784378 144609704192050118) (.w4 214172927344318150 10067087686179537 94791262079355026 88312414))))))))
def a6 : List (Nat × Nat) := [(855,50790036737041586935048905992285735054056371486784),(461,8356897516518026440255934534230161),(1721,25913396294296858951556817345008438004629736038380702678482948),(2099,699643477884794318580812877823215749136395),(1621,47134844071401686843801262091693478153781485076484),(2299,557135283778327860576267075648),(276,314471529510732877071170805771),(2187,13293780972539794241654576772643127307),(965,181107275842424754922636389855832302838555403147018287),(1015,1094414559713301076531280560267),(1465,11752113858524720355580857453569365830149189406541136808632337),(2250,99153401692451460548485909106554894682865758412761140220049629196),(1521,10933694074620487482566112905425165675768607661121805888086516638802870277),(673,3538158374542891687011047648279682100623617421638231959636929029500804197273697458598047553536005)]
noncomputable def s7 := ReplayFast.carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s6,ReplayFast.get4 s6 0) p6).1 a6 = true := by
  simp only [s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : ReplayFast.Good4 f s6) : ReplayFast.Good4 f s7 := ReplayFast.splice4 h ok6

def p7 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 4296309560117893 44545185753044114 242562081247397458 316310397872181402) (.w4 214134573421891142 236936232542082530 316736179419814926 201615362230391954)) (.seq (.w4 190206846570010342 206397864076318030 65516047520306954 61152798881023834) (.w4 240458024072580106 123641205735099202 125051376700957314 123081356759605194))) (.seq (.seq (.w4 109144900837512774 108721593197991682 196126411147386298 201611134716450194) (.w4 63687761611134098 196126411141096066 240459265363349270 62423005589348302)) (.seq (.w4 315611988913752790 212263962446879 5563195982415046 47649039460665410) (.w4 93246989248827162 26529092003892978 108580847196507590 108721593171249662)))) (.seq (.seq (.seq (.w4 194153285977972154 309277092484808842 39060805702321162 136062109544419086) (.w4 125758633431207665 67210304800364890 130114091010033534 36390079127686938)) (.seq (.w4 4856940180738318 135745445910091362 214982391306196366 207663968832921062) (.w4 90003696317961618 61715800329619270 120794287928314898 126594451157093290))) (.seq (.seq (.w4 210479032132772386 153480366599643686 124064762639746146 286337822574289447) (.w4 227370696126303790 122374452514069070 308566949858705774 185281077620834482)) (.seq (.w4 201607652784280670 124060227006439974 206397851193382174 282956493649811206) (.seq (.w4 311664480342024743 125752680605749506 224975298507644534 132790486814889106) (.w4 207241880982723250 72519044433123078 299146673467229978 122374160402812942)))))) (.seq (.seq (.seq (.seq (.w4 210481042136698474 185284951496136954 307585833289982058 196126411199155642) (.w4 109145854563260174 286476962419515830 206397851193385966 107736791519663878)) (.seq (.w4 108721593211096198 267756393810955074 185285586257289994 134056926759690170) (.w4 315609747088543814 93248409880339438 322926095065878666 124908917062566626))) (.seq (.seq (.w4 73538299181471006 118995747675506502 101403239465684358 153339723470800610) (.w4 2466692185658514 321978650877169850 148978428946876409 320959356489111262)) (.seq (.w4 124908766790355210 270856788914805426 65515545040192522 61574534604720130) (.w4 204141588784679642 211743285706952134 190214998627910738 135043772790149382)))) (.seq (.seq (.seq (.w4 286475609421713594 51018328744890586 20344218580746294 81424812622545886) (.w4 16114745498603518 192184378600793022 97039608474572122 2469135953626842)) (.seq (.w4 38920377422513242 153339298464211030 150663602493265042 286480424075071690) (.w4 194297979093197578 319125491208987583 198376316886914878 320959356326447742))) (.seq (.seq (.w4 307867651752141770 125047528423489818 4862781441254334 80432585096371010) (.w4 118995958134672726 97744064768445830 62279665106224842 2466692250011366)) (.seq (.w4 38920377422513242 153339298464211030 150663602493265042 303647060464832714) (.seq (.w4 321981820750471118 74270757823101 5561976211574118 322509358513590410) (.w4 128846667410121702 39201852399231934 240453784904990790 303641279596928974))))))) (.seq (.seq (.seq (.seq (.seq (.w4 291257342629056562 112805712046920990 204141605965073798 271416844228301062) (.w4 39240451337293566 148973476924295853 123780663289782838 124912632261840894)) (.seq (.w4 97040952930669854 118995747675506730 97744064768445830 61997958201280202) (.w4 185285582976779998 122373529025843386 1901513048630235 34833149224223610))) (.seq (.seq (.w4 9926389136691338 322087597033202258 39064091406437782 311104850432820594) (.w4 112802293188200526 61574534588992502 291264498006033418 150665135751633730)) (.seq (.w4 190212438780091938 315612560221869398 151222579601936126 323631783811293622) (.w4 332781425618624035 212585859604220854 142358463004838835 16255590203991054)))) (.seq (.seq (.seq (.w4 266634733212467658 105351985229660898 6545068464734442 211121265508662) (.w4 49471041836222118 211740631702242530 135043347639766494 192462967352393866)) (.seq (.w4 201611135901961658 31985810226876618 33285105367842818 148971694446681926) (.w4 139084792635135318 57773431545898166 33995664748118194 195555708597371338))) (.seq (.seq (.w4 284505228729062834 250165534970808586 107738024414094382 240456486460655658) (.w4 192468112434859774 201611135901963358 325917470874996938 31740953029451465)) (.seq (.w4 105064931202106082 325880817834599098 145884004008659890 151228583921390942) (.seq (.w4 247736379875593010 59743856228761786 211748010456059902 113931448698077322) (.w4 257769391428963462 11899647246667334 6262824686256774 144045611784805250)))))) (.seq (.seq (.seq (.seq (.w4 153479838302278750 139122084724151906 192463147750199530 290386169711628030) (.w4 64672709241800878 280702730883206223 34833548432057086 257764607708827786)) (.seq (.w4 312792458822229910 61716676743336170 135043399179376538 192468112548495498) (.w4 151228583921390686 324368972003478322 308573405095206221 6126626966406802))) (.seq (.seq (.w4 144045611983905526 139128905087919178 151788596090701890 4861170861546162) (.w4 192462967352397334 105381809536176394 144049163766407597 195277094074515958)) (.seq (.w4 148971368033620078 332073967184448482 323354118599412622 107737989865741254) (.seq (.w4 257909322291153134 135042072034482074 63826385018525570 66078499259483874) (.w4 328694583806991670 98731121389277042 124773392402843438 125468065855899438))))) (.seq (.seq (.seq (.w4 103661215523608726 211745265908518366 127860770782388802 189926376807400514) (.w4 38497430522236346 39336301947191298 26529164846899050 49053167375422558)) (.seq (.w4 64708675349580722 139128316594037497 74663507755863874 127861981948612066) (.w4 41869697244005442 24982078868619910 774071253008986 6553709924384774))) (.seq (.seq (.w4 273664232943845570 49047824329801890 183456918954118734 192462288718205194) (.w4 189930968049063114 126879460699215458 105381646432538054 324756098815435917)) (.seq (.w4 148974877271722510 266634105928876494 15692481427217282 10908248422810322) (.seq (.w4 25966073044467730 144046634011002534 277183563787470206 106753286993155970) (.w4 258182114 0 0 0))))))))
def a7 : List (Nat × Nat) := [(1380,557135284774506110140390375488),(1928,557135284885186574582647685184),(225,33234472732328945128500365247134294021),(95,560821898512550495082830104985145623248924),(2315,27520371203763715215831191820652110574838736887771779366526981),(787,2698708710706663700114543251883604576927105163),(748,175120142829371602870578495402753348716322865480458257),(1969,2495604256314916152655352793502833444930678507586965882657136573301176337019948862249713441884788492890939406)]
noncomputable def s8 := ReplayFast.carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s7,ReplayFast.get4 s7 0) p7).1 a7 = true := by
  simp only [s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : ReplayFast.Good4 f s7) : ReplayFast.Good4 f s8 := ReplayFast.splice4 h ok7

def p8 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 151222579588964037 103657612200185366 100841882992577522 30328930916409031) (.w4 17663488951124142 919310053475302 95634020425473442 144048274657052946)) (.seq (.w4 220893889817417538 124911674425679110 314481703869420890 151788458631828930) (.w4 270288624994553314 201612256786583410 126459145749762250 29205736893516082))) (.seq (.seq (.w4 148970637953404198 247777958354944178 144052973351281402 145880275927897290) (.w4 633904180334450 247772864413900850 115900871475536998 111119452114849742)) (.seq (.w4 105063810205819642 61153185395581998 198372807800063706 204708919740666118) (.w4 74663507590715910 151788458793438690 126880779390484618 69034901417566954)))) (.seq (.seq (.seq (.w4 113789542929467774 135044176542631634 286477086847736498 194578844337120238) (.w4 105069817649274402 308573701547298954 19632882027922118 236236762672463938)) (.seq (.w4 4861596014679326 152356927660392515 266768602912596422 6272234947811202) (.w4 183316177078001250 2361138948145218 120686942605482289 308291930118496710))) (.seq (.seq (.w4 35676955468825670 135043424945250390 145879021627184738 315190858808329287) (.w4 148976676708488622 120687045596613602 73575220579702 308567130247339422)) (.seq (.w4 183316177327554722 73535408666772550 204147704818501338 126879460699213566) (.seq (.w4 103657612200185286 85357825843698951 80861630714679246 303221347581629950) (.w4 144051281235741242 260303594832043239 34839286521463338 148977458456368558)))))) (.seq (.seq (.seq (.seq (.w4 105069818652330978 79027194432651266 6124535385753602 5701751679296066) (.w4 183454634034798178 207099893666485338 187679155292151046 126880779390484618)) (.seq (.w4 103657612200185286 61435626766535406 240454120076285854 148938452636601266) (.w4 105069818849075958 308566949858706426 270295389694918834 98449689252269938))) (.seq (.seq (.w4 49047824329810918 112664072521584206 214838939415938770 240453785161632690) (.w4 286476962370360522 4861596014682890 194292554690924746 271416118387483630)) (.seq (.w4 271701364199957227 493721559172218 49471041836220422 127863214561108546) (.w4 61157583465025650 250168043420060830 151789137216349282 135043416310094514)))) (.seq (.seq (.seq (.w4 126880783685451914 192462546222385974 634462537878970 309272458287453346) (.w4 122377708196930114 123641755610059990 148973111870923523 32167649630687230)) (.seq (.w4 104216116625739634 262831780012036330 211749354526417474 151228583921389022) (.w4 212585859602123766 58162987340339890 33988814307917846 127722451235315334))) (.seq (.seq (.w4 152349789465023822 493476908663447 33994848705389282 99431445872582278) (.w4 152349789389914774 194575446810895582 192460798195076630 144048751434080106)) (.seq (.w4 72270820125615327 92404127773952014 315467729580133262 332074650026836958) (.seq (.w4 100983269051928574 332107248978298958 10063707577720617 290416052914168574) (.w4 135043399074384786 156397715548868118 156996862441883574 159395090576114118))))))) (.seq (.seq (.seq (.seq (.seq (.w4 106759020806209822 161078958276938642 163190080733778418 165441953564135990) (.w4 167412334237258346 168679014613717666 170930883118568138 172619784520274694)) (.seq (.w4 174308685921719090 176560550161617770 179093897968948138 164316521823015918) (.w4 93384857792615450 34838066841065298 193168102047161662 332635100432240778))) (.seq (.seq (.w4 332072584426625146 177546210812040462 168961159567709462 175716468825849994) (.w4 183595135374923162 155308566631616854 153901148797079854 153479829601194294)) (.seq (.w4 187678725950215778 67908799690249230 111959715082864682 234118678100903838) (.w4 187537966761579482 62278870574892770 194436474650037062 323348337617210930)))) (.seq (.seq (.seq (.w4 315325561858100358 132092133793663054 107743813863809770 118997263877872802) (.w4 194292223893636826 315612100782661582 244400682812938930 329262189533137526)) (.seq (.w4 34836224284363738 62562359938719038 142361868917613806 26390334270935038) (.w4 331231135717327590 101262497723125350 287604691953456586 102249287944840166))) (.seq (.seq (.w4 107737989863116166 61153400133586262 212591121079011034 194575511274330802) (.w4 183453276902984502 315326274890436874 314481948626461794 194292554548977186)) (.seq (.w4 303651007697854414 87752313012393883 7670732261756878 90004340456755310) (.seq (.w4 223955674235996870 93105994068461986 124347294143684698 81559283686346191) (.w4 17666748956740030 209388587259855066 106753059362769917 209351530202466902)))))) (.seq (.seq (.seq (.seq (.w4 61715757398035298 152351099361106430 250593283598392966 194434567519932554) (.w4 123641914416630582 209772389819552010 93632016967735110 96900696432118134)) (.seq (.w4 328695215167179374 108159222197227378 152354982184028950 81279754564477694) (.w4 125473872651687874 189929052515140270 153477312808681610 315323839516055138))) (.seq (.seq (.w4 314481948626461794 234542037360254926 192468146988062146 35403761347009202) (.w4 21322062375748834 25404931272016518 8233622013280270 308568770728231394)) (.seq (.w4 194292717752752002 242103916955378670 77480477785131242 317152834294323118) (.w4 78187322169956334 189649493015333386 192323634202613014 144049503108665394)))) (.seq (.seq (.seq (.w4 329540490536326431 315186254676822590 142361774258463870 125749742586499070) (.w4 18226279998226666 29204010243916382 59883807738101778 308568285451716258)) (.seq (.w4 201610264049681390 64249745191403658 74811976185873778 145879021915541162) (.w4 103662426867048398 212589957121116918 240455872403809034 95878757445866906))) (.seq (.seq (.w4 15976503227517358 13159842297092018 32581705659908098 139128625827873718) (.w4 111540504763769258 266775870019145962 111818904581769994 61433814258486030)) (.seq (.w4 148973915027211230 129692801958350962 234545417598207202 212589956999219958) (.seq (.w4 64256664385561346 240459265426264330 151228583914313050 271415328050451866) (.w4 194297699901966414 201651268206665678 328448611278594121 0))))))))
def a8 : List (Nat × Nat) := [(2234,557135283778327850679051747345),(165,343042014876607560203667434284599382220805),(1663,1846861671546916994764363024757082950630250741352395208722182685581335),(1432,557135283778327874320162422848),(2333,1569456541762019936760995282834487982558691106305130766474)]
noncomputable def s9 := ReplayFast.carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s8,ReplayFast.get4 s8 0) p8).1 a8 = true := by
  simp only [s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : ReplayFast.Good4 f s8) : ReplayFast.Good4 f s9 := ReplayFast.splice4 h ok8

def p9 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 74805056814523509 634651517097946 299561494219261134 152357747904946494) (.w4 129834067596089218 192182896711898314 207101266976542938 61715267793262250)) (.seq (.w4 274935332888713726 19496688593478926 227227102390717934 25403595552791098) (.w4 633651578733562 59744891315617806 211740631702242970 127863214547998190))) (.seq (.seq (.w4 49047811587248242 220469671713509594 66078318909789874 214838939415938770) (.w4 132085214530180706 271418184203707114 145878527842254986 323631582078768530)) (.seq (.w4 303644943134040842 73820113403157171 82545167834351938 267621342938336778) (.w4 124629048338744662 73679560594989255 323769377364838614 143491161642960678)))) (.seq (.seq (.seq (.w4 147565655407272134 138560586445291982 42582549906529254 43849436446923446) (.w4 150382587030209518 129839002513640858 201051918276431326 196545556955600490)) (.seq (.w4 21463237974753718 41026350097958558 140394438622117906 116434097149251138) (.w4 17103932116502986 48070019377336490 90991165080801358 123780586073819690))) (.seq (.seq (.w4 16257402797100850 14570558556148970 35396816499974762 201051918276431326) (.w4 196405171684184330 57913946940315090 288161379649913482 126597057016598422)) (.seq (.w4 256497283125811182 127019438059098290 202034804304974990 21463238093377802) (.seq (.w4 140394438621855754 295201458217356866 279860873325287138 240599354312426210) (.w4 117589893195305082 108017897123940390 185144042358246386 352314192367882)))))) (.seq (.seq (.seq (.seq (.w4 100561219928130814 232014758387321970 206536183575940650 149821106078554758) (.w4 150345617077506082 127863218672436206 114069626345556970 143486196660771886)) (.seq (.w4 125051849055208170 124908307203951146 153480366675791906 232011747658503314) (.w4 238908189604515370 6404026203709270 140394438621855754 112100478348759202))) (.seq (.seq (.w4 73649900741529766 124484531332385966 124626862032357146 318146552106258274) (.w4 185143977747875038 185285587268869790 44965638282609078 91588934324920318)) (.seq (.w4 257060314679806757 150381217060296786 295200895533386282 206818315519462514) (.w4 196545909092192290 149823472461486530 282256323795947074 88990286964922082)))) (.seq (.seq (.seq (.w4 224267088335145474 323769377470613554 128426812967553002 83073097524776378) (.w4 146862139718174818 73820671701223146 45392167436884238 122097478606852270)) (.seq (.w4 196825661815721362 252589416863831510 150100046842629365 27945000837908154) (.w4 92535862953709646 256075448625465930 108017897123940390 252559180490148850))) (.seq (.seq (.w4 148408744485001454 186833192781023786 125045754587709534 26533245151412386) (.w4 282956506605356130 232011751953601998 198237366127889962 6405104109814678)) (.seq (.w4 185285587370578098 145315229869998690 44965638290480798 128427530247675902) (.seq (.w4 82546396031650347 47641381490724130 129834918023598178 188662466495841254) (.w4 14993024408165306 6969248110281126 61433779839894718 99998213999239646))))))) (.seq (.seq (.seq (.seq (.seq (.w4 125047524068363038 100699676783615114 105204702162259610 9790264423551154) (.w4 57914247424836770 639312507503030 44967008577585162 288166142956342826)) (.seq (.w4 282955741990821534 238908189464006074 185285187912536098 128429007777632418) (.w4 9823189482898595 279012562722431081 143490001923014934 149820710934220254))) (.seq (.seq (.w4 72129962157870998 282255262804018906 53974644904136134 245803832570873086) (.w4 230918953361280538 292813409091388585 231022401759151282 206823199074884002)) (.seq (.w4 128428608326014098 54010796689105027 9922304541532265 292808147767070562) (.w4 185285187854732894 61716753819176514 195701789202646742 220225275023658098)))) (.seq (.seq (.seq (.w4 10344529891500137 220188329625723010 229617114423435462 149820710809442950) (.w4 196545874823548482 61011567456360158 198237366098007722 206114640901901098)) (.seq (.w4 136875941452488903 138562897090248706 305198132193198638 143482661802804566) (.w4 124065746187259798 633796772597218 190348790925033886 124910656464296730))) (.seq (.seq (.w4 54403974063821966 41280003359704286 51447156283343730 41347858654107238) (.w4 54540258755547257 219202475916723350 36100980670011770 41448828864889546)) (.seq (.w4 293094884028514310 279018910671118278 106194279907399210 150238349278514658) (.seq (.w4 122797197499109546 238905762812075914 80435393925158026 205975308017142562) (.w4 198230614273755866 274513047429122858 61715409542254022 41734976941917910)))))) (.seq (.seq (.seq (.seq (.w4 140390216799690358 240456288970022742 15270461216891318 245806843317387270) (.w4 25966666006992542 2468556193992158 274368813941727318 245768932697904886)) (.seq (.w4 127021301999411690 219207916601056886 211572259881986 113367884707995898) (.w4 291262324696091718 127863824282228962 283659682911555762 185006719268364486))) (.seq (.seq (.w4 113930284740711566 196545896172422874 61011567456360158 185289276497401514) (.w4 303645565811101858 100562985154189046 240456288974343282 143483336162713799)) (.seq (.w4 358563314992750 44970156701588834 42582515543248342 292248234593948962) (.seq (.w4 185145811854105370 128427242526678646 204141605965072426 150379086631868150) (.w4 90991267051968226 138556557895998250 221733938119118294 234263745047102990))))) (.seq (.seq (.seq (.w4 261708860972147138 53691817845130906 297026471321600470 113372935571579018) (.w4 150382587030209518 208225076243402138 229621636949150638 185145811888442906)) (.seq (.w4 140390216799690358 61716676509765186 97748471529670358 206819969045038794) (.w4 100562985083281238 203582998215560343 14997821794615534 53691817845135698))) (.seq (.seq (.w4 297026471321600362 286189766331670666 150238349212328022 122797197499109546) (.w4 127019395145080714 274373383750489846 149959713131009170 15235094225686370)) (.seq (.w4 19641841088528390 35402318328037658 143486458669891682 8521642728688618) (.seq (.w4 74241299421663026 295200895577820642 238905698406304554 61716676560884874) (.w4 295238060006508246 0 0 0))))))))
def a9 : List (Nat × Nat) := [(2333,2698718240108400113767472525792596897305862282),(1708,68009678195596661459845184),(296,21468314413920170325303095900429857201264842235918),(69,2525859469868771908499498435713266303849009342302468440092),(1640,104501693299557011293597941073004806954659213944390344742038192132),(2080,57450413452576648330956095059071178643366548724050430746629804527693701832730),(383,124527218575550454076514458),(1564,31583698816943264785676822412110084465826166403249072762296318546290600752972719416918047),(1592,21103806890246918210853872080406036487),(2033,7012989923410235391962413947640524736739080634977319767760018040670117899),(293,4193008367071089548691654913043606468563632181),(1418,6681658907336879099625435884114669670335158995726277299226506440361631761),(2170,6681658907336879099625434879187320103243657330802942545989193081773146116),(2097,3229251031663553995611007488423843711554848655201126871798139233727755184000475607588163605872644)]
noncomputable def s10 := ReplayFast.carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s9,ReplayFast.get4 s9 0) p9).1 a9 = true := by
  simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : ReplayFast.Good4 f s9) : ReplayFast.Good4 f s10 := ReplayFast.splice4 h ok9

def p10 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 97748471530463429 41734895204239050 140390216799690358 282255344633843746) (.w4 295238115882768098 26111333350051821 228910862979895470 185144450388664930)) (.seq (.w4 150379498841771586 50456199927336087 39477675131475990 148374020783803982) (.w4 143486454274791906 25412572285174442 59743070249754874 229617114444662426))) (.seq (.seq (.w4 204000512059444014 113372935573280410 127020172446205294 128428608326015622) (.w4 195697356663754070 97748471530591698 41734895204239050 140390216799690358)) (.seq (.w4 282255344633843746 295202931510679266 274094494393730723 215680370556739670) (.w4 241857672354136226 47648785965850498 150101116326972206 105205002838415742)))) (.seq (.seq (.seq (.w4 185143977835824802 61715589883039298 196545874823546582 61011567456360158) (.w4 185289276497401514 303645565811101858 240456289097553654 222824453000861186)) (.seq (.w4 107736370768451350 97748471404758746 41734895204239050 140390216799690358) (.w4 282255344633843746 59784297864304354 146861873430333753 123216042576252426))) (.seq (.seq (.w4 129834286565235026 57781042330177378 233136178522563362 143486196672565422) (.w4 50461070421328622 9930967263281514 74524728606916686 204000512059443262)) (.seq (.w4 291265021989820058 150381465936790894 274373383750487518 120123365599679634) (.seq (.w4 83811053421268402 128851400496187082 14957123871247842 113403043039352054) (.w4 236405000827902525 82544278647409125 6974324798330098 231165501776003362)))))) (.seq (.seq (.seq (.seq (.w4 131521448532709218 148412184854075966 113367910225740774 351845882725998) (.w4 190348752270066934 200768188457622298 185144450277643858 150238722782203458)) (.seq (.w4 124060905871284707 321098260067033587 9922076811661294 24955519981651142) (.w4 218923852595267222 13300777182995235 58231448126686806 75512334796523657))) (.seq (.seq (.w4 264802066226027234 141796852894073794 93557635651147490 188658605301891489) (.w4 124911309165363562 33428007628343435 316452080144812170 185144042313947978)) (.seq (.w4 131523767790016002 274371652822835698 2748815707411602 76954511866921242) (.w4 44268732619620769 76922101914862002 185003304767398822 128427392933500046)))) (.seq (.seq (.seq (.w4 61574534582438126 76211211869685910 125051488311641834 138556360220937830) (.w4 206820029248512086 249150339085440146 51440499034883586 90852837065949562)) (.seq (.w4 245802402378354186 185144042313949798 61716135395005954 138556141227804374) (.w4 185287215004983382 143454187432251514 219911544820276582 293085821659316866))) (.seq (.seq (.w4 126594433918245706 2744683858174886 74524728694738738 291265563090290750) (.w4 150102963184409058 106190199616769422 274371609873026666 206114486380860562)) (.seq (.w4 72130709533303222 61153782379775706 240456310499641030 120791294203203150) (.seq (.w4 148410892063411490 310259656434847922 15411525941529750 244114982537461770) (.w4 140391780165555822 123395512245622498 14708895083200957 138559959272855974))))))) (.seq (.seq (.seq (.seq (.seq (.w4 131522255986297834 127019395308920826 35399294572236694 233173123952346478) (.w4 5568075114676397 39477675087307242 185289276630961606 12743531168569771)) (.seq (.w4 294071447922475014 127860091931918754 100699938613432162 261845956328492698) (.w4 35402592990859438 185145811782275250 291262225878552130 196545904807054770))) (.seq (.seq (.w4 97748471530722746 238907936001427146 121817304921083362 41734895204763354) (.w4 140394911161720438 282253605061859062 120795065291970274 285349121101729058)) (.seq (.w4 24982268012468310 2463075703128066 127158384739943154 129692806112152554) (.w4 109567899494717922 196689648726117858 196827349799867858 107738264721233630)))) (.seq (.seq (.seq (.w4 61574513081255626 198232671545005738 274373383800690422 282253317266019474) (.w4 303648469270204450 90989305302779043 224273354691383374 263535450335683022)) (.seq (.w4 113930628452522170 25263034197805566 124627574996010606 309983743408670426) (.w4 44969555406166178 318140985855902906 199784314518446690 150386924840228462))) (.seq (.seq (.w4 150241553221620874 234682989782014951 64389786861904882 277886662664982370) (.w4 73537792379001478 43848817943290319 138560436303102514 299843274142451486)) (.seq (.w4 67915130415679306 206679304720942810 185289276630833798 41737278985015458) (.seq (.w4 35400054702673514 284083209463734710 304528078572425250 229333985796753649) (.w4 323804948226843634 39619344592208941 323770820371743942 125749549466980334)))))) (.seq (.seq (.seq (.seq (.w4 23996895000462946 297739246914050062 304491528327600082 49329930663038490) (.w4 150104200256622714 206680292450438562 185289276497401582 150386925090053974)) (.seq (.w4 140391294836219786 149819632756002990 145317617978381910 214528410085037794) (.w4 71285502849784182 80438765494540002 198658155673520170 271275410919465362))) (.seq (.seq (.w4 11755808971097286 125749746929700798 124068576692342766 149820710934221966) (.w4 35400063292608406 61715843352961462 282255340094953634 238909224627148514)) (.seq (.w4 42996339980280595 63967144944144366 131521186749548410 221874533798585106) (.seq (.w4 145318747626346222 47220496136216406 240456288974606498 86204277938365203) (.w4 9220760188552922 11330976327081778 57355008380046858 43003581379446358))))) (.seq (.seq (.seq (.w4 247066458380633534 143482339732694002 40747340450562058 198797773439959722) (.w4 127585081149169758 9501535252321722 148416973905002498 251288226465914670)) (.seq (.w4 274375024448181998 129831606728463506 201894066888447570 35399225820121898) (.w4 150386924942598582 149820706556026762 149959532751556502 138528542875522786))) (.seq (.seq (.w4 126455418626704582 125468074445310174 355681296516718 225534279940640890) (.w4 47218932990805126 198939889682548442 229194893231855118 292249063494981290)) (.seq (.w4 122516572925789166 238908198077276042 185289276630963338 145320070414536866) (.seq (.w4 41737931913238242 251328131148484202 100699676580059641 239327932428390042) (.w4 127022161006237926 182894656228102178 283612758 0))))))))
def a10 : List (Nat × Nat) := [(354,21270224078384201519420954177702076430),(875,948667407074335467725115334516832155893321957716060467516725278163498780992937996),(805,86441553689108172293455886),(1679,21269960407059958510615247979066564615),(2172,1806534604596635109644512140195961795281797126),(2248,3529456217841402491320913642250251),(413,23020390420332549875989102704961544036840380801036),(1642,6681658907336879099625434879187337800419141183168900047213790703562874886),(296,39050636423480296280367958355666862144),(2300,4645228938449499447120792749580427),(83,745937832408537744716699888865855373811851),(1785,23477879161164779227675146530232603643463890108423),(2163,529683070827898502368987592482118658356527257443663638206229823798475387963202928511788630023)]
noncomputable def s11 := ReplayFast.carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s10,ReplayFast.get4 s10 0) p10).1 a10 = true := by
  simp only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : ReplayFast.Good4 f s10) : ReplayFast.Good4 f s11 := ReplayFast.splice4 h ok10

def p11 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 304524672659431885 125756107820308709 33288794976880422 145320749168659978) (.w4 21463237962563590 185145974916579338 150238722853900182 24847009934972642)) (.seq (.w4 33426190919735954 138565817774704214 201189821049283022 352498726930030) (.w4 140391294841193726 150238568091293294 221002334552790754 100699676580056530))) (.seq (.seq (.w4 206820029240246738 91275422013820378 238061840387475630 127016603320130162) (.w4 28218232841279202 33988771358122290 185285282142159590 22870239196157066)) (.seq (.w4 150238722707619850 51444032744820578 234683620945233486 28221699746367262) (.w4 300689872519761562 57914844405498242 47641012050657758 34837057550487726)))) (.seq (.seq (.seq (.w4 234654218780217378 82124157786458658 63967243814899190 57072910774733087) (.w4 188662436471441182 138556368909566754 131522255978301726 34837057705155134)) (.seq (.w4 150238722705400270 150381736600473770 67908352893461106 57914247424837870) (.w4 353727121260982 127579905642797006 124910617848780066 185147456830904046))) (.seq (.seq (.w4 140390216799690358 240456288970022742 200765989285077430 128851336202884174) (.w4 122094359541292006 317293464353447594 53979988842027563 206112227170126370)) (.seq (.w4 80433439765108466 219348271637563434 40604133614748678 35676959741117478) (.seq (.w4 240872213491024598 201189820933019922 125755827667179114 198373383526228062) (.w4 90988669666138274 206679304724615290 274373383750490758 282253317266019474)))))) (.seq (.seq (.seq (.seq (.w4 40644239875839594 324050513035201389 198372507148163598 90988669666138274) (.w4 148410892031560226 40603845607231666 238908193834993446 40644239875841878)) (.seq (.w4 293511861046155789 70375389726310 150244684127339934 122234234802344106) (.w4 125758697708784558 67912901267886014 238908193760938222 185289276630963338))) (.seq (.seq (.w4 129838946695450786 100702051825555050 67316932808871578 44125040273465726) (.w4 201891803559434506 44403147936172846 231409375129042954 242985148530755462)) (.seq (.w4 78181863207016506 34837117678718354 494133893596142 104922815054939274) (.seq (.w4 302376377281220138 131522255978301214 143483108605369906 315886776568453674) (.w4 206679313296597430 140394258326690438 206114623861494922 182892328263948978))))) (.seq (.seq (.seq (.w4 315928145769731690 125752774893832413 225820182773567610 143488009164754978) (.w4 235701356311544530 141796290200282081 207801317591422674 89018679961651498)) (.seq (.w4 150099252288489486 122234122918234658 35118592655429730 235668787607045086) (.w4 206823005646293898 198654166893923946 143486303977281046 494134063863522))) (.seq (.seq (.w4 201891820705088650 150238580984945195 125469908380486182 226095507472977398) (.w4 140390079398484234 143488009206437002 57914724146676434 146831285703344138)) (.seq (.w4 197392825267587370 123782798093255110 81004288154470130 150101116434845630) (.seq (.w4 147566986833366310 34833600102338682 100704572901098478 235669152910216858) (.w4 102248111015396774 103233359396669590 80433718799305718 48626234731988106))))))) (.seq (.seq (.seq (.seq (.seq (.w4 291539590528173802 198657035977171242 104921676673910502 204146721395904042) (.w4 201895596004024094 185006719342677530 149820710934221966 206114486512979862)) (.seq (.w4 129831606748388018 16399703667022823 203724311463267830 2885717912653386) (.w4 145316045932400622 15278961756013014 185149230460109826 53523950260785046))) (.seq (.seq (.w4 53525071264552610 306321347745744142 72657118907015954 92542790659803122) (.w4 124490827560325198 103937905997057574 274373383696485850 195704366275694626)) (.seq (.w4 198938506616441766 82405276308408362 61153559041476314 185285587271747270) (.w4 150101107712268022 293085821697459474 127585871337688982 48070019390545663)))) (.seq (.seq (.seq (.w4 2750031070692294 30899482096796870 124064577808958902 229334174882925078) (.w4 219206942549806574 185285587216963230 150384077428953250 66323373670990538)) (.seq (.w4 249220255719691918 229473305890328697 279157036785015722 57491730030724762) (.w4 17522506668246518 293094884028514310 274373383750487578 127585527679098966))) (.seq (.seq (.w4 80432748275375902 204141605965072198 206818311303401738 150379086631739222) (.w4 240456288970023350 47219083313454847 122516572925796094 127020159792909730)) (.seq (.w4 127582495432183842 185288572226838302 240456289097552034 83078822681975430) (.seq (.w4 53135907426994074 150103435533159966 203020031146659918 306319732695695854) (.w4 309561470834383142 26106892155036250 128849132813616466 72007321191042)))))) (.seq (.seq (.seq (.seq (.w4 297026475639775370 306918923596141710 125753474973501661 272125591085843010) (.w4 150379086537498618 143487519538483234 16262453687386607 299701686215713266)) (.seq (.w4 274373383693469490 282253317266019474 72552960671648327 258644126829576486) (.w4 148409865546565645 234263749166171102 125756838051783170 150238722751929182))) (.seq (.seq (.w4 17384810104688810 124766955546152942 145320070539316702 195701132025466474) (.w4 50460460696802830 36099632040050690 185144059595915270 306917849895866262)) (.seq (.w4 309556690628841649 129831795468476810 71908510993998 219876589168173194) (.seq (.w4 62562398579000518 141796878631248866 26396287171366554 125468091538017782) (.w4 272122146595218210 150379086537497514 198938502271934070 61152798832264922))))) (.seq (.seq (.seq (.w4 62137501702883014 293085821659322026 297026475649991090 9922076853212302) (.w4 140390328567533410 143490483074700434 14707306031251951 125758809296144222)) (.seq (.w4 201756846923384038 124914333000211194 50460044042768418 36099632040050690) (.w4 185149230460110058 9922076853211030 86209692826837430 271275367969786154))) (.seq (.seq (.w4 136868919174956630 222577710090878986 57495076061910306 211572509442050) (.w4 185003712845390074 126316467931514054 1337016878405743 291538426708427910)) (.seq (.w4 185005585482587642 34839243687499855 92535970325403726 150245929665236634) (.seq (.w4 129693325812240554 2744684106416622 71908775759714 145319829883920522) (.w4 285843894 0 0 0))))))))
def a11 : List (Nat × Nat) := [(2163,6557300545958460204451330487191224631475009949244501421053350207750531437545027387399),(237,2452286220919579622489442146581087438797001239960228069384),(2136,64658517273538675650510162678917203022524597838253403429196473576521922772468799902064648),(200,265665558482388761426087340344805116100743164701564954),(583,2648472598779271426414715697620067903925681316919300415504),(646,745937832408537744716589158860717502324780),(1604,1434501141227067844113090842398644157245771323021459570695),(288,6460792914261087565265533034993442110200075140951707721907207798725533703),(409,345307689687435933111023378654685715534262404213210320959738998861909611603695220636893970439),(1606,6496427218051181625414617631969559582379109845215030542847880105597460649150676844551),(1785,2865952046040622464315813785428775826742575111),(2244,113648177205362982902358104),(323,1267265601221431073554632471637088773097527399478192287897335047143430),(1807,4237549975080521544738618312863598341502771211),(193,35546395784429500355357180275311859975879560809236551806157370373863102942007766085014617255103782918),(1770,243968286903229730762178886903184557993781090259681286),(1983,2865952046040622464315813785428784624446275648),(2199,58128413288739501446917188354518896301510463805703362592870977924380722716701),(123,57450054457289416362743837334067499679775783097213540414216775778263978205190),(1555,2255936711707560046729191530187665224721101000175154987019),(2180,27622230492505311760447940051881594368595991661878752189317706793555813436898288667619171158024095472950355397410938455781552779328066101267981697859588)]
noncomputable def s12 := ReplayFast.carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s11,ReplayFast.get4 s11 0) p11).1 a11 = true := by
  simp only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : ReplayFast.Good4 f s11) : ReplayFast.Good4 f s12 := ReplayFast.splice4 h ok11

def p12 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 140394533190181393 198800255826988586 80432748275374450 61715800368285738) (.w4 102248343015196374 62278664378844874 251291469310396134 282255344490583186)) (.seq (.w4 306921797022455522 320672718777293645 125189069174935486 23999755637951990) (.w4 35403877407333962 303649504337661466 198513429342131642 61716676654732822))) (.seq (.seq (.w4 61153559056156374 291256861554181830 103939069896757142 149820710821633822) (.w4 238909224626757462 242990185620276386 2892074210887066 283837979787068134)) (.seq (.w4 304070849162969553 15693336024122466 16538194628122946 227086364879946454) (.w4 64813626047042702 92538736171621214 127024849896935406 240456288965431330)))) (.seq (.seq (.seq (.w4 92573890626785546 50595872466862585 238479680477397706 125609005076251582) (.w4 45395464857425038 26533343781127022 69463096708105314 72552393658140874)) (.seq (.w4 238484052822264290 51443350971156830 146862839945438230 102811254435419938) (.w4 147565440641736338 126594433812729978 122094351870790214 103944421373447570))) (.seq (.seq (.w4 129839599655259610 280281910076577210 238908881022686730 90003867998553250) (.w4 121810707891817462 102248145432020698 128851400496187082 279154240569677066)) (.seq (.w4 153483119772107338 185287215004982246 206114486512980130 81004287165831858) (.seq (.w4 242987652496688882 122232203140997514 150382183285853790 34833015861740830) (.w4 46656193250264046 774058395244726 2181476180886942 9930954379558918)))))) (.seq (.seq (.seq (.seq (.w4 203164350652940366 46936581854664342 306883876566533478 62278698752745214) (.w4 127580395120297674 291264785768847730 127019395258192138 274373379505723126)) (.seq (.w4 282253317266019474 303648469270204450 243940921550636194 51441302366917810) (.w4 299704658605056222 185284710977439802 201047318333559946 6126665809073738))) (.seq (.seq (.w4 204113062682230994 198371373254909746 83529561308203350 141801001785034442) (.w4 82546713800542610 37651781416846438 11330946262173150 59609866188423498)) (.seq (.w4 355681452753334 143483112981332650 126453670793388274 57078807683075666) (.w4 138557369650972254 37789233300184830 280841660298756366 298442775485941114)))) (.seq (.seq (.seq (.w4 150101116241516770 284082367718297778 206679313222537382 274373383750490758) (.w4 282253317266019474 303648469270204450 106612463628518562 201190366562032614)) (.seq (.w4 83220148730140266 146862088123386390 6971034854034830 34833600102337994) (.w4 42714139397654862 136869073694433906 15411525941530466 72634408831802))) (.seq (.seq (.w4 44688166382534666 198797773356991742 244114982715725214 185289276630963758) (.w4 201047318314946454 202034825834993226 51159436380505139 39477675131601050)) (.seq (.w4 257022004658905414 112526393161485050 80433340815837978 65655994900875494) (.seq (.w4 90852356085188782 61715843428158591 127580412427313246 112528175557581170) (.w4 318559517629941858 26388281347739582 35405230317175526 185145811858559154))))))) (.seq (.seq (.seq (.seq (.seq (.w4 46939884597089866 48634506843590450 140391299214415442 206119318223656534) (.w4 146862341725660027 318566720159813566 64108311927653786 6966880635031534)) (.seq (.w4 229903451245977710 43000948557809918 143483825808674658 18647740847397255) (.w4 242984658801460658 255934529575030718 23574119932959110 36521689664259358))) (.seq (.seq (.w4 40463439071486046 80434891467063298 136871139656144010 138565761902643374) (.w4 143483825923233362 46936117862671162 242178605267092838 63405393263920917)) (.seq (.w4 221875667673490426 65655994900874970 238908193834993838 200763459515520078) (.w4 48629030918230138 140391299214415442 317297046403620694 242180323206566062)))) (.seq (.seq (.seq (.w4 146862341577050429 35117793659785314 83809176673657694 61715254844786926) (.w4 198657031640129630 229194893231851206 143489259130525354 122094351870796602)) (.seq (.w4 318000884279479698 74241299421663026 37789499578319002 200768166982656290) (.w4 206679313296594514 185289276630833798 145320070414536866 41737931913238242))) (.seq (.seq (.w4 106189679928348266 79836595015060438 148412060215216674 125750610262164050) (.w4 203724204019620142 150238349286774374 122797197499109546 129834767701188490)) (.seq (.w4 53692195953907214 25122107948335106 297026475671749634 149820702219506830) (.seq (.w4 14708521583414691 129693321444659374 309558898144516454 74243253505294618) (.w4 44265687731474074 70375233618354 127019395297124602 145319829938050186)))))) (.seq (.seq (.seq (.seq (.w4 106190251163460022 229195284287790054 41735956265373226 61574534559631598) (.w4 185284157000455850 206118665445904546 47225958320937650 122516572925789702)) (.seq (.w4 185285187789332362 35537780516163178 2463075744022722 128854316758926066) (.w4 222576344290594203 138556141046931610 48626234712459326 189503657558613898))) (.seq (.seq (.w4 291264785697541066 251290601636172042 206817615462469226 185289276630833798) (.w4 145320070414536866 41737931913238242 24137559577238503 113508622031719542)) (.seq (.w4 145316033108188982 106649894332471010 273108365471977453 113373339063094166) (.w4 201894054003805722 217173058853658 352356983833850 140391294841193726)))) (.seq (.seq (.seq (.w4 82094433506891490 236372625433495370 304486619199381858 217267550097442) (.w4 44965638282609914 206114336098686242 241268532768609902 45395066294436330)) (.seq (.w4 231449940115525106 128705191402083694 201190366505537570 206114065404464718) (.w4 141794928931930819 24140316830800379 136870314974184130 145317768286896582))) (.seq (.seq (.w4 131522256104527442 13863923797563106 3449595532743850 91413377450574566) (.w4 119417457648930314 34837057520864618 246927877057351182 131522256016706530)) (.seq (.w4 138564357349900578 231589603915014606 42432750070863262 70946433599034) (.seq (.w4 120121518707901686 121810810968280054 61434278117443326 150381216915724238) (.w4 61716865519133298 199783167703718050 201185513254230662 9293491018726))))))))
def a12 : List (Nat × Nat) := [(2016,784728270287230327405650597144927309138110427366571491339),(1694,39355801017729019491593965405557999573592639205721294746425788351662589566982),(1983,25913420887565036005815232606831869510104259999771235671605255),(1785,42706013411888814930853427771437809728),(757,371178852501669200124998922598569727620616612124811278),(176,856032834261327095135494085092125306734845238104308151365562575985404414764572676),(1662,317313017104283238301804289409110238089387798742695976),(1682,1165171516920353611080707204327434088104674780892193523773084937585340336110799824852617155100266553279910256970020478980),(2163,161315303973800099239728068048924040569672996328829618281470174464877256823590234488071778707955996666263772340477956)]
noncomputable def s13 := ReplayFast.carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s12,ReplayFast.get4 s12 0) p12).1 a12 = true := by
  simp only [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : ReplayFast.Good4 f s12) : ReplayFast.Good4 f s13 := ReplayFast.splice4 h ok12

def p13 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 244117787281793485 25266813727867490 185145974916579338 182894531674050722) (.w4 304528078572429750 83248996848436001 124201046211234090 136876929123811618)) (.seq (.w4 147565522205216610 34833600084775034 304489372240779838 198797863619466834) (.w4 15412118627096086 196261513502460238 61716865519130014 206539713901041826))) (.seq (.seq (.w4 190348825242960590 206678651901777454 251292925302342818 140390216799690358) (.w4 240456288970022742 85360148493083062 92683674225806710 125471849804270106)) (.seq (.w4 224268965121035850 39477675285873326 124907980542643654 140390216799690358) (.w4 200768162782449698 118996417653315158 62986797112429958 238905780070713042)))) (.seq (.seq (.seq (.w4 128853784338700014 240456288974736302 206112828526336459 255121983185390155) (.w4 65656543444836678 92678498793229102 198658053689512058 196261513502464438)) (.seq (.w4 82403871828678046 61716865519128142 206538571439741090 185289276645907078) (.w4 145320070414536866 232331675518441186 222441280452763905 47921911504640322))) (.seq (.seq (.w4 55665535757783022 60731827578539330 246924986444484730 100700935045585482) (.w4 138564357319626394 198797764836268490 45106380231612854 16818325291599266)) (.seq (.w4 18929726963910202 120121518674608130 76071127252798454 105207815985498266) (.seq (.w4 113930250550317234 206536157755934426 41734972679329326 185289276692567638) (.w4 15411410184773462 44965638290477090 140390216799556898 206119318258652782)))))) (.seq (.seq (.seq (.seq (.w4 305163352645507762 253364522337895154 259170865878080362 6970987548838206) (.w4 138560234438200778 60872036831922246 34833600100503650 105210564823813270)) (.seq (.w4 83812428042277042 25263034199248038 73454735655350 44690142091345930) (.w4 198797773356991742 199784314518443422 185147456830904046 140390216799690358))) (.seq (.seq (.w4 240456288970022742 201051170818564534 201894066871801418 61716675651147374) (.w4 198376037615737366 60911438985238242 291540535588098169 225541525413102014)) (.seq (.w4 125752873697607698 106617226732045014 185145811784240294 140390216799690358) (.w4 201894066836807510 198657023004576554 259209559437151706 125750837884816525)))) (.seq (.seq (.seq (.w4 291540973660736506 221876543877745546 206541530794755802 282253467672844018) (.w4 149820706556022678 198657023148496490 206114628077684418 259210607168920550)) (.seq (.w4 214416580820673529 113508256896846706 150382535448661110 303649040341861342) (.w4 145318747626346222 60875026244902742 251293075577703210 222267588965106850))) (.seq (.seq (.w4 206822292755647370 150381431649766259 301531952423701670 238908193834997922) (.w4 198657023127785634 206114628077684418 25406597818386975 40887532460115682)) (.seq (.w4 104922969673763810 103098119487426090 185289276630833798 145320070414536866) (.seq (.w4 304491717374714294 206114628077684418 259210607168920550 113505864647381169) (.w4 61717226303202086 206679304720949626 149820710934223494 198657023127785366))))))) (.seq (.seq (.seq (.seq (.seq (.w4 299705057833977538 112242735142639330 51445434153770778 148416582930209142) (.w4 10066529545687214 12174155858381702 107879144048888802 80299518226270378)) (.seq (.w4 75929749811824354 61153911278079146 233275838088810430 316029867679351530) (.w4 185285338196023030 198657023046259850 149958862653429270 303641622939245542))) (.seq (.seq (.w4 149819285028667482 240453200872019682 5985181069515239 225250528527456742) (.w4 6546060599689426 40462042934870018 127587430256936070 299700973229377942)) (.seq (.w4 149820710934221962 303645565943222166 201894054050596002 206117961007698086) (.w4 64110303832677042 299841951295668786 128707858477417454 61152523990146186)))) (.seq (.seq (.seq (.w4 106612141490899670 291538954816520914 91131417195645690 185289276630828874) (.w4 145320070414536866 304491717374714294 206114628077684418 124067433975716838)) (.seq (.w4 35402360174124230 283660245604962482 280284938170863146 206823005669760198) (.w4 140394258326690438 206114623861494922 201895595748694706 148411295798172871))) (.seq (.seq (.w4 126594450992337074 291539590681267590 127581735149573914 40611319008004978) (.w4 26537664767659874 238908198055911750 185289276630963338 48630963620220822)) (.seq (.w4 206114623732781090 119558379812850207 127582482513729698 317301783845736622) (.seq (.w4 238908193834992770 149816488771133270 91412641930647266 246928302159236378) (.w4 148410947933380978 225817202084746482 140394258413855626 46937436450133130)))))) (.seq (.seq (.seq (.seq (.w4 22140654250430626 226657830223020674 91413377430258226 129552459472375306) (.w4 148410892058434410 317293747713806514 290976640629672950 206679304632604834)) (.seq (.w4 274373383750490758 201896540733379730 138561999512601910 60875026245158018) (.w4 60592072836355810 141796187196168954 231449222823611214 62982094165973130))) (.seq (.seq (.w4 71708136374601426 50878360862003322 40888619086841630 104922815054946602) (.w4 40606994081320490 282256323796207434 200767677340651414 48628734457353294)) (.seq (.w4 206114623732781090 60875030539996614 304493465323899694 240451272546918838) (.w4 226096615477380227 298716751451071602 353198797426722 185005589845181574)))) (.seq (.seq (.seq (.w4 62565228967008539 150103367021823674 147566943877273390 35396550055759214) (.w4 210474466676641294 121811416605196302 143484324015311862 61156458183722122)) (.seq (.w4 138564954588776154 104921676673915054 280284938005712426 194716377671206018) (.w4 46938733451609794 206536140610798950 274373379505723126 282253317266019474))) (.seq (.seq (.w4 303648469270204450 304491717421368482 49336523544763591 253821892192439378) (.w4 296185946319558438 278594237050585110 25966867627704322 316592439924035062)) (.seq (.w4 149820710934221962 100563096747708310 61716865547313478 206118665445775522) (.seq (.w4 107284897768609518 112246009105029342 35118592654642094 206116354678785006) (.w4 15411198670244650 278591101711482890 316596726145949790 7747142622362))))))))
def a13 : List (Nat × Nat) := [(658,50059040547559352050499010745216628573368656330796),(1812,82212268905037104341458951),(666,45197889963480334086160779770566385671),(2163,306288029437390628472290256977794926379015),(432,42540042513533230090065649777947967584),(732,348489357620554463435600540179409476403338),(1606,53217168525193006251349174284706955193294108495828636294762951828883579116596992887865351),(1841,306288029437390628473987393461373224091655),(1830,25613517825031838420736773255583709402432736846779005809319967),(1803,6178836268520505880486982044192933905341467694767204696788437125307962495048371523950428516910612914445830677872609792347052050758090759)]
noncomputable def s14 := ReplayFast.carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s13,ReplayFast.get4 s13 0) p13).1 a13 = true := by
  simp only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : ReplayFast.Good4 f s13) : ReplayFast.Good4 f s14 := ReplayFast.splice4 h ok13

def p14 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 61435201578015789 124911292130985690 185006719342548718 140390216799690358) (.w4 299706642770501462 223989830061102818 129276804160752634 114076773127882466)) (.seq (.w4 125752396851776674 316032088338269310 104922814983250014 136874953581334058) (.w4 73115390864859462 206679313296592346 149820702351628934 149958862713198186))) (.seq (.seq (.w4 125757446895933154 238911655681134130 107283269926067830 148410892205103978) (.w4 126594450992337074 299702768588625474 125049542773116382 75227475452431146)) (.seq (.w4 206679772723219846 238908189539639126 214555076338550875 127860482968715278) (.w4 274371545630310826 145315741096285330 113930284760763178 282255340262721242)))) (.seq (.seq (.seq (.w4 15031017781270242 148410913679940457 35396541565702322 282256323795947022) (.w4 219066779636176610 320107874797294838 102388818507930778 61715263497375110)) (.seq (.w4 206679304720947150 149820702351628934 125051419721668178 253824288783797034) (.w4 41736334245043398 240456289117474850 51443106219067483 257060447857481754))) (.seq (.seq (.w4 10067259674006886 69735788416147554 150245843917934090 251150426821301426) (.w4 125749738291403542 3173467699087322 124913667118012410 185289276630832886)) (.seq (.w4 145320070414536866 100560751695307190 98871287659695970 198938506616445618) (.seq (.w4 191056992370329683 247065393110384958 128707858477417454 39621780124408970) (.w4 74946498632288074 76353139107499274 61997313969555626 114069609156118218)))))) (.seq (.seq (.seq (.seq (.w4 106612120016850078 15412522366075090 6545068485706874 40462042934870018) (.w4 214563198060528774 195699371043654394 127023329343244378 274373379505723122)) (.seq (.w4 282253317266019474 251288059199033378 201894066888447570 100564844728623566) (.w4 253862582764507302 247206478597527817 283665304861872306 204145699130246854))) (.seq (.seq (.w4 149958862833131294 145318747626480054 185145811796696918 41736003440939170) (.w4 305021068873374694 41869697058409930 774071284730402 6825968039429926)) (.seq (.w4 317862208110268398 136868412188598818 73115390864859462 200768162639187418) (.w4 48628618493236822 64112923590365218 241444354768179182 214563180852090098)))) (.seq (.seq (.seq (.w4 124914289937553490 107737002097841290 148414972384315098 274373868954788686) (.w4 282253317266019474 633796799075926 24423711657106546 201188051405840754)) (.seq (.w4 88315360867616102 246931656515325294 234682233671325914 143483825808677238) (.w4 147566329782146806 101121751686646702 238908176725644746 301220409399383790))) (.seq (.seq (.w4 290975068773352166 150381216999741394 307444906668262374 148410754589202566) (.w4 138564357606280858 69034059547740218 80433718815821190 221879193832326866)) (.seq (.w4 206536140485762846 185006719342548726 140390216799690358 251288059199037270) (.seq (.w4 125051419721668178 304493302075563206 85540546691534882 74142618148739065) (.w4 234681701123426533 64108114304501514 147530459188627274 226097315548694826))))))) (.seq (.seq (.seq (.seq (.seq (.w4 61155023642888526 61574513267771098 146862341572990634 318000145253994618) (.w4 74524728606925662 70568529168446 40885475303948302 298721381565666838)) (.seq (.w4 127581735292051550 253821544239666618 201897219448835554 201049629056767574) (.w4 238908193835257370 149820710934221962 206114486512979862 251288059199036082))) (.seq (.seq (.w4 279435316340761039 12741069887052450 72844798525650 316879962218369006) (.w4 140389456697033162 2748218748507282 81174574813483170 272820362110640369)) (.seq (.w4 81142190884454958 222298760636731566 185289276630829938 128708326619549858) (.w4 125757499370577738 61574534604721294 229197057931679246 283660996985690758)))) (.seq (.seq (.seq (.w4 282255344541175974 15237310428811298 184161796280354410 219205065807430218) (.w4 230357734267358686 15693336082194881 25543860579541242 81138978329789130)) (.seq (.w4 150381934172373998 100565592198941838 185145811784241318 140394533204598390) (.w4 198518780850277930 113934287744079374 153480460958893786 282255344490583186))) (.seq (.seq (.w4 118435124559976162 127582336397282154 234263749166139651 239926045261373654) (.w4 34836215707668601 150380482579729934 236512456729762814 5566352792686386)) (.seq (.w4 50454855602734082 70375187742894 185003712945922298 145312266447033486) (.seq (.w4 118433732852023366 308149320064763890 1197391830261390 250029294220804166) (.w4 127159393971672858 274371609852709770 229195284287787042 238910440008257066)))))) (.seq (.seq (.seq (.seq (.w4 61717106034150390 185285587271747286 206118665445904546 6227671580347982) (.w4 16123348307345414 185008574612701938 2752994752405110 219906184657674343)) (.seq (.w4 233982995858001390 249179560710968934 153478665904659106 2750452144215186) (.w4 293085821659316506 212207915041202 185003712845390074 242987599939211246))) (.seq (.seq (.w4 150103366829672122 128710804792221146 150382509693406574 201751052913411046) (.w4 22589906908155886 206536140642385922 140394533204598390 121810368568170210)) (.seq (.w4 102248145432020698 62278664378844874 185285587271747302 141763993099638518) (.seq (.w4 268880820544543482 143484976981545130 150387225582439786 269583348301762062) (.w4 59461591184901982 211151343912350 293648810445051534 36803482462920918))))) (.seq (.seq (.seq (.w4 47648545610863882 127725290175795374 127019395231189982 229195434595914890) (.w4 280281910076577210 121811584032250502 149962023750010586 1200497055563854)) (.seq (.w4 153483119525174246 185287215004983758 240456289097552034 20627384811626934) (.w4 16124112742326502 127159394057257714 138556141046927534 291260666960609314))) (.seq (.seq (.w4 280282601640103830 282253605061857546 304490132566906594 303648469117115366) (.w4 46093247610912803 48626234633422222 37930078156948042 211129897918602)) (.seq (.w4 6122271875858434 26529092012015774 73115391074960482 125049190618566106) (.seq (.w4 39477675360946207 253371810881151302 126456148729335342 147566870999928174) (.w4 148447395002650802 0 0 0))))))))
def a14 : List (Nat × Nat) := [(2140,1434546038922797810644964592173929337142079580750909390855),(555,38053593739610419255225128954834026506),(2163,37388675468431473202183863760815915015),(1636,15166544494905639779199190970710407177103500845121943418003462),(1065,191583319578797694283686293766338356576696638411890694),(1704,134123788652776098079001610784307394334349503532372223101310689286),(8,37388675468431473202391039240890286144),(519,96273316637080286145483666155388960868960101551524586738776391691),(2129,203553200397462716643570517843724598782802576221118478),(1054,11321945355870196040911955130963182582425198069960374725612380388012788660555562414773940996052030222350579708411170022178828)]
noncomputable def s15 := ReplayFast.carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s14,ReplayFast.get4 s14 0) p14).1 a14 = true := by
  simp only [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : ReplayFast.Good4 f s14) : ReplayFast.Good4 f s15 := ReplayFast.splice4 h ok14

def p15 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 216950701655527545 153481552088996902 2748098499384466 235392500917928298) (.w4 228778229940814850 138556360095242422 297026475639770590 185003712845385258)) (.seq (.w4 210867126470250658 26395801833899882 309415747087568374 15270784345512294) (.w4 185144042416046086 198938502321474470 61715800342862194 61011567437350614))) (.seq (.seq (.w4 204141623145465974 6131226945719086 184999731514507266 127580764558659038) (.w4 153483119708806942 304490132460869366 185289276497402854 149819340866920278)) (.seq (.w4 1203606794604578 222576344290599239 189503657558614170 138556141046931782) (.w4 149955830466283550 153483119747337770 274369007240552910 282253317299049610)))) (.seq (.seq (.seq (.w4 303644943045431458 240456310501477914 125758318673238662 147008473601483210) (.w4 265081458139793706 62278226319316650 93100097031177954 240312025315870738)) (.seq (.w4 25263034197806958 124623357338125934 357850415698054 44972708070761066) (.w4 190351346429265082 238907936064215834 292242474879751790 183033697246057610))) (.seq (.seq (.w4 267616819196039398 142921640420641066 59609660112833110 124623056760407662) (.w4 308857877903118470 185008347130828066 138979569148957838 35396816322503562)) (.seq (.w4 11755970891059430 216666095732064850 49337060549791878 90005255443515878) (.seq (.w4 221882419352768366 206676895078489886 201894066888579718 292242474879751790) (.w4 183033697246057610 206818379919069414 198343285359974114 61716706712691698)))))) (.seq (.seq (.seq (.seq (.w4 238908193834991950 61715843291974147 229192879019857430 198342396302005930) (.w4 61435223014186802 246791168118032074 147004243004819754 138979582116038238)) (.seq (.w4 147847572885015042 58903030528936458 57915295493718610 148829904790291114) (.w4 280842901616140562 244118070623012158 185149084499779754 150522860555146378))) (.seq (.seq (.w4 123079578715492574 75087184625864102 206820029310111338 183035234894419698) (.w4 141619351629665878 21889229973036862 148834371483934134 90567376338096274)) (.seq (.w4 264659069615540802 61433805668551850 124767041259899898 125614206461875674) (.seq (.w4 100707364634790451 188379930748193578 240600024223649238 24146226801083614) (.w4 201049792213487070 185146331544360526 25264146553183002 352541673062582))))) (.seq (.seq (.seq (.w4 304385588813825278 91869159401790817 149256055662904489 149396737522601322) (.w4 225110035691277434 131381655870838978 101264344546349206 61433814258486286)) (.seq (.w4 206116354661092350 152175724043114226 268076021174049870 68056666893389957) (.w4 61996815744305190 107597102041204434 34839437075750338 206113928187806702))) (.seq (.seq (.w4 244114823697995374 49611259583862226 183037897593520138 119980947858099778) (.w4 100563388703771634 125609001078296214 108620154742970082 143343006711482929)) (.seq (.w4 100563388879014898 206539344598078926 211499310309906146 5005554722473005) (.seq (.w4 131951215849046166 232009063317966982 198236043247425262 119980947675778550) (.w4 63968446258023410 188382894258326318 43847069882715606 196405171627822558))))))) (.seq (.seq (.seq (.seq (.seq (.w4 206536157765375442 113370096554153698 72799780679915090 196825185132942706) (.w4 64395992110831058 193170739149212635 224548537543231526 24002319607202386)) (.seq (.w4 127018897018789314 201189825379243598 127585613567301230 198236043247425262) (.w4 149396054637710351 73397402823364742 34840708233365202 49619252613153774))) (.seq (.seq (.w4 15411916787090018 127579905652228106 206116354788237310 128429007756139142) (.w4 131667176835817931 127870073450857182 106753918516006898 73396676879521138)) (.seq (.w4 107597101997295330 206536157765377702 100562985113818850 126456436727254031) (.w4 127860603247985050 148556955340309470 495383855303642 291539581919365158)))) (.seq (.seq (.seq (.w4 276060468307106946 206116354677217730 200908900157954694 100560743103009870) (.w4 108588277313110454 183033022951790190 98027240595033103 104922969594072034)) (.seq (.w4 150521812651283898 304386052593885642 205976484849588413 61715254907439834) (.w4 235002711218259654 266460538948624841 88879557340110902 126594124659235474))) (.seq (.seq (.w4 134477434002939882 201189825379243598 194012539836501570 65516047529481614) (.w4 205972305710222502 282363359741941182 15418204863404726 44965638286934734)) (.seq (.w4 128427070727853346 88849313256903762 194153285923834382 33286093210029071) (.seq (.w4 108582827031724334 110412637812228690 239051186174498330 352829683600886) (.w4 61714760969686182 100560356462630178 134903168445651738 304351048600850166)))))) (.seq (.seq (.seq (.seq (.w4 183035415252504090 198235922915989102 218778528276062667 196827689111717842) (.w4 218813721063134670 81701039093910185 16261856647513846 206113863601300182)) (.seq (.w4 128564843501033206 39624262541446590 62702337137117462 138419123166450938) (.w4 125468809047376282 124907980534522742 200908900180626970 304350984181322830))) (.seq (.seq (.w4 100559957222164530 97604731734133874 61998344750304262 108017922926382074) (.w4 127585613583031374 238909224626755310 15416405189006690 353069957579834)) (.seq (.w4 128428543997576446 105204882578114471 3167085469404451 219906527137074870) (.seq (.w4 250304554472901022 10204453603969302 250341066010199230 138415416449243329) (.w4 250310838002454166 35396550126542374 202032540806221326 112106675935715786))))) (.seq (.seq (.seq (.w4 108017922949319374 127585613583031374 238909224626755310 13023867886966114) (.w4 44965638313148598 68930104250146814 218214684843508781 188382894181386058)) (.seq (.w4 138419535366262230 226377588198146458 127019395129743342 200908900180629218) (.w4 192605418427192398 21463237956272566 44965638313149558 11999033915154430))) (.seq (.seq (.w4 42714139104182470 139545628625407818 83676556549360930 35398414020972042) (.w4 110412474512903694 239046079392454178 206675104153411350 99018089518670282)) (.seq (.w4 108300475953646378 63124047087077970 107877176863689778 108017922949319374) (.seq (.w4 127585613583031374 238909224626755310 352241189983586 128428543997576446) (.w4 1959 0 0 0))))))))
def a15 : List (Nat × Nat) := [(1032,4564047298392513818625959931740224),(633,1489641555455137561407020781333245274769760421277507767475959184482311),(640,2609493476756224217713413039297426922172203147),(1883,329432215297269448031615539285102001471532),(524,192330786121729325941682823990394483662444899435012103),(652,124527218602579748422131851),(1904,79758243816680799767974723584193724488),(1372,15201076471428767932555),(758,124527218602572051840737419),(1669,958242970072068390379962237024),(771,8965444075287093207164303434121274),(2162,105324093999220614862883024649299188192585381627392373409641127943),(1554,11318111983862182503373183655149592),(840,84743477659568281518040379595502870654),(229,370269422255685704872768983802282724532231),(1778,830061931587544160726430921958744645681325892557581233041444885823831754754220039),(489,812265078040689414943749729011069382538828229895407803111908443545607)]
noncomputable def s16 := ReplayFast.carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s15,ReplayFast.get4 s15 0) p15).1 a15 = true := by
  simp only [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : ReplayFast.Good4 f s15) : ReplayFast.Good4 f s16 := ReplayFast.splice4 h ok15

def p16 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 20903509207879509 125749678198562582 127868626233532174 34841863703432342) (.w4 15411525967742886 185148959918850058 200908900179971610 128429123737162834)) (.seq (.w4 240454433477566922 49649042584576438 110409227513827521 81840904843103678) (.w4 282815816230963018 40322044217596562 21322423129146066 15270492080635918))) (.seq (.seq (.w4 182894497375522330 100560854774912082 65662573506038898 328270683481640606) (.w4 200908900002499734 107877176863688590 206536157765377102 198234630233724642)) (.seq (.w4 35399088382050747 112101942827486734 254949256601079178 206116354679708098) (.w4 15592726476167814 257444702411104021 19493153832502890 206817615360623582)))) (.seq (.seq (.seq (.w4 190778953461601870 128428526788482346 143628192659739846 206115929477939806) (.w4 312121872908196995 110413170402722798 125752964010025350 21326112739099362)) (.seq (.w4 61998344737722214 100560356608773114 304348737913163290 232015016081033266) (.w4 240456289027034666 49651198658157190 183035234968216437 256816382094022230))) (.seq (.seq (.w4 112382494429744521 268039191718464510 206113915052426206 100699676799833387) (.w4 127864653192957606 190638697176698006 288161379649913270 232007263669915502)) (.seq (.w4 238908176655126058 198234338140558930 145313709720669762 49651026962881202) (.seq (.w4 143631169066180373 206118781241593334 100560854814889042 35405495525280882) (.w4 301960817654566450 39767070104029002 354912512180662 304912362118512642)))))) (.seq (.seq (.seq (.seq (.w4 192600767017590966 183034685108063770 304348737914213994 303648469213579314) (.w4 290133701850989955 16118344674249698 200908900093600882 113930284745035514)) (.seq (.w4 205972305710222242 134448341084870078 35396541451930914 352314290015758) (.w4 190349336385621382 244112242410851042 134760262018208910 304346332734494142))) (.seq (.seq (.w4 206116101277424150 73822978238387958 304389269556367394 149395607767026145) (.w4 25263115864572910 217370423123705866 183035234940297058 144159000135931478)) (.seq (.w4 16256771317504866 212451667825198726 100563225450317342 254951949581747914) (.seq (.w4 127584836281111906 144476732103759767 775886964364878 24146140805797782) (.w4 282672836680032594 128707858531556674 101129757471344330 196264485747889682))))) (.seq (.seq (.seq (.w4 60872801343179018 127018652275645518 201189825396020962 90010890330507314) (.w4 118997023280794966 304348712162887386 240456301898962674 328805738693335686)) (.seq (.w4 93104611204204978 90569210256755166 309978860113563094 43847069986135362) (.w4 200912512264375910 61717020122486358 61435485040089250 152072922994120654))) (.seq (.seq (.w4 44965638290473398 101543998448672766 183035200493524426 127584411045008526) (.w4 63967192265559295 95922418838866734 89159962768511198 129696938011463814)) (.seq (.w4 67908799698376438 61433835775789566 198660836937504718 202034314749613586) (.seq (.w4 127585304267525462 238908189527054066 44965638281303778 89196220968935422) (.w4 143906892959390933 89165026473345618 206113928013352438 73537792426841678))))))) (.seq (.seq (.seq (.seq (.seq (.w4 73822879468692458 25269150233202006 97750979650191370 194716304565667530) (.w4 206678651849741870 206539555047806574 17104089963793962 125751572444027934)) (.seq (.w4 313917903476428746 152212135721896462 35396541358480506 44684154809290254) (.w4 200768317236781054 202034804360287310 221874533825710130 206538142016671274))) (.seq (.seq (.w4 148798282075150982 276204663277947418 127585304267527906 238908189527054066) (.w4 72978274245315047 314199086370462606 192605542986225886 90567513728159194)) (.seq (.w4 81979687983424227 127159394053721766 254246217933982686 96339150961181202) (.w4 90567419464845998 183035230512289506 97044663834580566 82405087313332266)))) (.seq (.seq (.seq (.w4 61435038462445274 105206922767570894 196261526388410678 240456301942084962) (.w4 64390289529932615 120827525494021386 126453649077767674 10626640325185098)) (.seq (.w4 148837931986131218 42574758866258758 323486983289637594 105207335077088058) (.w4 268039191779677642 634300112243174 25544431852126214 225960649656697546))) (.seq (.seq (.w4 73822398434449122 120121690506597574 61717106048830454 192605560092563618) (.w4 117028871819433710 240454433692261454 280988942214341046 206679291715193818)) (.seq (.w4 18966620751207046 100699625042020217 18933584087548642 89194455758867958) (.seq (.w4 100700174853671449 86626572138646494 90574153770797746 152212135721896878) (.w4 35396541358480834 254948681126448654 303645565749106402 61715903447501510)))))) (.seq (.seq (.seq (.seq (.w4 214415438357928098 206539555151875626 254987022414452466 126594450992602057) (.w4 25262776450220718 288168294588809226 185146305757648462 276207085634100171)) (.seq (.w4 117062299360363742 19773804000254005 117027480162075542 113508712210701258) (.w4 81841334302086670 100566137454005750 201894058303491610 303645565749106286))) (.seq (.seq (.w4 221874533841439430 192605560257187370 254953251086604014 90708912817740747) (.w4 100698164814842387 246924960653711538 105201377856786658 152212135820067186)) (.seq (.w4 35396541326105722 256781610035774718 182892242511798270 107738213278749778) (.seq (.w4 206676895244289754 185147456830772578 319939332837281646 253296188088321246) (.w4 143905531398004997 100699676557386114 15695689562787494 71148317900818))))) (.seq (.seq (.seq (.w4 206113928114804750 201893512837797458 131906609353266318 107034740490968622) (.w4 90709952187139390 198792099618820230 152214141431911950 67913674535148994)) (.seq (.w4 221874533835672918 206538142016671274 256817021985430150 100699676801568761) (.w4 16115174831489618 127025292119841914 201190370856998626 25262849631131246))) (.seq (.seq (.w4 183037897593520138 86630759773667699 147847379462588946 35116934801592454) (.w4 13022081028916190 199782806992655890 67908799699555410 102393293851921750)) (.seq (.w4 238905780070713042 185146043786663662 125755235954525374 304352599134772354) (.seq (.w4 303648469213579314 231448690387359279 225817640191725130 47499694765450170) (.w4 6579 0 0 0))))))))
def a16 : List (Nat × Nat) := [(151,2854823456664268004942502591147003860479000672),(2217,1336440135385643848262684837489843727915527778373325668359),(2162,21468314409831796708760682917835709701765678358535),(370,856074578743065626268110785239480626309376846434702811278460944875527),(2232,13032007041603995073468086580127168567201385116855223661119544351171633216),(134,745937832408537746530088618287799135871115),(633,3359409836276194160459074465473792896890808930620290768943),(1811,11300033770274429295099632248449740350465967159325279337701383),(1778,12103631544479118465470210983501528474942415792420347711971335),(644,153542988070080359041605819),(1799,314469112101815505581850730503),(1824,3885782479000944989656179711175092963424154551699148135137783106203908066542103027719),(1419,11300033770274429295075127764153366278746726597781935358337031),(1644,258717860358322380958120418042581579223883465944615190206144983907608013245253343802448566213247506694151)]
noncomputable def s17 := ReplayFast.carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s16,ReplayFast.get4 s16 0) p16).1 a16 = true := by
  simp only [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : ReplayFast.Good4 f s16) : ReplayFast.Good4 f s17 := ReplayFast.splice4 h ok16

def p17 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 200909054723824049 280954275449214034 148836957143501374 206535530714040850) (.w4 125754823730730722 246965174517828526 127159394074037925 200908891585321834)) (.seq (.w4 246965397800556138 90707955005988317 96057877868120482 246927786674947046) (.w4 214557511670765074 199784593763668198 138979573512605174 73823102859418570))) (.seq (.seq (.w4 80437185036881954 107738213153835718 102393293851921186 304348712155940562) (.w4 240456306206907014 59327505415247202 185703719447626742 128005128779013306)) (.seq (.w4 125751430668949006 150521812830979778 221874533841439582 206536140488250566) (.w4 182473444552152802 202034825835124302 303648469213579314 52111180905390538)))) (.seq (.seq (.seq (.w4 128707858547409902 113086035901745430 61997103552209678 107034143497193170) (.w4 127019390825990126 100562585629824738 301815951536786342 24420932807886742)) (.seq (.w4 255236014449429686 32303039652366614 200909054725132158 198513296258700886) (.w4 197246855419893262 61998568130284906 113508252650899146 126594451200871542))) (.seq (.seq (.w4 6549943408466186 100558183118340818 258784258796492298 138138069005311793) (.w4 95915332265348959 218219731509249986 3170907973690338 200768338715149034)) (.seq (.w4 247207264530142286 61433908860753634 78040867971599522 125757525149289174) (.seq (.w4 123779769029596686 124062099624369550 205129262832913946 246648703079913186) (.w4 141653852141195406 149256583928682522 126455392889147030 138422022284975922)))))) (.seq (.seq (.seq (.seq (.w4 20905347457946954 206815244546543086 192605392657126986 206117595863386222) (.w4 113788134163289502 97603829797422854 107878551265938614 125757525148894946)) (.seq (.w4 191093662859728398 130393444027139117 240881426216457530 14570588634677830) (.w4 191052487220337618 206113928187153886 201189821101053522 107878551265941098))) (.seq (.seq (.w4 125757525148894946 191093662859728398 191231587131396053 191156855798178245) (.w4 92816534766158558 83706174675162850 142923478637153641 35116939044260170)) (.seq (.w4 191055003798406110 107036879474723718 92960085424019294 121387958550595298) (.seq (.w4 113789753397414390 125756490217359050 104922814831991994 194716373375983694) (.w4 206116354654537410 240454433477565062 244115051498512822 493811752960722))))) (.seq (.seq (.seq (.w4 11049660229289098 291538950521423086 52181548584473738 290976640618141885) (.w4 258787364065188002 107040495747139865 107596045467722458 61433779907005122)) (.seq (.w4 118440485900716910 71291434241428362 152212135682181646 225535688445461470) (.w4 183036394505705186 303648469213579314 291543357336920522 52146364212384906))) (.seq (.seq (.w4 35396983729719275 80546918134650446 315753130096004270 114210547419941434) (.w4 65657304703110138 321797059639707418 103936814922928122 108726480955181990)) (.seq (.w4 71287375488288474 238908193834604270 303648469213579314 71320313688826314) (.seq (.w4 152070569278905445 22173840543256074 19775066668600906 200909054740865386) (.w4 16124085805356630 90426222360891046 195702025349041650 152212135682186426))))))) (.seq (.seq (.seq (.seq (.seq (.w4 206116934414435294 183034685138605810 23018029139301730 291538954816520914) (.w4 60837493602587786 290982653653358358 204951689575470830 142218159304280510)) (.seq (.w4 62982347540990658 287741821531521770 143908623855454382 206820029137224262) (.w4 195699315281696330 120966450451875995 253964502218249578 61996729867503778))) (.seq (.seq (.w4 97182188557633234 86486118112889538 25828402223452106 206818131041911522) (.w4 152213664777440758 96869241268015238 90432012006526290 147846919913412670)) (.seq (.w4 126594433812729990 324052711986373746 195698679656024218 138981982867229158) (.w4 15412110085654506 40743517911581394 185006878335370378 238908193834602010)))) (.seq (.seq (.seq (.w4 240454433477564010 102392400724697526 304914406660933067 211117004752166) (.w4 35396214931653326 150944884113215686 113931380139035802 301531952220278102)) (.seq (.w4 206679304632604834 183034685103217286 198516392938772054 100558793188382222) (.w4 281230862772670646 330672897341194802 151085312292359686 81842777330749086))) (.seq (.seq (.w4 129411571654660082 308711162072474602 61997103556660558 107034143497193170) (.w4 104922814880221166 238908198055905258 202034250309375042 198797764833121634)) (.seq (.w4 150521812606848566 107983014531503842 103938124911019754 125758148074736550) (.seq (.w4 60875026239391722 71325012343851818 16117867912696005 113931014899305626) (.w4 301531952220670218 238908193834997922 198516105158399566 150521812606850574)))))) (.seq (.seq (.seq (.seq (.w4 288733124884272866 255232045899645934 131661924239870230 39899848932400998) (.w4 304907770669629614 182473444477968566 201893512821020238 150521812729534062)) (.seq (.w4 121530288544913122 112238308130360698 278739986774429822 131664303385542742) (.w4 183035234748139786 143595929942954166 131668675708395906 37367218613458982))) (.seq (.seq (.w4 6123298366882922 225960649656697546 206113927937328506 326688036402828366) (.w4 131663607600844302 37370414086950006 107036879387562178 97603340171152378)) (.seq (.w4 61153932752522618 255235941545353014 183032980076039078 128006808190391710) (.seq (.w4 138701388335351490 280111370957031402 23999759826356042 238908176482239202) (.w4 255266457245128270 48211370940110873 57492035177484274 304907770669630814))))) (.seq (.seq (.seq (.w4 192604838589571254 198656907092758710 128009075923293410 125755111459065370) (.w4 235103784679802207 20900554299480090 320219596491785594 126455392942096670)) (.seq (.w4 49335114789363698 200909054639801694 188101595461522510 127019489767658718) (.w4 187993937812067946 192745889514459121 112242165166179042 150946692330627462))) (.seq (.seq (.w4 80294029298830214 113789740463490786 125758148074736550 198934615320371002) (.w4 150521812606850574 206115929454478794 240454433477565062 72940329286050230)) (.seq (.w4 61715632825245078 17103700164020566 81841342831467250 194012539907675722) (.seq (.w4 52182501995386254 119841285203107137 89723771688656298 281124999259031742) (.w4 134477433983540082 100563225533949086 9375 0))))))))
def a17 : List (Nat × Nat) := [(983,582601465376985811450149514210464604979228),(1358,628933993369230358764505710632),(37,10344662800240379361909512091476155),(1838,1569456541122512621160381826538166333195436838700689571924),(2302,747768376687477828131867582471),(584,4645216551190682923935386603569291),(1817,2676361673646134989102632387637866866820767773),(633,191583319578812667206534672682153792285145851218280532),(727,20554641687839519900217288093978534584842036043783),(2343,10660173137409806251648782946446913017828786845942711888767324180258295781915984530028775347963554453724416995354884431929351)]
noncomputable def s18 := ReplayFast.carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s17,ReplayFast.get4 s17 0) p17).1 a17 = true := by
  simp only [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : ReplayFast.Good4 f s17) : ReplayFast.Good4 f s18 := ReplayFast.splice4 h ok17

def p18 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 198797764829586589 238905780132058646 240309285044921503 292245494140050498) (.w4 135321936383902158 125474297840345894 79876623103756974 73397587438668498)) (.seq (.w4 61434892300257514 247208870883821258 125610693081505250 43846623192753310) (.w4 200909054727619566 194715965341373522 198938506616575498 145313709530875586))) (.seq (.seq (.w4 240453892503970230 329862776422075230 216666353360503505 282391447587849086) (.w4 134475685915722030 274516582331911894 219489985311870726 119840945661348634)) (.seq (.w4 80292977023322886 113647396691052234 112241610960473270 124914586297371566) (.w4 183035415252504090 198797764833121422 145313709530875586 240453892503970230)))) (.seq (.seq (.seq (.w4 329862776422075230 35396816439550569 54993485132403794 126453644951621333) (.w4 25121648143827838 282396382506190374 81842953528214494 257063729328097810)) (.seq (.w4 99997277773302754 99293491454478178 61997313972832990 114069609156118218) (.w4 113508256946261150 54962123206757494 280288773439422754 206113928020692522))) (.seq (.seq (.w4 102392108605970166 198797764833121422 145313709530875586 329860826567877046) (.w4 317436340669324713 78886104650549274 114491821621184550 112240910880541858)) (.seq (.w4 194012552731365102 206113859280901506 32303511047605034 204148284845918486) (.seq (.w4 107005364087232226 119841263511476326 114069609122958238 105204697887739042) (.w4 89870573739773678 126594450992332986 291538955026104334 198516289856677022)))))) (.seq (.seq (.seq (.seq (.w4 238908176556426946 145313709625250898 102395810928073394 262379929168450698) (.w4 103094043562806766 128710783490392758 25407761793884614 225531840154764254)) (.seq (.w4 244118070690514058 104925860100507354 280285702471224874 206120117077874346) (.w4 183035234894419702 145313709625251414 102395810928073394 225788182196065418))) (.seq (.seq (.w4 48065166128252282 183035234796379562 43840807979390090 323206320111001963) (.w4 95916564740902610 24456976240811394 196121648080953705 218638038861188870)) (.seq (.w4 106896957953608930 135463043134595950 196123666563798766 225781658160271058) (.w4 263538396667250042 116042016994304362 300408242971936498 267190914088109398)))) (.seq (.seq (.seq (.w4 323489246618521302 238908198129574326 183035234858897442 280425430757348490) (.w4 198797764833119734 240453067665905174 292665417375457643 62561870185437802)) (.seq (.w4 25825434402361042 200908900112472410 133071132965541482 214240385091702214) (.w4 223704980194396734 219769965485035246 105204697881713802 124905824489115402))) (.seq (.seq (.w4 60875030539998966 280425735651527466 213149362518068726 125468108690493142) (.w4 34836631335046646 44127909496556050 324052200942144482 25403586988414922)) (.seq (.w4 40885483760713738 133070037803933790 78042070572147050 119840945658333078) (.seq (.w4 73396595280776094 97603340311922922 99997608394426066 75930278085462786) (.w4 113789753397413714 198939984005629642 195842273282823698 127018652255979202))))))) (.seq (.seq (.seq (.seq (.seq (.w4 145313709625251554 102395810928073394 301012368592934026 95922461788280513) (.w4 321797068221648842 125752092002815654 61574534588995954 61011567437350650)) (.seq (.w4 204141623145465974 205025647808024314 143908623855459617 89899899669774918) (.w4 86487578222464969 96057877868120586 126594433812728494 89870775518176370))) (.seq (.seq (.w4 15412110228000622 40743517911581394 244118070667445386 104925860100507354) (.w4 280285702471224874 125758130758686378 206113928076666014 201894054039066358)) (.seq (.w4 303648469213579314 233810218955252170 16114534790135810 143623687191468366) (.w4 138699962432425630 125751443444797638 128003891929751370 100565493416397734)))) (.seq (.seq (.seq (.w4 150524973907122546 304347943464275702 182473444552283874 73822978238387790) (.w4 304389269556367394 188526943085601073 256213806590656610 40190274836830242)) (.seq (.w4 633321083961782 42714139152154634 130253917757048054 305198037671415418) (.w4 182469965608457358 183035234858899026 121921678127601258 148551715456616170))) (.seq (.seq (.w4 105205135901136978 187115101688371650 306042969180409386 131664101636251382) (.w4 127018652099222650 201050793014531822 192605414115317326 131915512906061314)) (.seq (.w4 206119352588247522 304806134733674062 219061605147544557 132508354736491810) (.seq (.w4 40219158332643042 219061605147544557 144471406318914850 107491677766489826) (.w4 105209091543076733 61998155916971570 107456446278732970 35396541363192546)))))) (.seq (.seq (.seq (.seq (.w4 232006219958259214 244110545913184266 206116354677219326 183035234859162246) (.w4 125752865187763554 304879218904861482 150941426850660362 119839051773453426)) (.seq (.w4 127863218716086470 196687935242964130 280563556915418578 25966867746721730) (.w4 112104043174629222 200768317236775722 202034825835124302 217408072809780578))) (.seq (.seq (.w4 219060466977278965 5840818486058562 318565311587224494 77449139519670) (.w4 127580210511282186 26247638256911606 137293661439204122 217373644355216314)) (.seq (.w4 206538313742492118 200768162722158306 192605414115317326 291538018634605015) (.seq (.w4 49335372648487630 183035234788246510 241475995847431786 6129899731485101) (.w4 105205531035762978 217410525232827954 285626919503463109 139545263550563222))))) (.seq (.seq (.seq (.w4 198654428824538230 219060385463473674 107738024314478318 206536157755934426) (.w4 200910055526700770 261534155539813974 214557610453173962 238908193834604038)) (.seq (.w4 5279522089634827 194716382051900682 82545292222073866 131382450443193998) (.w4 71431781294942 132505580299684782 316034927248084598 185147993734193078))) (.seq (.seq (.w4 206116354679182474 183035230564194950 100566236360939114 35404775052319867) (.w4 304667063709273566 143630679560753345 61715873420742022 221881152397837278)) (.seq (.w4 206536140488248470 200908900210513650 206114662441750174 40322504005428259) (.seq (.w4 9077862204637370 325464339021763802 15130377400033746 137012177863901186) (.w4 127018652233698974 201894054003807970 101092529946695010 94211454))))))))
def a18 : List (Nat × Nat) := [(390,314471227721999831182906466311),(173,460425837350656488963144112540445443679206059226682968457332529800249967264232178662211182600),(824,34863530827052264866567095270239792574619941493643431748500457491502542771716743424758120270766080040),(1522,582602628451482119624428660689239374422059),(1456,862817858428008322547471347168071845901420451575053908438409321766920),(2162,2509111534160097644061937315302850569169133575),(285,2854823456664267992563101681563664821449605136),(763,2854823456664267992563101681689765611015979052),(2165,57902533018557745961612046738214596365341396916486954523836156620984518172679),(1715,18270510120785519019504377948541000771340696018951),(1544,20554853589835181129153424121499905430806371491847),(770,38884543778667260281045329946617331764),(1822,474338907426570804716691006851934543986296879047493931934625632437179611634458631),(718,4432339)]
noncomputable def s19 := ReplayFast.carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s18,ReplayFast.get4 s18 0) p18).1 a18 = true := by
  simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : ReplayFast.Good4 f s18) : ReplayFast.Good4 f s19 := ReplayFast.splice4 h ok18

def p19 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 198797691727977737 82545163393897886 222435813064249426 147844737971716450) (.w4 34833599968120966 3170486915629346 138987914394802170 256498666117992254)) (.seq (.w4 200769318037821166 304772908866672206 110979543434304635 296182067994756778) (.w4 136163522146009826 49337421158616698 200908900020984862 96448093935179370))) (.seq (.seq (.w4 144471591082592778 26251404933792742 139545263714009826 113936194718735390) (.w4 105207640028809926 221881152337415730 206679291821755946 100560773162539654)) (.seq (.w4 141655041807784991 198938498038042546 131381205157842875 323067227428687494) (.w4 97603898512181418 75931347555387090 198516289728482446 278595830551223154)))) (.seq (.seq (.seq (.w4 14566967866494514 206113863512826874 201050793015056118 100560773162538574) (.w4 256220025969214023 124908779473405158 201893508547677722 44160288990339195)) (.seq (.w4 63263882875965369 114491821621184746 61153889767328930 214561845292635662) (.w4 142923477590841990 61716599215689738 141658254388305646 5846285903924830))) (.seq (.seq (.w4 25966867822739546 206679313296201454 192605384067062406 121357774596935158) (.w4 195704761360125310 131381655972290286 23574253211291318 328277619850808846)) (.seq (.w4 20486231686323314 46514210210645230 492591952757458 244118070615147654) (.seq (.w4 127019395196460062 192605414167353058 74387590290809302 304348634716506186) (.w4 100566201957156914 312089985942526642 239048291284227330 208502591252005878)))))) (.seq (.seq (.seq (.seq (.w4 221881152552503002 206536140488250566 182473444552152802 192605414131963474) (.w4 59330571959765802 272967898655556014 214558624001491230 201894054003808902)) (.seq (.w4 15379894688749166 127861251869573130 195699362615468126 127016663458189242) (.w4 201895217945188086 206114434804159842 61434364184265719 280141443231847798))) (.seq (.seq (.w4 278595830551222458 35681564043447414 138697587220090866 206113120686378654) (.w4 304772908918707954 74663507701599734 73826100625606734 253301561283383330)) (.seq (.w4 75515379977888597 6969265326983594 318006076735950282 318146023857651714) (.w4 200768162692269038 125755107163444814 185003669851153338 131942196476973238)))) (.seq (.seq (.seq (.w4 74804253610286202 145313709720669666 253264448439001526 120826735221711695) (.w4 298015494947934434 107316215567688518 196405163022028166 206539035431339738)) (.seq (.w4 201050793015056118 201893512837797450 142219825573462106 272720358181899182) (.w4 87055854023025493 243409972342491654 318560651480203462 351845882725614))) (.seq (.seq (.w4 291543778102281342 272684855959295954 185000229586936654 131951215903706990) (.w4 256497910316732598 127019395203539414 238908193835259618 201894066888447570)) (.seq (.w4 125054525019588658 304347088528148558 39766970407292962 292663609188090990) (.seq (.w4 137012177889203398 201050341976510110 35401639622415950 39900291540361723) (.w4 131664153046745262 306039443237050646 285882363872347118 40189720656549922))))))) (.seq (.seq (.seq (.seq (.seq (.w4 282399084248894990 127019502502749046 183035234894419682 319444564412143190) (.w4 6970364779237093 61432293978868050 113504790906995054 198657031640121522)) (.seq (.w4 42714139205506570 135466380420776026 195840181572538054 127587086801900942) (.w4 200769318038345442 283662636819519054 206820029397536438 291537730788689015))) (.seq (.seq (.w4 319410320712728770 201894058298512522 204114291026758442 319407842394316670) (.w4 206820029236060666 133075847878642474 319445204292929050 61015673411017585)) (.seq (.w4 206820029307887342 269133881126754950 119979346750016674 198657035949377770) (.w4 282395747031782922 15420644150677042 40743517911581394 128432705824031882)))) (.seq (.seq (.seq (.w4 206113863652153570 200908900210513650 125752014787646546 110556591328822254) (.w4 195702162882762534 113934541035211586 61152339271158774 62137488880764634)) (.seq (.w4 204140519338215110 206116354686389918 100564226329351926 90426779452280310) (.w4 61717947929660102 231585416401062894 238908198129571498 195844777188166639))) (.seq (.seq (.w4 126594433812728814 44965638281301142 112104859273072170 200908900179971650) (.w4 185143234873726034 280281910220721135 219487957037193862 65938539192065658)) (.seq (.w4 247208608888719050 107461690393562890 319404956059763434 100566274953381598) (.seq (.w4 73823124288769502 74805791422094002 145320744662927434 246508704419914198) (.w4 316592899330089914 183035234704890082 61715800342859430 206114168612652758)))))) (.seq (.seq (.seq (.seq (.w4 40470924148053750 6130634170895914 200771340976590402 185005589744129614) (.w4 127165415463887735 196545904909033050 321803789973133022 152210804441812470)) (.seq (.w4 79027082780287782 80435140410674166 61574513081255626 131945636803444826) (.w4 304776370580033274 304348634716506178 206820029400549426 200766461915110066))) (.seq (.seq (.w4 73397401638507602 107601152151457822 360268515312054 288167457070190122) (.w4 183036394497707586 171179313657221158 169523516840153866 169101270000276202)) (.seq (.w4 200063543206548150 167271734189167354 166145860051211026 165301456594998058) (.seq (.w4 164457057433883454 163471929374217054 162205322042610550 161220198277911454) (.w4 159953603831337914 158686992204764126 157701859850130430 156998198177240082))))) (.seq (.seq (.seq (.w4 156294532209644590 155732449839092794 154883442178069566 154605669484662838) (.w4 292242861530878806 208368214647837150 223847435798122818 323493223841208762)) (.seq (.w4 113930628277143666 61436279613230070 214416048224011994 127579871357245602) (.w4 238907373461247734 159813557870335562 206538425452663890 154043488352539542))) (.seq (.seq (.w4 163049948870938898 129693682451944590 172057646340707850 123078002377561502) (.w4 206114490717376558 242702320642200347 81700330472671130 118574785078823438)) (.seq (.w4 114077370372394590 73398227388801606 107597101997295330 71425510243106818) (.seq (.w4 291540909118262154 16259348331039206 200769318038474378 185003515292489302) (.w4 129693403143410830 60875030539998730 308745934025988790 0))))))))
def a19 : List (Nat × Nat) := [(2078,261927220896176454351748679285571346568360891112456199),(313,105785658228184424664186958),(285,348489191284468736836251012039952275406864),(439,191583958985764026553733260572056098027266993887256623),(2006,348489191467054990018774354886920946925680),(2269,2698671949741844440188692616520070760654577671),(524,306288029072277530538433672819110939320327),(1709,7068180300117263891054939409582752368509540421848924304147120336155172871),(1222,52926815553626829384945621788573195486287149755017281169685957608845953196039),(2193,31832345228398330120126573078932586087305049360961918965506626999084270041747107166281735)]
noncomputable def s20 := ReplayFast.carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s19,ReplayFast.get4 s19 0) p19).1 a19 = true := by
  simp only [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : ReplayFast.Good4 f s19) : ReplayFast.Good4 f s20 := ReplayFast.splice4 h ok19

def p20 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 206114499249644101 108160248675798498 81846973671081874 198660385883883338) (.w4 100563238518458050 125051548519042474 193165181396361799 127586957988531206)) (.seq (.w4 198232671766649626 100564226328827630 114071219778391339 198654136752606178) (.w4 118573191776769546 308712145423895670 133916159211280110 206114499249638186))) (.seq (.seq (.w4 97322903726689762 145033278218241770 104923660924821158 198232671766651730) (.w4 206114138493229702 251824261001710378 47503362678527306 143063434455878534)) (.seq (.w4 301813599019533414 107875987087099002 97603340107974550 291541201190192266) (.w4 198654858299121462 318138950281273722 65663253246316606 16114930017439530)))) (.seq (.seq (.seq (.w4 303644947492573018 185003515292487194 145737425234497574 145318794870458418) (.w4 17100633500197447 47508774577967162 141515210579968094 22730382131138530)) (.seq (.w4 81419130299547862 136585738892017678 6825968182040738 215965569429340338) (.w4 206676998411198946 200768162669599366 133917881471145550 198654772437521546))) (.seq (.seq (.w4 206539606464730642 206114499249638186 108160248558225474 81840904882292626) (.w4 182469939725928266 206539606464730638 206114499249638186 127588176639395906)) (.seq (.w4 112241765595291514 182470618369171846 145458501567055938 145737425234497246) (.seq (.w4 15418293886228194 244110545803870218 297276250683678718 36523059714000298) (.w4 215965569309933858 251814751951463190 47503362678527306 123782518787998822)))))) (.seq (.seq (.seq (.seq (.w4 23011745467273186 501792014535650 61996111372159994 114493428119571158) (.w4 301538648192650794 127017440999055130 145457840074463878 124064015257504554)) (.seq (.w4 206114499211233098 200765516805900366 138279021345838670 90670327854601282) (.w4 145175179747071506 219065161298941906 107738913297471666 81418915505704278))) (.seq (.seq (.w4 278598510411187930 42717746879338658 305195834128797226 301955706624746262) (.w4 138274782161341358 206541530840896578 200908891620579058 100561022226732114)) (.seq (.w4 206112304542453162 107849522672114354 281126399418633390 301536131245345674) (.w4 146267004365768386 182473496009706414 206114138493228782 230007583779654442)))) (.seq (.seq (.seq (.w4 95917058693729802 69880060747911222 210476180387726094 107876133134337910) (.w4 492592037431190 40885483851155170 281132030121151658 301395393778092966)) (.seq (.w4 146306327975633274 130960401241547142 240594956163809734 133917881583472098) (.w4 123078002456335498 240456288903434286 318181697927188514 56900473057254069))) (.seq (.seq (.w4 129267599960775494 136592567897498462 146159770797932814 33996884631651771) (.w4 146016980320325130 292242835579411298 247068558587269178 15412522549971938)) (.seq (.w4 351845963992058 40744737739179746 281132030120496298 194716377604754342) (.seq (.w4 201049805036790138 133917881471145546 128426027050800266 292282869056998578) (.w4 247065951499256241 42714139134990326 86063493228561599 145175141042424326))))))) (.seq (.seq (.seq (.seq (.seq (.w4 14573758197203946 351845882733406 42722724778542206 127866375654022938) (.w4 201050792938905326 133917881487791690 145455683995767946 138283500878237482)) (.seq (.w4 243446960576862902 87050502406868917 145173474537447410 6969067630956566) (.w4 318561179875610058 351845974344118 198933683220979510 214563198207464978))) (.seq (.seq (.w4 136593160777043498 292243677414493834 238908193749143106 185005589760644690) (.w4 240594956263428134 120795292893253110 114071456123786778 108019885693535978)) (.seq (.w4 15417440197086202 44969520917715394 198232671774513946 201050793014531822) (.w4 123078002491332174 238591355083492270 15412110172292326 40747207288488086)))) (.seq (.seq (.seq (.w4 127586077575677642 105207399575918010 125758654843129918 127024849748959814) (.w4 201894058298776198 100561374450880222 206112304542453162 138248820156865202)) (.seq (.w4 81841995664130506 238905702822780274 206819969102842666 247039186474962654) (.w4 138274593056031158 244114982564857086 202034250258652530 130921361136882830))) (.seq (.seq (.w4 282393608014472054 283660872694956322 145737425428354730 303643383972433630) (.w4 238909224627410658 247633418699509794 327144311027205382 81702130064359546)) (.seq (.w4 150524406881257750 203999724902126738 25545235145758762 131660051657588754) (.seq (.w4 84661503262032878 96055481259068662 137015055480065062 67344840441135558) (.w4 97323561709143982 62279317220428850 108019327347789374 196827371274969090)))))) (.seq (.seq (.seq (.seq (.w4 104926878079585274 217654311816339214 206536140485755426 192606543713736438) (.w4 185567977149897134 198232568541547306 185285496991714882 195704038603986658)) (.seq (.w4 112100478421114646 237776474255564567 61996772796862262 232014174232584846) (.w4 141935760869100454 143623399312133790 198232104687574806 192606543713603098))) (.seq (.seq (.w4 185285497001937706 275884014960711394 131664303374533170 183453813670478370) (.w4 35401132785996954 280702731122024099 95917204784350894 150804116552224330)) (.seq (.w4 256638076599470018 107877288489196386 131664101597841302 15974033584228066) (.seq (.w4 215261482501603786 182474732968676262 238905762948129146 183459951318340962) (.w4 198652045118608538 100566201924126402 153479885516115370 125049693149399090))))) (.seq (.seq (.seq (.w4 25829711315049138 65661148917206978 97605466243925910 215261482410377670) (.w4 280704758247923510 303644483405288974 123078002500242970 73821496476766390)) (.seq (.w4 125049693181384418 143623201857899571 192748535376192118 128432112864924962) (.w4 282959779296513562 150522499838579866 192778385354724498 107034341071588345))) (.seq (.seq (.w4 198516289768332666 206116354617581434 105205028588164850 45252983654288502) (.w4 127025566892753622 150521812721016682 185287193522012282 25974611572720903)) (.seq (.w4 138705447027936758 151090908724396490 192608519322668082 153479885516115370) (.seq (.w4 145318794870458418 22590177484114995 33995338536780994 128567065214914754) (.w4 114069789676472090 276059875559147406 280005769464187814 243303719077611338))))))))
def a20 : List (Nat × Nat) := [(812,2819569406135857591073815784562695),(1296,2854823456498114478233799515233664095071912032),(303,4421879762708165967917836293873671),(1426,12806765041758655153918503340954855634262434579523814778200071),(2260,22016377527919258939911894268559040257237673320479),(524,37388675423862003239554891701551628295),(136,85576482436875733862703712604308115187745507072846775203882139653),(1546,47046168751748938849885518965447571699049870137926751480471754858864733945864),(1989,348489191487337399622426025316916451754080),(1960,701042544122886011808749612060963649103508409643701045627278420148229),(2014,2843673083898849166663032283286638420443676768),(780,2509111534160097592068455665316879023405916193),(1728,1174406812418536431949073359185814907967431462660334146434842265350123026691964503819707802564220556578734085)]
noncomputable def s21 := ReplayFast.carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s20,ReplayFast.get4 s20 0) p20).1 a20 = true := by
  simp only [s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : ReplayFast.Good4 f s20) : ReplayFast.Good4 f s21 := ReplayFast.splice4 h ok20

def p21 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 238908176581073665 185287962313692514 128429007700298538 108160480543083634) (.w4 148555104185814014 127582396549634498 105202035174605486 151081696086660774)) (.seq (.w4 217650656997745166 112097995964616350 206536140554047042 282959779296516742) (.w4 123078002493690974 243306223146438838 217650528065494037 231305848129658614))) (.seq (.seq (.w4 185568032891805546 294605390773424394 237079340777537538 127722438361416646) (.w4 107884495481409522 114070712929552278 104926366826695862 182472211889065514)) (.seq (.w4 74803978719797626 127024003726773918 282959779232290146 150522499838579806) (.w4 153481655094416530 119276887655882403 148556491459988858 34836387515800666)))) (.seq (.seq (.seq (.w4 22448310285569550 189503631745555478 127018067897159666 123078002491987038) (.w4 150523354547948462 148518842932466834 61151501807845526 195699371176174662)) (.seq (.w4 634025390841582 4301004177211394 151084904518717086 238905762917719714) (.w4 183459951318340962 185285497001937706 243518464343478538 294079973705716990))) (.seq (.seq (.w4 71603602398230 185284715207271074 293900831453287574 148550255315977742) (.w4 215261357924749506 63972483548908198 150807969147456206 62560152241374954)) (.seq (.w4 311244247690841122 232014174264303618 143625808784196318 74803978923876110) (.seq (.w4 128426379241787038 206116354679182850 123643761405400822 185568037188475310) (.w4 125752701888041226 252946114967703142 311950413228217610 189117080334303354)))))) (.seq (.seq (.seq (.seq (.w4 46241256641339353 33995145036760098 143626504646103234 68331342970031074) (.w4 114493427938952930 104926366826696266 198516289932430890 65655896171942978)) (.seq (.w4 185568148807682126 123643761405398554 123078002491726254 206114735530774710) (.w4 74669901766168054 206118613974455738 148521900871846698 203158269072441494))) (.seq (.seq (.w4 247214295377843862 283946384826895914 143626938355221630 311945435385495554) (.w4 301955706625392762 125754544476064686 100560691481090818 153479885548622006)) (.seq (.w4 303644943089475434 238909224626753050 272790096566620194 128705032378582702) (.seq (.w4 281831074874727266 138137132746613462 103096221123677738 222302686215997146) (.w4 204148284639092082 206679313296201454 35401124228438662 4296309587905322))))) (.seq (.seq (.seq (.w4 95211063963517386 81706244726658950 193731464367507722 61715388019578246) (.w4 97603619339307746 105631328783403754 128290340457088974 274511376687897226)) (.seq (.w4 113930353406844786 73537337034607394 98307019017358038 112103695250950886) (.w4 100563242781971970 195842131544313258 95250385348005570 43846709281758897))) (.seq (.seq (.w4 276515060602836174 93100827186891121 134338036583041438 125186534920096922) (.w4 24277970731470410 211572259881986 185145811923443962 133354695304610798)) (.seq (.w4 133630844417412818 24318055580895498 17103463915914189 22171873442341106) (.seq (.w4 320818524548956794 189504151250339142 71058118476466 133634318988154882) (.w4 185145811741772050 185285591500784622 187401283889693651 185285591378891918))))))) (.seq (.seq (.seq (.seq (.seq (.w4 90567114354762215 10350401009681678 53838778930895206 15270784171836694) (.w4 185008746651254790 193725283750581390 185285591500789134 272793755866041946)) (.seq (.w4 20619547728876750 135320931436533002 61434475726709738 254524798071934114) (.w4 198516289856673302 153615043790440130 256357404644544198 124060226996732366))) (.seq (.seq (.w4 73823102740270558 35401124228437142 123082271612019126 25094281772470306) (.w4 128713394746359814 274367838793695514 130819474975957286 280281854306619006)) (.seq (.w4 265226580782680330 206820029307887394 100562581336955526 88879826847370666) (.w4 22170284144788402 128569779619171394 113926999193748098 19632967729879042)))) (.seq (.seq (.seq (.w4 280566468845439714 100562585643977842 195842140134509994 22140289241124558) (.w4 216244166617793154 19632967773521238 133638399314828610 185147456885957610)) (.seq (.w4 45849306495913574 25122743534689193 276487757323502002 4575048728117806) (.w4 211001421381566542 305620859911346090 187393084797163166 2744520733561998))) (.seq (.seq (.w4 133635899660897990 36105855406744047 297026475630592714 185145811688563182) (.w4 153615108250469358 25095785018496146 49337451313954822 2744684102746698)) (.seq (.w4 97886580358450886 61434364014298946 198797773343493282 305331838745122318) (.seq (.w4 61152841808153902 153617466067590002 196968091524468334 73823102740274294) (.w4 35401124228437142 123082271612019126 114040374413037602 95916049410886830)))))) (.seq (.seq (.seq (.seq (.w4 92115364225553934 95212989068150466 25966867736891074 124908306944033230) (.w4 280422514494087606 240453815048146422 308989175013345995 264939281927570334)) (.seq (.w4 126312211529794482 88848625878238190 264942425752799730 110412685056870062) (.w4 239051211944302106 25827212580687014 205973392370762322 127021632806526758))) (.seq (.seq (.w4 125752701888042722 153620945167652234 41033929902494866 7810949945295258) (.w4 293652826080346118 54536792555717502 133495943831159078 20900305149955086)) (.seq (.w4 135327137504370090 238905698567921026 125046338708771978 4578038035713526) (.seq (.w4 133491417014370715 20343071991830051 249143247936097774 49331224702031054) (.w4 25122743556970142 88743947857494450 15977761710605022 14429653450555674))))) (.seq (.seq (.seq (.w4 65375550602414250 61434892301699110 198935890902453430 60875021950064146) (.w4 118715037223690022 61152755898583542 133353458403704962 256357172853675454)) (.seq (.w4 206820029236055522 185005082940213298 100566201854792846 256392954079681202) (.w4 25552381794648253 239187568507293574 141380151014490303 199636202522611494))) (.seq (.seq (.w4 4292697683861994 35401128523405026 130816236586181119 81707455813193338) (.w4 185287193517689098 252977445668430335 184442115810984570 35399354715275358)) (.seq (.w4 211571348701306 305471021547061666 199640398705664294 185287193515720826) (.seq (.w4 199672391960827018 130397275155931429 128567069495332478 74383664858733194) (.w4 9344844761162 0 0 0))))))))
def a21 : List (Nat × Nat) := [(1343,993166372253430259342898925251972457560221305248933789701),(1317,306288029072277538094293904457626833911855),(676,12103692860017833521093980739059665064744256955193103382446104),(1964,586435616295988257588894447575013018796651785812762130640338671460358),(244,143360138200749862310919590016710338307282811792912235100996360619288839852846977521465116604230172508166),(1399,6654041811971223357443688362478098796580424159244102946920639870726701062),(2169,12203099806203757484011990101612736973667260115336347894538933745632788491),(325,1281193803499610081153957945792883950280669489594028955499336830193189635905430462041441927217734899480863143351336157195),(172,8738571648239914440925523137114933518582675343945165059481606),(2171,6496532820435737848223640437192751082215494585657391729185645745081278887496626987014),(1882,103275553116618398063635106461923207483319802589700102),(1993,22197309237897129576616844317485314903576445887133454170316806),(1416,317313017137734353441103642973573980651306078685429800),(630,21495223991515528721506258124012410719265114361480145449091083),(636,243968286903229730762381710999221074698020562772541446),(1821,180358164675222612402219914752094050211779599917244449),(47,18270710860164232241664751607408837114378657603598),(2175,18639144125184170045622414450348908275351419225352983680825142547224369178683423264780698620102890023810939011076)]
noncomputable def s22 := ReplayFast.carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s21,ReplayFast.get4 s21 0) p21).1 a21 = true := by
  simp only [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : ReplayFast.Good4 f s21) : ReplayFast.Good4 f s22 := ReplayFast.splice4 h ok21

def p22 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 112105503626043209 206113928088981058 123078002493430406 204141605965073574) (.w4 251572513811699446 296745000691630126 19639908593631946 185005083045602094)) (.seq (.w4 296709860294984686 239187667418678834 55811503580222594 1625509964488946) (.w4 103093377981423910 185287193517693102 206819969021187210 222330178486865450))) (.seq (.seq (.w4 144335350298910993 261991946348075410 74663507551518910 206113927908366510) (.w4 204140807215977618 198659518359738102 222337338149770770 24281256208572657)) (.seq (.w4 274371713079908754 130817765405303078 128711217185230462 104925860100382538) (.w4 81841334193294890 306183024029931890 206820029236057770 35401124228438662)))) (.seq (.seq (.seq (.w4 304037504109316906 15270784171841622 2471343786098694 81841334396980950) (.w4 98025544066474470 127021632821728990 195837295403144330 153615108318236366)) (.seq (.w4 291678823931679890 34410837857599770 186553229622968954 22594957513523226) (.w4 70555582136682 133489582885246978 81419130521849558 35401128523139350))) (.seq (.seq (.w4 185285591380856526 126455173885363155 226517668280861158 6122770090890422) (.w4 125608807706460162 133354695304483982 53239880953826758 51724916188448182)) (.seq (.w4 70447365782701742 133489535746120770 53697942549898198 134340604866920622) (.seq (.w4 223705078979172354 79871460341124590 74389634663911174 194151443487201666) (.w4 35401128486178246 4578038033618306 198938506616578486 206117342595848146)))))) (.seq (.seq (.seq (.seq (.w4 25092383462857394 49337451313954822 305611539724698186 129973353313930950) (.w4 97462881864717710 65375125380205902 61434892301699110 75930278085463342)) (.seq (.w4 281124999259032758 198797773270227826 305336528849409550 195840284671017090) (.w4 206679291747705342 185286562107955846 100566201854792842 256357769707592370))) (.seq (.seq (.w4 219840325132799 14711467741349550 141379918835294014 26251813051895814) (.w4 206113863483851490 129695245721212050 113930417884693486 206819969045563098)) (.seq (.w4 293650532551659443 2744683837587874 130397275411390070 110552666636619390) (.w4 113930898899147402 74383183594725194 280428063457216590 206820029234091690)))) (.seq (.seq (.seq (.w4 35401124228438662 141409829092920106 229757718643147445 133634319199445986) (.w4 125752731883340522 41033930728571575 32580734997299634 54536792526758042)) (.seq (.w4 263534260630257958 185003240527826694 2889188175449702 87894420595318083) (.w4 12743578255562858 208643328878775266 228346877899645094 199358709097369286))) (.seq (.seq (.w4 25825417408876242 206536076061901394 4577037158651018 198938506616447414) (.w4 107878418066640206 129973353377498850 97462641346544310 65375550597434070)) (.seq (.w4 113788134163286054 214558138735992630 123080910236227314 145318794870462198) (.seq (.w4 240034003653926211 27655382489176246 294079943367786502 133071072672942554) (.w4 263535025264335710 78039682590902350 65375550581573382 61434892301699110))))))) (.seq (.seq (.seq (.seq (.seq (.w4 198941019093404854 118720633644848654 61152755898583542 133353458403704962) (.w4 306178243601962430 124907589784116342 206679313296199194 73821247418604210)) (.seq (.w4 35401124228437142 90572649607700918 124623361748177030 36105855398124458) (.w4 297026475630592714 129834076213419974 128429244027704762 185006719268361730))) (.seq (.seq (.w4 298575661850891406 73540992121249398 61153421602522842 206114168612652742) (.w4 100705516806444790 89024593967388150 264942863823478182 127019416517287338)) (.seq (.w4 73540992121250086 79027159936731646 61574534603675774 129695902871525034) (.w4 122657361934748582 134904173556599690 267228220238534370 53693016162638533)))) (.seq (.seq (.seq (.w4 51730216102727814 30893448642239374 69315629071015330 197949495789946778) (.w4 127018854097686054 124768419941912314 206112519287540618 320812743496078843)) (.seq (.w4 129415475890421762 71573162624878794 126033013065846278 70159727687962706) (.w4 197953618990139334 231724770648067902 274512497701361882 267194513494182138))) (.seq (.seq (.w4 124907422254959258 274376845354798618 73537792412028834 66220138730031614) (.w4 97744348237335330 76211881884452554 61293050996263302 61574534603675774)) (.seq (.w4 152070818372980266 122941392437579166 115762887229247078 206819969046087402) (.seq (.w4 125051948076305290 112842571394128518 68471861228936157 147002525185939082) (.w4 33708812700689310 228632591950876170 19634346603650634 206536140486410322)))))) (.seq (.seq (.seq (.seq (.w4 298575661902533770 127584505518690210 152070607942781862 103938442830876062) (.w4 203015216511359331 45670953800107930 76585755281426 216251476718718782)) (.seq (.w4 123782450180194766 246504521984839334 112808074225196418 185003304767261578) (.w4 140816230171219086 65515545024730258 61574534572215286 61011567460551386))) (.seq (.seq (.w4 280282601640105642 229197070907938314 134904173412030550 151929861885202026) (.w4 24245476051193254 185003304669355582 206114349089227758 90428377376199826)) (.seq (.w4 198654793795835758 203161330284729878 220896624711318 211044189856405150) (.w4 131944468635914234 138978353511989706 185003304771980422 140816230416319470)))) (.seq (.seq (.seq (.w4 61715388026000530 229197311431214806 125051948076305962 112842571394128518) (.w4 266494519725461637 140816968989606446 36106485709378706 297026475630592714)) (.seq (.w4 185145811685151858 83075923712745766 45533063657490330 143906893153502586) (.w4 101828209298316694 131945284441149246 323488190266675426 73540983496182666))) (.seq (.seq (.w4 61716676502293846 61011567443379926 104923613839955626 198938506616575498) (.w4 72007316740466 280282601619003394 274368813851286150 140813507301543674)) (.seq (.w4 36106485511198434 293648775910064842 53695593090318618 280282601552548978) (.seq (.w4 238905762807617622 274376845354800266 185287193525030818 36099468781718663) (.w4 215347526959818 219207960616568898 238905762875772482 204182666))))))))
def a22 : List (Nat × Nat) := [(1699,188587057965786769063080055815891580703453212506873870),(1821,22016377523830885303005360687511480738742626943023),(1499,21495223994510967715679299958434591040771892874728701901766667),(1893,51230303926784730622573239087097341044936839145200751201667278465141711439772400438468614),(1308,130212672069341176687859396241521132698130947690840070),(801,6626434826584061102302928987687238475444985490166590517315446199522942982),(1557,1101010936059671283770982223550989020092041689301319478507215091901053540514672144483714613901290693011226628)]
noncomputable def s23 := ReplayFast.carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s22,ReplayFast.get4 s22 0) p22).1 a22 = true := by
  simp only [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : ReplayFast.Good4 f s22) : ReplayFast.Good4 f s23 := ReplayFast.splice4 h ok22

def p23 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 298575661902534741 206114168553676406 14537836263052434 203442239203115442) (.w4 203719020065661178 35401128523140574 36245686708118019 211125836513726)) (.seq (.w4 306321570847326934 219207191659615346 185006719268359302 140816230171219086) (.w4 112841935805288186 264660748946053277 100697911373273470 264948142286901382))) (.seq (.seq (.w4 127019416518460130 185285200812639214 97748475834207714 259035148299111898) (.w4 124625238647315886 92116712898363854 123786706418474370 206536076061120654)) (.seq (.w4 125049096082626294 205975312312112602 229586114320340706 131949381918592562) (.w4 264942563124120050 15270526473799322 152075590260555782 234967209082162590)))) (.seq (.seq (.seq (.w4 127021632821728990 129695245721213574 140816230416319470 73538299120522386) (.w4 61574534565791558 69033599963564762 134903112495728338 264977322472052450)) (.seq (.w4 100707536368900941 127016371615371210 61716676502292522 61153559056156374) (.w4 62137501702883014 125755257425565354 152070818372982202 266524790598208926))) (.seq (.seq (.w4 267333537246677133 26254368556650442 92116712907276750 80439607249673602) (.w4 61715800336435910 61153421617202902 62137501702883014 125049096149604010)) (.seq (.w4 229197070907809566 218677162637335174 228350914979235697 131945233003381470) (.seq (.w4 203719020012411227 211572270112310 228350966657130650 15977731588033326) (.w4 138978353511989706 185003304771983430 274376845354798694 67908292877815714)))))) (.seq (.seq (.seq (.seq (.w4 204141605965072198 127585527664809718 206114168645033758 5139991496923207) (.w4 206114168613440370 49336092839218658 15271119399098014 211037700160815110)) (.seq (.w4 103798534213275874 235250543753632090 15977731588033326 138978353511989706) (.w4 127581735295844498 125053343940680050 129695241476443674 140816230416319470))) (.seq (.seq (.w4 65515373226038418 204141605965073398 112807408563195642 145313709609917558) (.w4 131914297593502386 272541219381641962 20903419132582270 59469893203985558)) (.seq (.w4 217327531394554 286199030843514874 122656472897229022 238905762812069974) (.w4 35399436306158730 185285200790102310 195701484189452622 198235038216295886)))) (.seq (.seq (.seq (.w4 204141588784679642 41629423827488506 6967538625091989 294079299162669058) (.w4 273382874057871586 321800456994489066 74804253610282662 196545904743750166)) (.seq (.w4 124910570568619482 274376845354800266 61717054570958754 61153421623232214) (.w4 206114168612652742 212164114155280118 142219052424176610 223703038774544370))) (.seq (.seq (.w4 265790836452822510 103942767805008442 140816230171217370 79026343906841746) (.w4 62841382404556506 61011567456356502 204141623145465974 198518780869678838)) (.seq (.w4 134904173509023254 142182340119697122 7254421207587582 228065471528504778) (.seq (.w4 2744683858172990 22590121445101422 297730158775042546 122943286518288606) (.w4 35401124176792990 61715388026003750 61011567443379926 229197066620573354))))))) (.seq (.seq (.seq (.seq (.seq (.w4 238910440029364738 140813511549591158 142182606456035042 100701699474528106) (.w4 74386018311671222 76211211869685910 206819969046087402 229197070907805174)) (.seq (.w4 246472783367835386 321835289349527938 124485235551836381 7256882087792722) (.w4 210476811529814362 195701123465153506 100699955889409902 70594241831866))) (.seq (.seq (.w4 138978353511997606 229194201762830018 125757031160160030 107736959055367302) (.w4 61152893354575686 274369612653725402 134901179893489958 303644942943067254)) (.seq (.w4 240456310501480174 185423893753830022 95181551029261458 206113863759626702) (.w4 93382842264423906 312370542754335966 206541487846921754 95182951120705266)))) (.seq (.seq (.seq (.w4 106899346127913418 107738024225475802 98026656436651754 195840349144288174) (.w4 206116101404825258 123078002543367926 16118485143358946 103098866803085182)) (.seq (.w4 206820029307887394 125049014446267014 116047007947988771 115335593855091814) (.w4 33293377532264454 20340254299456854 263394287648702758 265786876667301614))) (.seq (.seq (.w4 206536140466625970 198938085747267314 80290876817348038 97464337877108774) (.w4 121389607798245546 107878551265938278 81842635598530274 99296996275592826)) (.seq (.w4 99997196070487762 206817551027472074 265504765829121890 206114185706935822) (.seq (.w4 123078002377561610 25129323345513319 293651700768770654 199355251468337886) (.w4 132930635948296050 15982344339527370 133074001833951514 274512257126959974)))))) (.seq (.seq (.seq (.seq (.w4 219483375217482890 78041267405917178 119840945663051618 65374970762693534) (.w4 97603314395449578 114493415069386450 112246249423441058 133352904265763758)) (.seq (.w4 198657031640129314 125048164005778954 206820029400550878 185005082940213298) (.w4 123082271612017782 261846758287052834 186413583222640138 2467164793017526))) (.seq (.seq (.w4 81420010932966583 25975736894131271 9927995248807946 274368959891839414) (.w4 104923029637898534 61717698713159746 61581307909054282 238908198129571498)) (.seq (.w4 112101165517575314 199504093607791555 302242133839910430 238908193835256798) (.seq (.w4 105204693601684266 113929017706090250 115759575674457478 205972310005713974) (.w4 302274990268552638 199502684834041193 74810352633976350 100278937342648718))))) (.seq (.seq (.seq (.w4 105204264047806298 105910936560539358 206113863664471154 105943900402030326) (.w4 127723529151783573 104926087648185202 61574534598958878 311489268150900394)) (.seq (.w4 74384021065106630 149401075336283994 2472576284959286 144475632746831478) (.w4 198657031586382966 125751443444796326 282398324025794430 238908198129571498))) (.seq (.seq (.w4 105908716029940882 252981852495053943 12737208700180662 33152639968280582) (.w4 133634349052920798 2744684081777170 102671895561967718 257065399884385250)) (.seq (.w4 66501514922629214 78886392420044110 61152330698262338 113649002975136470) (.seq (.w4 198935903787355318 4580026607932946 153621516315462774 40186529496633098) (.w4 2906707790786 0 0 0))))))))
def a23 : List (Nat × Nat) := [(2176,11601940539890684468828687590214672730713550340102),(1622,20089153205782433003681080834145640423541735296013683216719888),(1456,12856987989366178550533523368359682646997662979112751031787567),(2286,21495408010709935460376606501197146936650128278759732540743727),(1495,4005456488546634629103523553071099020333606411423748245129353416476649074786168823430981496291340),(1821,2509111534160097562357894722467755175143014447),(785,1228109365533437662814904262829),(676,1174406812418469672166534059696035452633034963041311990483953873054059696238256333692061080333597433414074372)]
noncomputable def s24 := ReplayFast.carry4 6 s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s23,ReplayFast.get4 s23 0) p23).1 a23 = true := by
  simp only [s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : ReplayFast.Good4 f s23) : ReplayFast.Good4 f s24 := ReplayFast.splice4 h ok23

def p24 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 124907589784111761 206820029236060598 145318747657803506 185005082940213298) (.w4 36106485549866102 293648775910064842 148830956949799490 208084403348504646)) (.seq (.w4 127018729495137070 140816230416323722 121812030743581842 134903112495990490) (.w4 205023229742094050 298152375560504421 143904681022922906 298187637335856266))) (.seq (.seq (.w4 34840940061590217 331372856774697114 140816230310551834 9922076853473018) (.w4 240845439838130030 293649317061919434 331372856768532614 228348625837426418)) (.seq (.w4 128710804941639158 197246757718135010 100704852195085134 16114930018357054) (.w4 204988393072296218 125052429131257346 238908193834995226 274369986537133194)))) (.seq (.seq (.seq (.w4 105210539110109090 145319280151563670 65515373241501934 204141605965073398) (.w4 206820029206433530 118258865577597618 235281325803375194 222579071770368301)) (.seq (.w4 293648775910065154 235247253746287170 131945636615618842 128430128641804354) (.w4 185003304767395330 185285200812643470 121814586292899222 291507065814976218))) (.seq (.seq (.w4 774522228250806 1345967590670342 321803278953684538 274373379399552678) (.w4 80437129045151650 61574534572214086 79063525373050958 125751426466779361)) (.seq (.w4 100700939436886918 7389106906795462 2744684094357506 127019395215069038) (.seq (.w4 105210384491026158 107737508857712022 61153559041476314 127584505559582406) (.w4 274371923427925790 206819969160777634 303645565749107830 95213027821032598)))))) (.seq (.seq (.seq (.seq (.w4 78993561644242658 127583178270902338 148838447576585658 204148838888050494) (.w4 256356240710242210 206820029400552594 73821247418604210 189089724680082582)) (.seq (.w4 15271780839757055 19633182434468358 4300742055629894 143626624866127718) (.w4 125047541248101938 112105503603362886 140530258447109698 61574534604720938))) (.seq (.seq (.w4 204148383506695150 150522499937537782 103094441894450914 134763435923669450) (.w4 39767386864457442 216243153011147886 4296726261203502 81420543408934898)) (.seq (.w4 282396764856322326 283661018460522206 150524973739740586 185429464321953526) (.w4 206820029236060598 73821247418604210 296605916936967319 12174181437342894)))) (.seq (.seq (.seq (.w4 185003240266597318 262126482124735663 61716865534463042 59329794640283350) (.w4 42151249311236458 110413019978335174 138274670359806234 195699379669110410)) (.seq (.w4 281830194198022210 128426379312699102 140108608699045378 123083590209571626) (.w4 61574534604723938 113964043121003226 296604628223590761 138279042641888198))) (.seq (.seq (.w4 107034006076722054 61574534598954462 104923691149366954 103835372138471198) (.w4 9922179815383277 74383930990337798 3307457774553162 127582529794412470)) (.seq (.w4 125751443444795666 204143203898433310 298577650414592850 215121698562052362) (.seq (.w4 185426079887331038 127024849748953138 238909224627410658 188666013101428770) (.w4 93107540277923990 80017167135213666 96900219666897630 61433805664487394))))))) (.seq (.seq (.seq (.seq (.seq (.w4 256074327602956334 142640702253894202 139545628603518794 295344884265982238) (.w4 132505550049582966 217267479580126 6405104109815034 127585613630608858)) (.seq (.w4 47645689449093766 21471935371871418 25262849631260938 231310856099397642) (.w4 50774968338681274 149396647364595721 73686166247508954 16399716528490210))) (.seq (.seq (.w4 153478047246124826 352357226321042 196828436512048382 253999768265233874) (.w4 3457193170634317 57919122365285318 319792526410055690 267334761246819302)) (.seq (.w4 107882451077106186 61997060699523790 68189389782058730 78463630382794630) (.w4 137713399869277982 253965056212140338 50739650659551050 152775201546110138)))) (.seq (.seq (.seq (.w4 129834067596086694 125051569976446430 196545896370604798 206116354679708098) (.w4 310261842720135814 275780762899645026 44965638290473398 123641802893238270)) (.seq (.w4 300020351568874239 299986000378662921 61434153672444890 185285587338726386) (.w4 238908176655129026 120648512378574178 60590338582056138 144328439907163330))) (.seq (.seq (.w4 256078931812223422 123784322610042954 215684609821970214 124905330754257358) (.w4 125051570050111214 73400593987472938 24669947541522406 131379242128572970)) (.seq (.w4 106752187557678726 97603688058654090 108299372100388586 222861096413629438) (.seq (.w4 42576970924234518 127585613635063266 192606543713212142 21471935235560962) (.w4 15419171135885578 288161379649913550 42612047847954862 96055481225649345)))))) (.seq (.seq (.seq (.seq (.w4 218783497387313598 16264755664588630 127019395288079442 125051570050111214) (.w4 61996790096270810 108017922926382074 108300475913668582 70301225385501399)) (.seq (.w4 231726742117485226 131382420651841610 132508324792828358 121951204830290646) (.w4 62279317215840974 107878581312620258 206820029310111198 108057200494972386))) (.seq (.seq (.w4 232014174325774525 276099058680010478 206539344454683645 310255988722833122) (.w4 15416409442288226 288161379649913550 127586957887609262 198234630130835102)) (.seq (.w4 92401974764211682 192603068952288306 21857246666231338 83071327956435430) (.seq (.w4 33570385740106158 149394753134992558 3452271291865162 26114554488357318) (.w4 299991167121294674 42576876334942026 97603756797527950 107878589858907874))))) (.seq (.seq (.seq (.w4 310258814845914098 21463165089682902 358923988828878 275783481512889898) (.w4 123644942441848830 127024849748956514 240456310501480174 185283156265474694)) (.seq (.w4 231341165826346466 123780504420163393 255093279738761226 204146794264855282) (.w4 206820029243920054 92114930446278467 98027738826213082 39477675322578930))) (.seq (.seq (.w4 300269408132863710 206118643876433302 283379190452034182 215720971068706486) (.w4 300272599277702853 281551927590194582 25262574600790642 127579905436484022)) (.seq (.w4 183035269259007266 206113928091472974 229586621207878278 132229370861915678) (.seq (.w4 214961012803226 286193486040729594 97748471529676130 61153400138827778) (.w4 92114565233575642 132367600160408906 125749742586498670 246515082))))))))
def a24 : List (Nat × Nat) := [(1671,1262775917763071451379048865918),(1343,993166372892982205022280704070948537076369434235933638662),(985,23386635690771369129865458390742624824171384004625),(299,1336452856295895176439690756405302974544925023598018674700),(784,526799145717629484377230762438317514956961),(737,474339133831518626360554171516773566525567681702213729840770701186858543925526539),(524,4564047292951904692328477990912064),(411,483242834306057793819214526245436370690074),(2131,42373909289036941050270430882377588832),(1961,79758872608522155237056455779382607968),(238,6085148765111967998663065491185676),(1643,21468314409831796708708689435595342351468289450017),(1532,23203613440890150353691488267151744631377142079495),(2000,768451050041273686584116340041185635724460539834075389789660604784647),(1880,12992842525391808789613898986924497258471454821942241103768291403640675760108692871571610077466818888408708674208211230769785306383101544144401638473739)]
noncomputable def s25 := ReplayFast.carry4 6 s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s24,ReplayFast.get4 s24 0) p24).1 a24 = true := by
  simp only [s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : ReplayFast.Good4 f s24) : ReplayFast.Good4 f s25 := ReplayFast.splice4 h ok24

def p25 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 203583002707567393 124913632956711042 238908198129569306 281550995656610962) (.w4 129837671144033858 145315208495041942 73818305426293742 25685676151840099)) (.seq (.w4 39478319352453126 184581199691579514 35396971068986498 128852508732891574) (.w4 145315199911790642 269871407703694691 26529091732047178 152638918149997666))) (.seq (.seq (.w4 141234203594002678 122374989303455074 185145820447837802 198232671721561922) (.w4 240454433477561826 321523233083597238 134475733137556034 135327489693391390)) (.seq (.w4 65517018387385238 2465897548417066 300410454583345906 204145703430590734) (.w4 127019390980528662 185284835654964962 198232671721561922 240454433477561826)))) (.seq (.seq (.seq (.w4 259035148303704502 97744292593211102 61152313527831238 61295151293335258) (.w4 15982945607812806 130397322499790506 49895277199560302 4580181231739682)) (.seq (.w4 185284715481341946 48907357504214158 130534512351678063 132504837190225535) (.w4 129834067596086894 16118502355603070 129978241134174554 127024849894841846))) (.seq (.seq (.w4 240456310501480174 198232568495673378 110100137154907714 148275312808495574) (.w4 124632505722012646 308852977387898898 208509785421843550 69039849203111710)) (.seq (.w4 229616744933296518 73538702876805850 61152339270633710 61297182873552602) (.seq (.w4 47641518913292006 135464494919129526 124908255503650214 206679313296201454) (.w4 100703722499676806 21471935348411866 352614681877274 185146331534263550)))))) (.seq (.seq (.seq (.seq (.w4 61331941980443730 244114759439158997 64816078669057798 134474994675419706) (.w4 121811562713254806 98025544051133430 195840349144288174 124484179127375530)) (.seq (.w4 16818784856253042 44965638281298638 183035269259007266 206113928187155534) (.w4 185142418777118454 231305981454257634 240458234548653510 57781802595093978))) (.seq (.seq (.w4 144333344763741850 229621323416538022 61152893332687578 204141605964416730) (.w4 185006719342679778 100701592260514958 61330103728803434 98307362647640117)) (.seq (.w4 133636530963810098 61297088381916606 48915067148763878 185146456029332462) (.w4 129834140615906818 61332015153352086 45394035674252773 16405360067281782)))) (.seq (.seq (.seq (.w4 25122743380678950 293085825942487514 309833668679377146 97750296843059942) (.w4 61715254882011178 204141180763178694 61295310227050738 127024849910694018)) (.seq (.w4 73824150786610914 125050908605486226 269867920150433346 122375208402750938) (.w4 2924737551601054 22307658609787525 221169759782109882 104923025367176666))) (.seq (.seq (.w4 97749193149454046 61152893332686850 47641518913291994 141095561959245166) (.w4 184723586440171438 122374989191648378 206820029400550878 198232568495673378)) (.seq (.w4 240458234548656558 57773504550505946 309834179958350074 4579618573320934) (.seq (.w4 211845704614085614 221703195764524850 234258612381488782 36103269892560498) (.w4 218285284590282 309834180038823690 73539055157186262 205969453885753050))))))) (.seq (.seq (.seq (.seq (.seq (.w4 204145703430590734 303646716734282262 240456310501477914 185005082836275234) (.w4 128429007702135950 148237346540296622 149393915567742382 97042400486426462)) (.seq (.w4 144468915390187782 137713399792080334 43001532758295882 152775201516618034) (.w4 122656472885563146 206820029238676886 201046575281150598 21471935348414030))) (.seq (.seq (.w4 352614681877274 185146331534263550 129130164405245006 117730596351576670) (.w4 107034122126560078 107737745052601562 98168454781929194 15976915521047266)) (.seq (.w4 195840276064179934 310261928658933418 352314043335266 202036114332124414) (.w4 206820029310112846 125050908655687410 201081759656384002 142497194496823109)))) (.seq (.seq (.seq (.w4 15692550193226386 211125575295226 67203965369122818 208646528600054802) (.w4 61152511225957938 204141605964416730 185006719342679778 128429007702135950)) (.seq (.w4 203862209788841414 87751995161220771 98309192303707890 133071369208267206) (.w4 203864164085732798 288028927270257390 206113928025279902 128429007702135950))) (.seq (.seq (.w4 183035239244955778 240454433624235510 303642211431683218 199325690285852014) (.w4 95921383904583114 213150828217833318 60315254482083022 206817615472171110)) (.seq (.w4 185145811734695502 81279960537565998 107737508851289814 75790128981543842) (.seq (.w4 62279695185152166 206116028335196902 78328419264993970 95915199166745190) (.w4 109989725227387566 62279300064807018 98026656502974170 133636530892900614)))))) (.seq (.seq (.seq (.seq (.w4 234967466841673414 129690675722000034 206820029236055518 298578500888104418) (.w4 231310297882236498 303648469213579314 71057129051282 298584037189296522)) (.seq (.w4 90431993773528210 308145802487468150 36669097375638306 298574721304696014) (.w4 241294996264162450 202170937495461634 53832624247085730 19070696357430686))) (.seq (.seq (.w4 293085825942487474 26389664368107770 268882740394921942 208652781991823622) (.w4 61153400133589374 137713511460701914 10766501801166154 135464494871151046)) (.seq (.w4 122374989303451518 206820029236055658 125050908605484622 185290015197170478) (.seq (.w4 93383264263638911 101827165677751670 107034122040839066 107737745052601562) (.w4 98168454781929194 15976915521047266 196121751040890590 139548390342333886))))) (.seq (.seq (.seq (.w4 206541530740624862 238908193835259618 198232568495673378 269867207185862210) (.w4 24949640212847282 22307641397151382 184440749858947170 24951349611271298)) (.seq (.w4 252131959907354262 268880880746037998 35396970866873466 141234375400560426) (.w4 122656472818850174 136306140872248726 15975584033348118 184581285587916458))) (.seq (.seq (.w4 100703258642814082 303647180803481078 145318794871117538 132334474077734962) (.w4 185147151984165618 228946201716133478 91835220762628073 108721593166138330)) (.seq (.w4 198411965100660690 321347300258684585 130819895657038578 775888044198931) (.seq (.w4 293376191525357086 185145811875988142 201894066734435942 26531767603863699) (.w4 276200639032790518 228951694990055698 0 0))))))))
def a25 : List (Nat × Nat) := [(1880,105735470138548668766245576075392329032814171200412462801106763823),(927,60452047013440387224444959),(435,3900950314318414758250930361463548685366817587037350705737157916182950308024666021894),(139,103275461627794892190459743305531360563554553425911814),(1505,124526480642729963884273809),(2201,66650267072373597031965898446077674814453003790267035649864605702),(1310,2230311384961133381364498723217502574676828189),(1408,2620643848856420496660984740327622836266328097),(1409,788673067976886414723485213331152289301323524006244834025392019292207),(1962,344185718522475095290963943469),(2084,15895257726548661321452804176026151873431944151047),(1626,77582019789603429595004038911465349123480669273668543425801494208773180162598770719684140559010712600354590812127239)]
noncomputable def s26 := ReplayFast.carry4 6 s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s25,ReplayFast.get4 s25 0) p25).1 a25 = true := by
  simp only [s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : ReplayFast.Good4 f s25) : ReplayFast.Good4 f s26 := ReplayFast.splice4 h ok25

def p26 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.w4 129834076186286441 185145811857903130 274372417256096750 215508031944332642) (.w4 361269050147426 288168423437829342 201188012765680782 293333449233207562)) (.seq (.w4 130819899939948210 117311466774037870 291546887739476506 206116354770935954) (.seq (.w4 201891885080581874 35396910903271082 274372417256096990 185005078645118306) (.w4 26531767603863911 206119477282278902 35396910903271082 274372417256096990)))) (.seq (.seq (.w4 185005078645118306 315748160883696203 104922814849944426 73960692105940522) (.seq (.w4 120122424928044762 323488301815237962 198375552368321098 206679291821755814) (.w4 46942843898763910 153475723593450478 185145820435258998 119985839656899722))) (.seq (.w4 144330694702074774 291539547577847338 67346725941354642 65655990661357954) (.seq (.w4 276201072666807086 153482604278252766 206820029310113122 185284835684849394) (.w4 35399436306158730 21471934196712814 44965638281298638 182894531770651938))))) (.seq (.seq (.seq (.w4 90572662424179854 49895277297602182 204008646721864258 206118841600382618) (.w4 4575460905651814 182894020720263726 127587597722783258 203617607185014558)) (.seq (.w4 152492176056979269 250030020187623090 203580739069478582 198793585756933110) (.seq (.w4 61575853150377486 206116281807477106 287988285067826934 198799469806560034) (.w4 300410716596797902 182897478018995646 238908193834602010 35399436306158738)))) (.seq (.seq (.w4 125051307905975662 303648469213579314 210898925499879239 26388792330489474) (.seq (.w4 225531835943944946 62841648706159750 198934306011553886 61011597548918282) (.w4 206116281807477106 125050908605486838 321381821222065770 26529512808850250))) (.seq (.w4 195845382853952610 127024849819735658 125052549303178978 54255111485563723) (.seq (.w4 48911923198369354 185290015212111158 60451405078503179 125053790477158066) (.w4 185290015197168622 122655541044741815 61717054498735798 104922969587258898)))))) (.seq (.seq (.seq (.seq (.w4 280285702471224874 206820029236057770 71908701804915 16261246757837890) (.w4 300410716608856818 298574721345721790 137576678084518730 185288194319259362)) (.seq (.w4 48907357503952014 73820628905428190 137615345855303714 245939269970493905) (.seq (.w4 297029757066608646 104922969459721930 61574513206038058 206820029307887390) (.w4 124767599677871242 73679560594989307 211886351250557138 214557112129488690)))) (.seq (.seq (.w4 19641944336436950 206113928074699046 125050912950654706 291505004267113926) (.seq (.w4 71603602397202 245942559814779350 61715254907439962 127581735189024362) (.w4 103092089325295034 206820029307887390 206852881438805474 79448560698329329))) (.seq (.w4 26110882221725574 97603704230481398 318984702187866130 293371256640179974) (.seq (.w4 225817403991723734 124769433628776014 193726585138250734 46374408128271754) (.w4 272120063346279942 129869475313159582 272117340337014053 48910235072005638))))) (.seq (.seq (.seq (.w4 72693891364195943 92403895745842530 20622004272172806 200911876404610070) (.seq (.w4 214560363529180694 206819651341325758 124063169110017334 35396970863333190) (.w4 206679291747705270 73821247418604210 198232568599221394 92119847029018074))) (.seq (.w4 88034406629545099 129129250571095642 323493155313225066 185003837354085782) (.seq (.w4 239328026814909958 24146170961923566 16262964538579174 192606543558017778) (.w4 153480370970758586 198656907019621522 81982521688561170 131381291087890958)))) (.seq (.seq (.w4 82404760928977450 64390212197189927 224269016734305926 18933183491049710) (.seq (.w4 122378090272457446 128851460754050742 185289276601470434 121811927678257390) (.w4 61435442189371098 238907764264736718 149364204165994222 206151526182619674))) (.seq (.w4 206113262298402153 186692206090063454 255086871799864870 282958370404631282) (.seq (.w4 42432548332704010 121817090158952458 275779002026755802 238908189540160866) (.w4 81983420310002311 2331 0 0)))))))
def a26 : List (Nat × Nat) := [(311,788671010041636666431212749906974963355489258978961005255136031031327),(1299,2576148304148784671203890636775431),(1446,54736315410823853307009605456468870610878154231424007203288241327793460494367),(1083,41875245946712100276371886853000011807),(1434,54736315410816036557662473687545880853723480378375063495959441787491583229959),(2258,433572402116751668208323622616265974704404604320632885356815406896242256175661063),(1986,56997879630142415165760012730210055851553742422055357301526504293271416717318),(2110,99564777831783259184418707553434415620084041104220806224705495056),(1469,815634659997968459238758052277734733023419600845818561202990310760464),(949,21559379487879898553395307438338562710573104373807),(1427,3703649859661071677426493623397139275688841748461866608713806756665678282908707840007),(922,866184559998826858519036768389335610455107811457114837061947149631494),(921,175111190228537531350820878782868884607835064510824454),(886,168383624706781346523876136726448478680277626988544033),(1314,1059745891752680881490349883436),(1523,169121099193373842378191136829185822970043509382423439021429433293165031649530920165758476172171812282399),(1464,50059263591762331688017217137178256317187384361004),(1697,1952654842308368472236294305292645408001210812937952021928347014268457247681474783613724102107150),(582,27521462339840522689675488632674646198619715436407589558116400)]
noncomputable def s27 := ReplayFast.carry4 6 s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s26,ReplayFast.get4 s26 0) p26).1 a26 = true := by
  simp only [s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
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
  let v : Nat := (if page < 28 then (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then 0x27f64fe89fc93f827ee4fd89fa93f427e64fc89f893f027de4fb89f693ec27d64fa88508f2316442c385788a8f150e29f453c0a7314d229a05320a6214b428f848d082710421fb43e587340e5c1bbc29e052a0a4e12f023c0475089410cc20d840a06da0b440fc81f603d8069409701170220024800c0014 else (if page < 2 then 0x287650e8a1c9438286e50d8a1a9434286650c8a189430285e50b8a16942c285650a8a149428284e5098a12942428465088a109420283e5078a0e941c28365068a0c9418282e5058a0a941428265048a089410281e5038a06940c28165028a049408280e5018a02940428065008a00940027fe4ff89fe93fc else 0x28f651e8a3c947828ee51d8a3a947428e651c8a38947028de51b8a36946c28d651a8a34946828ce5198a32946428c65188a30946028be5178a2e945c28b65168a2c945828ae5158a2a945428a65148a289450289e5138a26944c28965128a249448288e5118a22944428865108a209440287e50f8a1e943c)) else (if page < 5 then (if page < 4 then 0x297652e8a5c94b8296e52d8a5a94b4296652c8a5894b0295e52b8a5694ac295652a8a5494a8294e5298a5294a429465288a5094a0293e5278a4e949c29365268a4c9498292e5258a4a949429265248a489490291e5238a46948c29165228a449488290e5218a42948429065208a40948028fe51f8a3e947c else 0x29f653e8a7c94f829ee53d8a7a94f429e653c8a7894f029de53b8a7694ec29d653a8a7494e829ce5398a7294e429c65388a7094e029be5378a6e94dc29b65368a6c94d829ae5358a6a94d429a65348a6894d0299e5338a6694cc29965328a6494c8298e5318a6294c429865308a6094c0297e52f8a5e94bc) else (if page < 6 then 0x2a7654e8a9c95382a6e54d8a9a95342a6654c8a9895302a5e54b8a96952c2a5654a8a9495282a4e5498a9295242a465488a9095202a3e5478a8e951c2a365468a8c95182a2e5458a8a95142a265448a8895102a1e5438a86950c2a165428a8495082a0e5418a8295042a065408a80950029fe53f8a7e94fc else 0x2af655e8abc95782aee55d8aba95742ae655c8ab895702ade55b8ab6956c2ad655a8ab495682ace5598ab295642ac65588ab095602abe5578aae955c2ab65568aac95582aae5558aaa95542aa65548aa895502a9e5538aa6954c2a965528aa495482a8e5518aa295442a865508aa095402a7e54f8a9e953c))) else (if page < 10 then (if page < 8 then 0x2b7856ecadd15b92b6e56d8ada95b42b6656c8ad895b02b5e56b8ad695ac2b5656a8ad495a82b4e5698ad295a42b465688ad095a02b3e5678ace959c2b365668acc95982b2e5658aca95942b265648ac895902b1e5638ac6958c2b165628ac495882b0e5618ac295842b065608ac095802afe55f8abe957c else (if page < 9 then 0x2bf857ecafd15f92bf057dcafb15f52be857ccaf915f12be057bcaf715ed2bd857acaf515e92bd0579caf315e52bc8578caf115e12bc0577caef15dd2bb8576caed15d92bb0575caeb15d52ba8574cae915d12ba0573cae715cd2b98572cae515c92b90571cae315c52b88570cae115c12b8056fcadf15bd else 0x2c7858ecb1d16392c7058dcb1b16352c6858ccb1916312c6058bcb17162d2c5858acb1516292c50589cb1316252c48588cb1116212c40587cb0f161d2c38586cb0d16192c30585cb0b16152c28584cb0916112c20583cb07160d2c18582cb0516092c10581cb0316052c08580cb0116012c0057fcaff15fd)) else (if page < 12 then (if page < 11 then 0x2cf859ecb3d16792cf059dcb3b16752ce859ccb3916712ce059bcb37166d2cd859acb3516692cd0599cb3316652cc8598cb3116612cc0597cb2f165d2cb8596cb2d16592cb0595cb2b16552ca8594cb2916512ca0593cb27164d2c98592cb2516492c90591cb2316452c88590cb2116412c8058fcb1f163d else 0x2d785aecb5d16b92d705adcb5b16b52d685accb5916b12d605abcb5716ad2d585aacb5516a92d505a9cb5316a52d485a8cb5116a12d405a7cb4f169d2d385a6cb4d16992d305a5cb4b16952d285a4cb4916912d205a3cb47168d2d185a2cb4516892d105a1cb4316852d085a0cb4116812d0059fcb3f167d) else (if page < 13 then 0x2df85becb7d16f92df05bdcb7b16f52de85bccb7916f12de05bbcb7716ed2dd85bacb7516e92dd05b9cb7316e52dc85b8cb7116e12dc05b7cb6f16dd2db85b6cb6d16d92db05b5cb6b16d52da85b4cb6916d12da05b3cb6716cd2d985b2cb6516c92d905b1cb6316c52d885b0cb6116c12d805afcb5f16bd else 0x2e785cecb9d17392e705cdcb9b17352e685cccb9917312e605cbcb97172d2e585cacb9517292e505c9cb9317252e485c8cb9117212e405c7cb8f171d2e385c6cb8d17192e305c5cb8b17152e285c4cb8917112e205c3cb87170d2e185c2cb8517092e105c1cb8317052e085c0cb8117012e005bfcb7f16fd)))) else (if page < 21 then (if page < 17 then (if page < 15 then 0x2ef85decbbd17792ef05ddcbbb17752ee85dccbb917712ee05dbcbb7176d2ed85dacbb517692ed05d9cbb317652ec85d8cbb117612ec05d7cbaf175d2eb85d6cbad17592eb05d5cbab17552ea85d4cba917512ea05d3cba7174d2e985d2cba517492e905d1cba317452e885d0cba117412e805cfcb9f173d else (if page < 16 then 0x2f785eecbdd17b92f705edcbdb17b52f685eccbd917b12f605ebcbd717ad2f585eacbd517a92f505e9cbd317a52f485e8cbd117a12f405e7cbcf179d2f385e6cbcd17992f305e5cbcb17952f285e4cbc917912f205e3cbc7178d2f185e2cbc517892f105e1cbc317852f085e0cbc117812f005dfcbbf177d else 0x2ff85fecbfd17f92ff05fdcbfb17f52fe85fccbf917f12fe05fbcbf717ed2fd85facbf517e92fd05f9cbf317e52fc85f8cbf117e12fc05f7cbef17dd2fb85f6cbed17d92fb05f5cbeb17d52fa85f4cbe917d12fa05f3cbe717cd2f985f2cbe517c92f905f1cbe317c52f885f0cbe117c12f805efcbdf17bd)) else (if page < 19 then (if page < 18 then 0x307860ecc1d1839307060dcc1b1835306860ccc191831306060bcc17182d305860acc1518293050609cc1318253048608cc1118213040607cc0f181d3038606cc0d18193030605cc0b18153028604cc0918113020603cc07180d3018602cc0518093010601cc0318053008600cc01180130005ffcbff17fd else 0x30f861ecc3d187930f061dcc3b187530e861ccc39187130e061bcc37186d30d861acc35186930d0619cc33186530c8618cc31186130c0617cc2f185d30b8616cc2d185930b0615cc2b185530a8614cc29185130a0613cc27184d3098612cc2518493090611cc2318453088610cc211841308060fcc1f183d) else (if page < 20 then 0x317862ecc5d18b9317062dcc5b18b5316862ccc5918b1316062bcc5718ad315862acc5518a93150629cc5318a53148628cc5118a13140627cc4f189d3138626cc4d18993130625cc4b18953128624cc4918913120623cc47188d3118622cc4518893110621cc4318853108620cc411881310061fcc3f187d else 0x31f863ecc7d18f931f063dcc7b18f531e863ccc7918f131e063bcc7718ed31d863acc7518e931d0639cc7318e531c8638cc7118e131c0637cc6f18dd31b8636cc6d18d931b0635cc6b18d531a8634cc6918d131a0633cc6718cd3198632cc6518c93190631cc6318c53188630cc6118c1318062fcc5f18bd))) else (if page < 24 then (if page < 22 then 0x327864ecc9d1939327064dcc9b1935326864ccc991931326064bcc97192d325864acc9519293250649cc9319253248648cc9119213240647cc8f191d3238646cc8d19193230645cc8b19153228644cc8919113220643cc87190d3218642cc8519093210641cc8319053208640cc811901320063fcc7f18fd else (if page < 23 then 0x32f865eccbd197932f065dccbb197532e865cccb9197132e065bccb7196d32d865accb5196932d0659ccb3196532c8658ccb1196132c0657ccaf195d32b8656ccad195932b0655ccab195532a8654cca9195132a0653cca7194d3298652cca519493290651cca319453288650cca11941328064fcc9f193d else 0x337866eccdd19b9337066dccdb19b5336866cccd919b1336066bccd719ad335866accd519a93350669ccd319a53348668ccd119a13340667cccf199d3338666cccd19993330665cccb19953328664ccc919913320663ccc7198d3318662ccc519893310661ccc319853308660ccc11981330065fccbf197d)) else (if page < 26 then (if page < 25 then 0x33f867eccfd19f933f067dccfb19f533e867cccf919f133e067bccf719ed33d867accf519e933d0679ccf319e533c8678ccf119e133c0677ccef19dd33b8676cced19d933b0675cceb19d533a8674cce919d133a0673cce719cd3398672cce519c93390671cce319c53388670cce119c1338066fccdf19bd else 0x347868ecd1d1a39347068dcd1b1a35346868ccd191a31346068bcd171a2d345868acd151a293450689cd131a253448688cd111a213440687cd0f1a1d3438686cd0d1a193430685cd0b1a153428684cd091a113420683cd071a0d3418682cd051a093410681cd031a053408680cd011a01340067fccff19fd) else (if page < 27 then 0x34f869ecd3d1a7934f069dcd3b1a7534e869ccd391a7134e069bcd371a6d34d869acd351a6934d0699cd331a6534c8698cd311a6134c0697cd2f1a5d34b8696cd2d1a5934b0695cd2b1a5534a8694cd291a5134a0693cd271a4d3498692cd251a493490691cd231a453488690cd211a41348068fcd1f1a3d else 0x35786aecd5d1ab935706adcd5b1ab535686accd591ab135606abcd571aad35586aacd551aa935506a9cd531aa535486a8cd511aa135406a7cd4f1a9d35386a6cd4d1a9935306a5cd4b1a9535286a4cd491a9135206a3cd471a8d35186a2cd451a8935106a1cd431a8535086a0cd411a81350069fcd3f1a7d))))) else (if page < 42 then (if page < 35 then (if page < 31 then (if page < 29 then 0x35fc6bf4d7e1afb35f46be4d7c1af735ea6bccd791af135e06bbcd771aed35d86bacd751ae935d06b9cd731ae535c86b8cd711ae135c06b7cd6f1add35b86b6cd6d1ad935b06b5cd6b1ad535a86b4cd691ad135a06b3cd671acd35986b2cd651ac935906b1cd631ac535886b0cd611ac135806afcd5f1abd else (if page < 30 then 0x367c6cf4d9e1b3b36746ce4d9c1b37366c6cd4d9a1b3336646cc4d981b2f365c6cb4d961b2b36546ca4d941b27364c6c94d921b2336446c84d901b1f363c6c74d8e1b1b36346c64d8c1b17362c6c54d8a1b1336246c44d881b0f361c6c34d861b0b36146c24d841b07360c6c14d821b0336046c04d801aff else 0x36fc6df4dbe1b7b36f46de4dbc1b7736ec6dd4dba1b7336e46dc4db81b6f36dc6db4db61b6b36d46da4db41b6736cc6d94db21b6336c46d84db01b5f36bc6d74dae1b5b36b46d64dac1b5736ac6d54daa1b5336a46d44da81b4f369c6d34da61b4b36946d24da41b47368c6d14da21b4336846d04da01b3f)) else (if page < 33 then (if page < 32 then 0x377c6ef4dde1bbb37746ee4ddc1bb7376c6ed4dda1bb337646ec4dd81baf375c6eb4dd61bab37546ea4dd41ba7374c6e94dd21ba337446e84dd01b9f373c6e74dce1b9b37346e64dcc1b97372c6e54dca1b9337246e44dc81b8f371c6e34dc61b8b37146e24dc41b87370c6e14dc21b8337046e04dc01b7f else 0x37fc6ff4dfe1bfb37f46fe4dfc1bf737ec6fd4dfa1bf337e46fc4df81bef37dc6fb4df61beb37d46fa4df41be737cc6f94df21be337c46f84df01bdf37bc6f74dee1bdb37b46f64dec1bd737ac6f54dea1bd337a46f44de81bcf379c6f34de61bcb37946f24de41bc7378c6f14de21bc337846f04de01bbf) else (if page < 34 then 0x387e70f8e1e9c3c387670e8e1c9c38386c70d4e1a1c33386470c4e181c2f385c70b4e161c2b385470a4e141c27384c7094e121c2338447084e101c1f383c7074e0e1c1b38347064e0c1c17382c7054e0a1c1338247044e081c0f381c7034e061c0b38147024e041c07380c7014e021c0338047004e001bff else 0x38fe71f8e3e9c7c38f671e8e3c9c7838ee71d8e3a9c7438e671c8e389c7038de71b8e369c6c38d671a8e349c6838ce7198e329c6438c67188e309c6038be7178e2e9c5c38b67168e2c9c5838ae7158e2a9c5438a67148e289c50389e7138e269c4c38967128e249c48388e7118e229c4438867108e209c40))) else (if page < 38 then (if page < 36 then 0x397e72f8e5e9cbc397672e8e5c9cb8396e72d8e5a9cb4396672c8e589cb0395e72b8e569cac395672a8e549ca8394e7298e529ca439467288e509ca0393e7278e4e9c9c39367268e4c9c98392e7258e4a9c9439267248e489c90391e7238e469c8c39167228e449c88390e7218e429c8439067208e409c80 else (if page < 37 then 0x3a0073fce7f1cfd39f873ece7d1cf939f073dce7b1cf539e873cce791cf139e073bce771ced39d873ace751ce939d0739ce731ce539c8738ce711ce139c0737ce6f1cdc39b67368e6c9cd839ae7358e6a9cd439a67348e689cd0399e7338e669ccc39967328e649cc8398e7318e629cc439867308e609cc0 else 0x3a8a7510ea19d423a827500e9f9d3e3a7a74f0e9d9d3a3a7274e0e9b9d363a6a74d0e999d323a6274c0e979d2e3a5a74b0e951d293a4a7490e919d223a427480e8f9d1e3a3a7470e8d9d1a3a327460e8b9d163a2a7450e899d123a227440e879d0e3a18742ce851d093a10741ce831d053a08740ce811d01)) else (if page < 40 then (if page < 39 then 0x3b10761cec31d853b08760cec11d813b0075fcebf1d7d3af875e8ebc9d783aee75d8eba9d743ae675c8eb89d703ade75b8eb69d6c3ad675a8eb49d683ace7598eb29d643ac67588eb09d603abe7574eae1d5b3ab47564eac1d573aac7554eaa1d533aa47544ea81d4f3a9c7534ea59d4a3a927520ea39d46 else 0x3b9a7730ee59dca3b927720ee39dc63b88770cee09dc03b7e76f8ede9dbc3b7676e8edc9db83b6e76d8eda9db43b6676c8ed89dae3b5a76b0ed59daa3b5276a0ed39da63b4a7690ed19da23b40767cecf1d9d3b38766cecd1d993b30765cecb1d953b28764cec91d913b20763cec71d8d3b18762cec51d89) else (if page < 41 then 0x3c267848f089e103c1e7838f069e0c3c167828f049e083c0e7818f029e043c067808f009e003bfe77f4efe1dfb3bf477e4efc1df73bec77d4efa1df33be477c4ef81def3bdc77b0ef59dea3bd0779cef31de33bc47784ef01ddf3bbc7774eee1ddb3bb47764eec1dd73bac7750ee99dd23ba27740ee79dce else 0x3cb0795cf2b1e553ca67948f289e503c9e7938f269e4c3c967928f239e463c8a7910f219e423c827900f1f9e3e3c7a78f0f1d9e3a3c7278e0f1b9e363c6a78d0f199e313c6078bcf171e2c3c5678a8f149e283c4e7898f129e243c467888f109e203c3e7878f0e9e1c3c367868f0c9e183c2e7858f0a9e14)))) else (if page < 49 then (if page < 45 then (if page < 43 then 0x3d327a60f4b9e963d2a7a50f499e923d227a40f479e8e3d1a7a2cf451e893d107a1cf431e853d087a0cf411e813d0079fcf3f1e7d3cf879ecf3d1e793cf079dcf3b1e753ce879ccf391e713ce079bcf371e6d3cd879acf351e693cd0799cf331e653cc8798cf311e613cc0797cf2f1e5d3cb8796cf2d1e59 else (if page < 44 then 0x3db47b64f6b9ed63daa7b50f699ed23da27b40f679ece3d9a7b30f659eca3d927b20f639ec63d8a7b10f619ec23d827b00f5f9ebe3d7a7af0f5d9eba3d727ae0f5b9eb63d6a7ad0f599eb23d627ac0f579eae3d5a7ab0f559eaa3d527aa0f539ea63d4a7a90f519ea23d427a80f4f9e9e3d3a7a70f4d9e9a else 0x3e3c7c74f8e1f1b3e347c64f8c1f173e2c7c54f8a1f133e247c40f879f0e3e1a7c30f851f093e107c1cf831f053e087c0cf811f013e007bfcf7f1efd3df87becf7d1ef93df07bdcf7a9ef43de67bc8f789ef03dde7bb8f769eec3dd67ba8f749ee83dce7b98f721ee33dc47b84f701edf3dbc7b74f6e1edb)) else (if page < 47 then (if page < 46 then 0x3ebc7d74fae1f5b3eb47d64fac1f573eac7d54faa1f533ea47d44fa81f4f3e9c7d34fa61f4b3e947d24fa41f473e8c7d14fa21f433e847d04fa01f3f3e7c7cf4f9e1f3b3e747ce4f9c1f373e6c7cd4f9a1f333e647cc4f981f2f3e5c7cb4f961f2b3e547ca4f941f273e4c7c94f921f233e447c84f901f1f else 0x3f3e7e78fce9f9c3f367e68fcc9f983f2e7e58fca9f943f267e48fc89f903f1e7e38fc69f8c3f167e28fc49f883f0e7e18fc29f843f067e08fc09f803efe7df8fbe9f7c3ef67de8fbc9f783eee7dd8fba9f743ee67dc8fb89f703ede7db8fb61f6b3ed47da4fb41f673ecc7d94fb21f633ec47d84fb01f5f) else (if page < 48 then 0x3fca7f90ff19fe23fc07f7cfef1fdd3fb87f6cfed1fd93fb07f58fea9fd33fa47f44fe81fcf3f9c7f34fe61fc93f907f18fe29fc43f867f08fe09fc03f7e7ef8fde9fbc3f767ee8fdc9fb83f6e7ed8fda9fb43f667ec8fd89fb03f5e7eb8fd69fac3f567ea8fd49fa83f4e7e98fd29fa43f467e88fd09fa0 else 0x404e8099012a02440468089010a020403e807900ea01c4036806900ca018402e805900aa01440268045008200f401c8035005a00a40128021003a006400a8011001a00240028000fff9ffe3ffa7ff0ffd9ffa3ff27fe0ffb9ff63fea7fd0ff99ff23fe27fc0ff79fee3fda7fb0ff59fea3fd27fa0ff39fe6))) else (if page < 53 then (if page < 51 then (if page < 50 then 0x40de81b9036a06c40d681a9034a06740cc8191031a06240c2818102f205d40b8816902ca05840ae815902aa05440a68149028a050409e8139026a04c40968129024a048408e8119022a04340848105020203f407a80f101da03a407280e101ba036406a80c9018a030405e80b9016a02c405680a9014a028 else 0x417882ed05d20b9417082d905aa0b4416682c9058a0ae415a82b1055a0a94150829505220a341448285050209f413c827504e209b4134826104ba0964128824d04920914120823d047208d4118822d04520894110821d04320854106820503fa07e40fa81f103da07a40f281e103ba07640ea81d10392071) else (if page < 52 then 0x420c841508221024202840107fa0fe41fa83f107da0fa41f283e107ba0f641ea83d1079a0f241e283c107720ed41d883ad07520e941d0839d072a0e441c6838507020df41bc837506e20db41b4836106ba0d641aa8351069a0d141a0833d066a0cc4196832506420c7418c830d06120c1418082fd05f20bd else 0x429c85310a5a14a4290851d0a321454288850d0a12141428084f909ea13c427684e909ca138426c84d509a2133426284c1097a12e425a84b1095a12a425284a1093a126424a8491091a1224242848108fa11d4238846d08d21194230845d08b211542268449088a110421e8439086a10b421484250842107)) else (if page < 55 then (if page < 54 then 0x435686990d221a2434086790cea19c433686690cca198432c86550ca2193431e86390c6a18c431686290c42183430486050bfa17e42f885ed0bd217942f085dd0ba217342e285b90b6a16b42d485a50b4216742cc85950b2216342c485810af215d42b885690aca15842ae85590aaa15342a485450a8214f else 0x472ca8dd43fa25c5186acd115e252a45f0a67d3bda60e55448cad589286c5494a3411f2256e50fa8a9154e2b0b5270a7254b52a474aaeacf150fa2e056a6aced319a86e54369f0d565290b52aaad2d48926374c98a3d554429b45362a5255aba7134bc48c014a9a8fd4d06a7ed1f72b5a56b687450dd21ad) else (if page < 56 then 0x55e8a7b51a82a354a328e75248293048beac554a2a23c4eca97b924da29d559e8ab917e255f5052946944e250d4ee6a61d251a972492e987d45fa87b4884a9cd279a3c74962a4ad254a9d6516aa7dd4152901524c8d6956da3b050b69275182226a5626a2051da2adf552694f12c12a914678a821427a833 else 0x917545c27cf50149ce52c6a5b04b629ea92e627d454aaa765574a7b14ca49ef5395234e5476a7053cba73555609fe115123ca4b6ca5bd4f3a813460aa70153523b2484693e1293a3424be09d5944f2528552e9ccd45d24934f3e8b0d4faa9dc4f528d19393a543))))))
  (v >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := outDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet) i)
noncomputable def outRhs (i : Nat) : Nat :=
  let r := outRef i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r)
  else if r<8727 then prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet) (r-5054)) else get4 s27 (r-8727)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg1 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg2 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg3 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg4 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg5 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg6 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg7 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg8 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg9 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg10 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg11 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg12 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg13 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg14 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg15 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg16 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg17 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg18 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg19 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg20 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg21 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg22 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg23 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg24 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg25 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg26 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg27 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg28 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg29 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg30 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg31 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg32 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg33 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg34 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg35 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg36 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg37 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg38 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg39 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg40 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg41 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg42 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg43 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg44 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg45 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg46 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg47 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg48 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg49 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg50 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg51 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg52 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg53 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg54 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg55 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg56 : ∀ i : Fin 55, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outEq (i : Nat) (hi : i<3639) : wantedMask i=outRhs i := by
  by_cases he0_28 : i<1792
  · by_cases he0_14 : i<896
    · by_cases he0_7 : i<448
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
        · by_cases he3_5 : i<320
          · by_cases he3_4 : i<256
            · have h := outPg3 ⟨i-192,by omega⟩
              rw [show 192+(i-192)=i by omega] at h
              exact h
            · have h := outPg4 ⟨i-256,by omega⟩
              rw [show 256+(i-256)=i by omega] at h
              exact h
          · by_cases he5_6 : i<384
            · have h := outPg5 ⟨i-320,by omega⟩
              rw [show 320+(i-320)=i by omega] at h
              exact h
            · have h := outPg6 ⟨i-384,by omega⟩
              rw [show 384+(i-384)=i by omega] at h
              exact h
      · by_cases he7_10 : i<640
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
            · have h := outPg13 ⟨i-832,by omega⟩
              rw [show 832+(i-832)=i by omega] at h
              exact h
    · by_cases he14_21 : i<1344
      · by_cases he14_17 : i<1088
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
      · by_cases he21_24 : i<1536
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
            · have h := outPg27 ⟨i-1728,by omega⟩
              rw [show 1728+(i-1728)=i by omega] at h
              exact h
  · by_cases he28_42 : i<2688
    · by_cases he28_35 : i<2240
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
            · have h := outPg34 ⟨i-2176,by omega⟩
              rw [show 2176+(i-2176)=i by omega] at h
              exact h
      · by_cases he35_38 : i<2432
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
    · by_cases he42_49 : i<3136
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
      · by_cases he49_53 : i<3392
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
            · have h := outPg56 ⟨i-3584,by omega⟩
              rw [show 3584+(i-3584)=i by omega] at h
              exact h

end CollectiveLeaf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  unfold OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2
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
