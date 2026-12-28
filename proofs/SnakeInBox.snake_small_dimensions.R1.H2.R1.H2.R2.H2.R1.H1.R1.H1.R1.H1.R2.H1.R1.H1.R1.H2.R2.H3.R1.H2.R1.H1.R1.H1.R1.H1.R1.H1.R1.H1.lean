import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  let v : Nat := (if page < 25 then (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then 0x3fc0e8039c0e603700da03640d703580d503500d303480d103400ce032c0c602e40b202c40af02b80a702880a1026809502500930248091024008d022c089022006f01b406c01a0067018c062018405f017805c0154054013c04b012404600b802d00ac024006c01a00640180058014 else (if page < 2 then 0x7001a5066819806541930644190063c18e063418c062c186060c182060417705b816d05b016b059015f055c14d05141440508141050013f04f813d04ec13a04e413804dc13604d413404c413004bc12e04b412c04a412704901230468119043410b0428109042010504101030404100 else 0x9a826909a0264098c262096c25909602520924243090423c08ec23a08e423808d823408c022f088021c086c2190860216083820d082c20a080c202080420007f81fd07e81f907e01f707d01f107bc1ee07b41ec07ac1ea079c1e507901e307881d2072c1ca07241c8071c1c6070c1c2)) else (if page < 4 then 0xc943240c503130c143040c0c3020c043000bf82fd0bf02fb0be82f90bdc2f60bd42f20bc42eb0ba02e60b5c2d30b442cd0b302cb0b282c90b202c70b182c50afc2b80ad42b20ac42b00abc2ae0ab42ac0aa42a60a942a40a8c2a10a8029f0a7829d0a582950a4c27809c026f09b826d else (if page < 5 then 0xfec3fa0fe43f80fdc3f60fd43f20fc43da0f5c3d60f4c3cf0f383cd0f303cb0f283c90f203c60f083c10f003bd0ee43b80ed43b40ecc3b20ec43ac0ea839e0e643980e5038a0e243880e1c3860de43780ddc3760dd43700db436c0da83690da03620d8435f0d7834e0d3433d0cd0327 else 0x1268498125c4961254494124c492123848c1224488120c47e11f447c11ec47a11e447811d847511d0473116c45a1150451114044e113444c112c44a11244481110443110844010f843b10e843910e043610d443410c842f10b042b108041e107041b105c416103040b102840910203fc))) else (if page < 9 then (if page < 7 then 0x1484520147c51e147451c146c51914605171458514144c512143c50e143450c142c50a1424508141c5061414504140c4ed13b04eb13a84e913a04e613904e213844d913544d4134c4cb13084c113004bf12f84bd12f04bb12e84b912e04b612d04b312c84af12b84a612884a1128049b else (if page < 8 then 0x170c5c216ec5b616d45b416cc5b216c45b016bc5ad16b05aa16a45a8168c5a216845a0166c590163c582160458015fc57e15f057815dc57615d056d15b056b15a85671594564158c561158055f157855d153c54e153454c1518541150053f14f853d14f053b14e853914e0537148c522 else 0x193464c1928649191c63c18ec63318c863118c062f18b862a18a4628189c625188861e185c613184060e183460c182c60a182060118005ff17f85fd17f05fb17e85f917e05f717d45f417cc5f217b85ed17a85e917945e4177c5de17745d8175c5d517485d117405cf17205c717145c4)) else (if page < 10 then 0x1ba06e71b986e51b906d91b486d11b346cc1b2c6ca1b006bf1af86bd1aec6ba1ae46b81adc6b61ad46b41acc6b21ac46aa1aa06a41a8869a1a586951a486891a206841a0c67c19cc67219b866a19a066619946631984660197c65d196c65a1964658195c6561954654194c652194464f else (if page < 11 then 0x1e187851e107831e087811e0077f1df877d1de47761dd07701d847601d7c75e1d647561d507461d0c7421d047401cfc7381cdc7351ccc7321cbc7291c987241c8c7221c8071d1c7071b1c687191c587151c507131c487111c287091c1c7051c107011bf86fb1bc86f11bc06ef1bb86ed else 0x201c806201480220047fe1ff47fc1fec7fa1fe47f81fdc7f61fd47f41fcc7f21fc47ec1fac7e61f907e21f747dc1f6c7da1f647d71f587d31f487d11f407cf1f387cd1f307ca1f207c61f147c41f0c7be1ef47bc1eec7ba1ee47ae1e987971e507921e447901e3c78e1e3478b1e20787)))) else (if page < 18 then (if page < 15 then (if page < 13 then 0x232c8be22f48bc22ec8b622b48ac22ac8aa22a48a822688992260897225889522508932248890223c88e223488c222c8862214884220888121c887121bc864218085f215c856214c8522128848211c846211483920d883520d082b20a8829209c82620948242088821207c81c202c809 else (if page < 14 then 0x256c95925609572558954254094f253894d250493d24bc92e24b492c24ac92a247891d247091b24689192460917245891524509132448908241490223ec8fa23e48f823dc8f623c08ef23b48ec23ac8ea23a48e823948e4238c8e223688d923608d623548d4234c8d2233c8ce23348cc else 0x27b09eb27909e327889e127809df27789dd27709db27689d927589d527509d027349c926e49b626d49b026b49aa26a49a5268099f267899d267099b2668998265c9962654994264c98f261c97e25f497c25ec97a25d497325c897125bc96e25b496c25ac96a2598965259095e257495c)) else (if page < 16 then 0x29a0a672998a64298ca622984a60297ca5c296ca5a2964a582944a50293ca4d2928a48291ca462914a44290ca422904a4028fca3e28f4a3c28e8a3928dca3628d4a3428cca3228c4a3028bca2e28b0a29286ca182848a112840a0f2838a0d2830a0a2824a08281ca06280c9f427bc9ed else (if page < 17 then 0x34e0d1333d4cf133bccee3358cd53350ccf32acca32c88b212c80b1d2c70b1b2c68b132c38b092c0caf82bdcaf62bc4abb2a3ca8e2a34a8c2a2ca8a2a1ca862a14a842a0ca822a04a8029fca7e29f4a7c29eca7a29e4a7829dca7529d0a7329c8a7129c0a6f29b8a6d29b0a6b29a8a69 else 0x3d10f433d08f3f3cf4f3c3cecf383cd8f353cd0f333cc0f2f3cb8f2d3ca8f253c90f233c80f1f3c78f1b3c68f193c58f153c50ef93be0ef43bc8ef13bb0ee73b7ceda3b5ced63b54dcd3730dcb3720dc63714dbb36d8da8369cda63684d653590d603578d5d355cd523508d3f34f8d3d))) else (if page < 21 then (if page < 19 then 0x445d10a43f90f343b90e443350c342e90b442c10ac42a90a14281058415904f413904d4125044410d04240fd03d40f103b40e103740d9019406101740510124044ff63fd4ff13fc0fef3fb8fe93f3cfcb3f24fc83f0cfbe3e8cf9f3e74f9c3e58f703dbcf6e3dacf693da0f613d6cf51 else (if page < 20 then 0x4ee93b64ec53ac4ea13a44e8939d4e7139a4e5d3944e4538d4ded3704da93604d493444cdd3304c9d3224c793144c192f84b9d2d64b192b94ad12a74a8d2974a1d27749a92644961251491924148e121f483d1fe47b91df47451c546dd1a84681197462517b45b115e454114944c5124 else 0x50dd43650d543450cd43150c142f50b942c50ad42a50a142750994245089421508141f506d41a5065418505941550514135045410503d40e503540b5029409502140750154014ff93f84fdd3f64fd53f44fcd3f24fc53f04fbd3ee4fb53ec4fad3e74f993e54f8d3e24f853e04f793dd)) else (if page < 23 then (if page < 22 then 0x522d48a52254875219484520d482520547f51f947d51f147b51e947951e147751d947551c947151c146e51a94655185460517945c516d45a5165458515d4565155454514d4525145450513d44e513544c512d44a5125448511d44651154445109441510143f50f943c50ed43a50e5438 else 0x53f94fd53ed4fa53dd4f553bd4ed53b14eb53a94e953a14df53754dc53654d8535d4cf53394cd53294c653154c4530d4c253054c052fd4bc52e94b952d94b452cd4b252c54b052bd4ae52b54ac52ad4aa52a54a8529d4a652954a1527549c526d49a5265497524d4925245490523948c) else (if page < 24 then 0x574d5d1573d5ce571d5c657155c256fd5b956e15b656d15a9568959f567559c5669599565d595561957f55ed57555c557055bd5665585560557555a5559555554d552553554c552d54254f953954e153754c152f54b552c54a9523548951d546d51a5465515544150f543550c5419501 else 0x5a296895a1d68259fd67859d967359c166f59b966d59b1669598d660597d65e5969659596165659516535949651593d64e5915644590d64158fd63958b962d58b162b58956235885614584d611584160f583960b582560158015fe57e55f557c55ed57a95e857995e357855dd57695d4))))) else (if page < 38 then (if page < 31 then (if page < 28 then (if page < 26 then 0x5d9d7665d957645d8d7625d857605d6d75a5d5d74e5d357455d0d73d5cf17385cd172e5cb572b5ca57265c8d7215c7d7165c5570d5c3170a5c257055c016ff5bf56f45bc56e55b8d6de5b656d65b556d05b3d6c85b116c25ac96ad5a9d6a65a956a25a856a05a7569a5a656975a3d68d else (if page < 27 then 0x614184c6125848611d83960d183260c582c606580e602d80860198005ffd7fb5fbd7eb5fa57e75f997e55f917e15f6d7d95f557d35f457c65f0d7bf5ed57b45ecd7af5e9179c5e6d79a5e617975e597955e497905e3d7885e1d7845e0d7825de97775dd57735dc176e5db576c5da9769 else 0x64c192c64a5928649591e6469918645d910643190b642990163fd8fd63f18fa63d18f163c18ed63a58e4638d8e163758db63518d063258be62e58b762b98ad62b18a762998a462898a1628189e627589c6269890623588a621d885621188161fd87261bd86d616d85a615d8566155852)) else (if page < 29 then 0x68dda3268bda2d6891a21687da1b684da0067f59fa67b59e967919d467419c9671d9c567119bd66d99b566d19ae66a99a866999a466899a1667999c666999966619966651993664198565fd97b65d597065ad9676585960657d95a65659566551953654994f651593d64f193564cd932 else (if page < 30 then 0x6db9b666d8db606d79b5d6d71b396cc9b296c89b1f6c79b1a6c59b126c3db056c05b006bf9af96bcdaf06badae96ba1ae76b95ae36b5dad66b3dacc6ad9aa36a89a9a6a5da906a29a856a0da7869d9a7069ada68698da61697da5d696da5a6965a56694da52693da4c6915a3c68eda38 else 0x7159c497121c477115c44710dc4270d9c3570cdc3270c5c2e70a9c257091c1f7071c167049c10703dc0e7035c0a7021c076ff9bfd6fe9bf86fcdbf16f99be56f8dbdd6f6dbda6f65bd56f4dbcf6f21bc26efdbbe6ef5bb96ed5bb46ec5bac6eadba76e4db8d6e31b816de5b756dd1b71))) else (if page < 34 then (if page < 32 then 0x74a5d26748dd217481d1a745dd137449d0e741dd067409d0073f1cf773d9cf373c5cef7391ce37389ce07371cda7361cd47349ccd7325cc57311cc37305cb872d9cb572d1cb372c9cb172adca9727dc9d7271c967249c857209c817201c7671cdc7071bdc6c7189c617175c5c716dc57 else (if page < 33 then 0x7825e087819e0277f1dfb77e9df977d9df377bddec77a5de67789de1777ddde7771ddb7765dd0773ddbf76f1dbb76e1db676d5db176c1daa7699da37689da17675d9a7641d8e7635d8175fdd7b75d5d7475bdd6d75b1d6b759dd667595d63756dd517541d457509d3f74edd3974d9d32 else 0x7bc9ef17bc1ee87b85edd7b71edb7b69ed87b5ded67b55ed37b41ecc7b29ec57addeb57ad1eb37ac5eae7aa9ea07a6de997a5de967a45e8f7a39e897a21e867a15e847a0de8179fde7e79ede7479ade6a7999e62793de4d7931e497905e3e78f1e2f7885e207875e1a7859e157839e0a)) else (if page < 36 then (if page < 35 then 0x7e59f927e45f8b7e29f897e21f877e19f827e05f7f7df1f797dddf757dc5f6b7d9df627d79f5d7d59f557d4df517d31f4b7d25f487d1df467d09f407cf5f3c7ce5f337cc1f2f7cb1f2b7ca5f287c99f247c8df207c6df197c5df147c45f0f7c39f0a7c25f087c1df067c11f017bd1ef3 else 0x810e042810603e80f603680d603380ca02f80b602c80aa027809a0248076010803e00d803200a8022007801a005800e0018001fff7ff9ffd7fe9ff77fcdff07fa1fe77f99fe37f89fdf7f71fd97f61fd27f41fcd7f21fb97ed9fb57ecdfb27ec5fb07ebdfa97e99fa47e81f9c7e69f97) else (if page < 37 then 0x8562150853212f84b612a84a21228476115844e112841e106840610083fe0fe83ca0ea839a0e283620d583520d2833e0ca83260c8831e0be82c60ad82a60a8829a0a2827609c826a0988252092823608281ea07681d607381c606e81b205f817605b815e055814204e812e0478116044 else 0x89c626b89aa26989a2266896e253894a24d8932244890e242890623188a6225888e222887e21e887621c88622178856212884220e883620b882a2098822207880a1fe87aa1d187161ba86e61b686d21b086ba1ab86aa1a986961a48686199864e190863218b860a17985e216f85ae15d)))) else (if page < 44 then (if page < 41 then (if page < 39 then 0x8f123c28ee23b78eda3b48ec63b08ebe3ab8ea63a88e9e3a48e8e3a18e8239f8e7639c8e6e3998e5e3948e4a3908e3a3858e0a3818dde3748dce3718d8e3608d563548d2a3398c523108bee2ef8b9a2dd8b6a2ce8b362c08ad62b48abe29a8a5a2908a3a2858a0a27f89f227b89da273 else (if page < 40 then 0x91a64679192463918a461918245f917a45b916a4599162457915a455914a44d912a4499122446911244390d643190ae423908a420906e417905640f901e40590064008ff63f98fe23f78fda3f48fc23ee8fb63ec8fae3ea8fa63e78f9a3e48f8e3e28f823dd8f723db8f6a3d38f3e3c9 else 0x962e57e95ae569959e564957e55d957255a955a5559552551954254e953654c9522543950a53c94e253694d253394c2525946a514944a510943e50893ea4f993e24f693be4db934e4c092e64b692ba4ac92aa4a9928249b926a493924248e923648a9226484920247f91ee47791ca46d)) else (if page < 42 then 0x995e652994664f993a64c992e64a990a64198fe63e98f663b98d262d989e625988660a982660697f65fa97da5f497ce5f297c65eb978a5e1977a5dd976e5d197325cb972a5c997225c7971a5c297025bf96e25ae96b25a9969e5a6968e5a1968259f967a59c96665989656590963658c else (if page < 43 then 0x9d067409cfe7359cce7329cc272d9ca67249c8a7219c8271f9c727199c5e7149c467109c3e70e9c3270b9c267089c1e7049c026ff9bfa6fd9bea6f79bd66f29bc66ec9baa6e79b926df9b6e6da9b666d79b466cc9aea6b19aa26a79a9269c9a566929a4668f9a2e68699ea67799aa667 else 0xa0c682fa08e822a0768199fda7f59fca7ea9fa67e49f8a7de9f767d79f5a7d49f4e7d29f3e7cd9f2a7c89f1e7c59f0e7c09eea7b59eca7b19eba7aa9ea27a79e9a7a19e7a79c9e4a78f9e3a78b9e127799de27779dbe7689d9e7629d7e75d9d6e7559d527529d3674c9d2a7489d1e743))) else (if page < 47 then (if page < 45 then 0xa4ea932a4ae91ca46e91aa466917a456912a44690fa43a90da43290ba42a909a422907a41a905a412903a406900a3fe8fea3f68fca3ee8f9a3e28f7a3d68f3a3ca8f1a3868dfa3728d7a3468cca32a8c9a2fe8bca2da8b0a2a68a7a26a893a232876a1c686ea126848a11a841a0ea835 else (if page < 46 then 0xaa76a9baa66a97aa2ea88aa06a6ea9aea6aa9a2a64a982a5fa97aa58a942a4ea936a4ba926a3ba8e2a34a8baa25a862a15a83aa09a816a03a8029ffa7fa9fda7c69eca7a29dca74e9cfa73a9c7a71a9c4a6aa98ea62e97ea5f697ca5ee979a5c2966a59695aa566952a51a941a4fa93c else 0xafbebddaf72bdaaf66bd7af52bd1af42bceaf36bccaf22bc6aef6bbbaee6bb8aedebb6aed2bb1aec2b9eae32b8bae22b83ae0ab80ada2b67ad96b5aad3ab46ad12b3eaceab2dac7eb15ac4eb00abfaafdabdeaf4abaaae9ab96ae4ab7aaddab6eadaab52ad2ab22ab4aabaaacaa9eaa2)) else (if page < 49 then (if page < 48 then 0xb306cb9b2decb6b2d6cadb2b2caab2a2ca6b296ca3b28aca0b276c9bb26ac98b25ac8fb23ac8db21ec86b216c83b1fec7eb1f2c7bb1eac74b1cec6eb1b6c6cb1aac68b19ac64b18ec62b182c5eb16ac57b156c4eb12ec4ab126c48b11ec44b0eac39b0e2c23b07ac1ab042bfeafe6bf6 else 0xb712db1b6c2dacb6a2da5b686d9db672d9bb65ad8bb622d85b5e6d74b5cad71b5bad6bb5a6d68b58ad60b576d58b54ed4fb506d3db4dad31b4bed24b47ed1eb45ed16b456d14b44ed10b40ecfab3e2cf4b3c6ceeb3b6cebb3a6ce8b39ace5b382cdeb36acd4b34eccdb332ccab326cc4) else (if page < 50 then 0xbb46ecebb32ecbbb1aebebad2eb3babeeaebab6eacbaaeea7ba8ae9aba4ee92ba3ae8dba1ee86ba16e84ba0ae76b9d6e74b9cee6bb956e54b94ae50b93ee4eb91ee34b896e23b886e1cb866e17b836e0bb82ae02b802dfdb7e2df6b7cedeeb7a6de8b792ddeb776ddcb752dd3b74adce else 0x2f70bc72f0abc26f07bc1af05bc0aeffbbfaef9bbe2ef5bbbeeeebbb2eebbbaaee9bb9eee5bb7aed3))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def rhs (i : Nat) : Nat :=
  let r := refAt i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r) else prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet) (r-5054))

noncomputable def seedValue (i : Nat) : Nat := rhs (if i<3223 then i else 0)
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
theorem inPg0 : ∀ i : Fin 64, refAt (0+i.val)<12145 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg1 : ∀ i : Fin 64, refAt (64+i.val)<12145 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg2 : ∀ i : Fin 64, refAt (128+i.val)<12145 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg3 : ∀ i : Fin 64, refAt (192+i.val)<12145 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg4 : ∀ i : Fin 64, refAt (256+i.val)<12145 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg5 : ∀ i : Fin 64, refAt (320+i.val)<12145 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg6 : ∀ i : Fin 64, refAt (384+i.val)<12145 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg7 : ∀ i : Fin 64, refAt (448+i.val)<12145 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg8 : ∀ i : Fin 64, refAt (512+i.val)<12145 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg9 : ∀ i : Fin 64, refAt (576+i.val)<12145 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg10 : ∀ i : Fin 64, refAt (640+i.val)<12145 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg11 : ∀ i : Fin 64, refAt (704+i.val)<12145 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg12 : ∀ i : Fin 64, refAt (768+i.val)<12145 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg13 : ∀ i : Fin 64, refAt (832+i.val)<12145 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg14 : ∀ i : Fin 64, refAt (896+i.val)<12145 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg15 : ∀ i : Fin 64, refAt (960+i.val)<12145 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg16 : ∀ i : Fin 64, refAt (1024+i.val)<12145 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg17 : ∀ i : Fin 64, refAt (1088+i.val)<12145 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg18 : ∀ i : Fin 64, refAt (1152+i.val)<12145 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg19 : ∀ i : Fin 64, refAt (1216+i.val)<12145 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg20 : ∀ i : Fin 64, refAt (1280+i.val)<12145 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg21 : ∀ i : Fin 64, refAt (1344+i.val)<12145 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg22 : ∀ i : Fin 64, refAt (1408+i.val)<12145 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg23 : ∀ i : Fin 64, refAt (1472+i.val)<12145 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg24 : ∀ i : Fin 64, refAt (1536+i.val)<12145 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg25 : ∀ i : Fin 64, refAt (1600+i.val)<12145 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg26 : ∀ i : Fin 64, refAt (1664+i.val)<12145 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg27 : ∀ i : Fin 64, refAt (1728+i.val)<12145 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg28 : ∀ i : Fin 64, refAt (1792+i.val)<12145 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg29 : ∀ i : Fin 64, refAt (1856+i.val)<12145 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg30 : ∀ i : Fin 64, refAt (1920+i.val)<12145 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg31 : ∀ i : Fin 64, refAt (1984+i.val)<12145 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg32 : ∀ i : Fin 64, refAt (2048+i.val)<12145 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg33 : ∀ i : Fin 64, refAt (2112+i.val)<12145 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg34 : ∀ i : Fin 64, refAt (2176+i.val)<12145 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg35 : ∀ i : Fin 64, refAt (2240+i.val)<12145 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg36 : ∀ i : Fin 64, refAt (2304+i.val)<12145 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg37 : ∀ i : Fin 64, refAt (2368+i.val)<12145 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg38 : ∀ i : Fin 64, refAt (2432+i.val)<12145 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg39 : ∀ i : Fin 64, refAt (2496+i.val)<12145 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg40 : ∀ i : Fin 64, refAt (2560+i.val)<12145 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg41 : ∀ i : Fin 64, refAt (2624+i.val)<12145 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg42 : ∀ i : Fin 64, refAt (2688+i.val)<12145 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg43 : ∀ i : Fin 64, refAt (2752+i.val)<12145 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg44 : ∀ i : Fin 64, refAt (2816+i.val)<12145 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg45 : ∀ i : Fin 64, refAt (2880+i.val)<12145 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg46 : ∀ i : Fin 64, refAt (2944+i.val)<12145 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg47 : ∀ i : Fin 64, refAt (3008+i.val)<12145 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg48 : ∀ i : Fin 64, refAt (3072+i.val)<12145 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg49 : ∀ i : Fin 64, refAt (3136+i.val)<12145 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg50 : ∀ i : Fin 23, refAt (3200+i.val)<12145 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inEq (i : Nat) (hi : i<3223) : refAt i<12145 := by
  by_cases he0_25 : i<1600
  · by_cases he0_12 : i<768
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
        · by_cases he9_10 : i<640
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
    · by_cases he12_18 : i<1152
      · by_cases he12_15 : i<960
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
      · by_cases he18_21 : i<1344
        · by_cases he18_19 : i<1216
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
            · have h := inPg24 ⟨i-1536,by omega⟩
              rw [show 1536+(i-1536)=i by omega] at h
              exact h
  · by_cases he25_38 : i<2432
    · by_cases he25_31 : i<1984
      · by_cases he25_28 : i<1792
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
      · by_cases he31_34 : i<2176
        · by_cases he31_32 : i<2048
          · have h := inPg31 ⟨i-1984,by omega⟩
            rw [show 1984+(i-1984)=i by omega] at h
            exact h
          · by_cases he32_33 : i<2112
            · have h := inPg32 ⟨i-2048,by omega⟩
              rw [show 2048+(i-2048)=i by omega] at h
              exact h
            · have h := inPg33 ⟨i-2112,by omega⟩
              rw [show 2112+(i-2112)=i by omega] at h
              exact h
        · by_cases he34_36 : i<2304
          · by_cases he34_35 : i<2240
            · have h := inPg34 ⟨i-2176,by omega⟩
              rw [show 2176+(i-2176)=i by omega] at h
              exact h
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
    · by_cases he38_44 : i<2816
      · by_cases he38_41 : i<2624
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
      · by_cases he44_47 : i<3008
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
        · by_cases he47_49 : i<3136
          · by_cases he47_48 : i<3072
            · have h := inPg47 ⟨i-3008,by omega⟩
              rw [show 3008+(i-3008)=i by omega] at h
              exact h
            · have h := inPg48 ⟨i-3072,by omega⟩
              rw [show 3072+(i-3072)=i by omega] at h
              exact h
          · by_cases he49_50 : i<3200
            · have h := inPg49 ⟨i-3136,by omega⟩
              rw [show 3136+(i-3136)=i by omega] at h
              exact h
            · have h := inPg50 ⟨i-3200,by omega⟩
              rw [show 3200+(i-3200)=i by omega] at h
              exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedOk (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 7091, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet) j))) (i : Nat) (iok : i<3223) : Sat f (rhs i) := by
  have e := inEq i iok
  unfold rhs
  split
  · exact hr _ (by assumption)
  · exact hi _ (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem seedInit (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 7091, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet) j))) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  split
  · exact seedOk f hr hi _ (by assumption)
  · exact seedOk f hr hi 0 (by decide)

def p0 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 188953914534343257 197390359882445394 70504218569382 63838253267890046) (.w4 63967144891057938 451139583210629726 427920521848205911 304917464547271490)) (.seq (.w4 153478614264913386 292112285726347578 197390359838007050 162065211637836454) (.w4 58168682399471042 304916012755525038 448473465061052454 41592383974739946))) (.seq (.seq (.w4 427771598057964978 381611651797813222 381086476191863494 159678541226908141) (.w4 357549998277418 267332055471952278 193449890458573422 146871262431224226)) (.seq (.w4 384149002636301762 427771598051284430 63967144944022074 63685661351549658) (.w4 62563377861569118 238207895122647663 248021909344032234 159671416145644502)))) (.seq (.seq (.seq (.w4 148135902678425614 34697784864215086 64110150444580866 182330576922937114) (.w4 30471575524413950 279443227543380807 429896202509428102 301680502532936086)) (.seq (.w4 238070481884094938 292105229429051658 453249606172477170 196410888295879738) (.w4 71934268866686 138417808803311486 64672666267485982 63827829186168618))) (.seq (.seq (.w4 453390764792153874 64248628489688514 451139583210629726 292149643752314106) (.w4 433120305594575425 203581349034267030 438759834111909474 161932127741096094)) (.seq (.w4 453390764792160366 138418697897188058 64248619851253542 169107738122323730) (.seq (.w4 451138513776088514 452273725138212090 52150924628177490 5136920473183474) (.w4 183882901538570366 20200556190704378 153198290342840618 384153130273538158)))))) (.seq (.seq (.seq (.seq (.w4 426650079101002678 451138513978732566 196694446325044474 49751352955704794) (.w4 2617475511816154 321704516307849670 4024442394574973 180501341576696918)) (.seq (.w4 37647357891515078 160102699596713946 453245732357091926 256636757903319991) (.w4 256675765073947254 153197139510372293 9793661871394190 183034693915705346))) (.seq (.seq (.w4 147285254461395654 139263359125622838 63547140321251798 453390704683331662) (.w4 321633994017550870 138419883446046762 384437688738984358 148272710165535870)) (.seq (.w4 437908945036849746 452414492704977430 433796179902673462 64389357685648046) (.w4 153169978918506334 82967298592811070 149537054275088970 145595914857943462)))) (.seq (.seq (.seq (.w4 406524442163091102 118436362620703174 451138926330974070 452273725424472534) (.w4 149533661127029323 263957671690054306 452414424257731710 452264804777267318)) (.seq (.w4 453003199849894362 169100656079352389 193444650953679798 119560162509787442) (.w4 188953846056556170 160796830737314362 154860246411186646 452691732828074290))) (.seq (.seq (.w4 104792746133095038 199500550236868646 136458075410337558 433684509803613094) (.w4 384437727450959410 453249528867131498 188945848554695970 160805944366402854)) (.seq (.w4 452273725151851030 435138966281589134 154885989048977649 142778867276781858) (.seq (.w4 125648905487847878 83814025744421085 122093793529368562 149537054185823518) (.w4 70504042008050 183175929396539606 441428640690410578 273666539450084002))))))) (.seq (.seq (.seq (.seq (.seq (.w4 438049081140643598 158131846455963734 160796830723945034 160101299439341658) (.w4 118444364144645374 452273725424472534 51167966453609035 432277242169987330)) (.seq (.w4 61858651301550418 158096662909355390 98881912397998266 158964030479608230) (.w4 262132198805537618 143625156266234114 180782812226064430 71427462725826))) (.seq (.seq (.w4 147291125435805910 438047371767648310 451147825271483054 148408873324316138) (.w4 144468764964488858 60589307829886562 148979846312951818 196686638179878090)) (.seq (.w4 32164101830943310 160102716414035326 361392518088831542 207243504395293081) (.w4 158972323964193730 324197431086886626 385132773615796582 180501826872224166)))) (.seq (.seq (.seq (.w4 143482618856412178 440977489789522042 294494244645703718 399917326387323898) (.w4 56795928451821646 59604141116429490 635167730631330 72975379157286918)) (.seq (.w4 39196582397150990 301961711275018006 384436121422209422 188944572978237518) (.w4 196544427371992318 61858672756069846 34695263782765950 439875022049838370))) (.seq (.seq (.w4 451139604949308502 452273755216086218 298689565758391186 153202263271080282) (.w4 309002176295145578 49471114933765010 70667666534986 160102699347161302)) (.seq (.w4 451139604949185110 148983909370864207 435130015193958110 156434556612450029) (.seq (.w4 134055144247466734 159390031106220090 145593887363629958 60589122986127438) (.w4 144607780022976518 432276584947844362 428625227315479742 450576972539834158)))))) (.seq (.seq (.seq (.seq (.w4 453249537452879710 430592348022977006 16258652807958998 51300298459775962) (.w4 452406246627803138 451139604949176774 453395248481634614 159398651105554511)) (.seq (.w4 147286224736682886 452405559133672698 453390545770066486 315181899581665515) (.w4 159392951785033986 8800819801690166 183038318494941194 353751186878667823))) (.seq (.seq (.w4 273527983875363238 253829318469158558 60595002931753194 354276927805874) (.w4 64389885669739938 301965567807128666 384436121127690750 154884138223472718)) (.seq (.w4 439875022011179598 451138513776743510 196544358692885754 160655457355896278) (.seq (.w4 452965116010238090 113800091699712454 375110021934690874 148271357081889434) (.w4 449173776664408143 349803643635040262 196685465375025890 349241033167284902))))) (.seq (.seq (.seq (.w4 386290730981066462 55103401763090897 45951625538384334 285352767536435622) (.w4 349249812256851862 231447079684747342 188942610400358834 118443737086496822)) (.seq (.w4 49471114933768662 81561126261830226 63546530137442078 64248628489684746) (.w4 189086646429487182 160100625113625146 64672666629124694 308994316442732330))) (.seq (.seq (.w4 386303044544705046 145457032520991697 274935358984752022 83815958621655506) (.w4 160655457573605422 122936131020328098 191064444163131166 384437762115048702)) (.seq (.w4 381611668978208202 34705558685029062 154882922627923970 49471114933775074) (.seq (.w4 453258883547992518 447449013640561530 11610866411964102 151926503321436502) (.w4 43136123940446726 148971587414069554 359761278 0))))))))
def a0 : List (Nat × Nat) := [(2707,37388716065431982965130042109378568265),(1692,111225898338544436422459465),(3221,8301935647657671794732),(2364,5537377629494196319383390966104068),(1823,72544367774500559909142666),(2888,154448686125942872747360335),(3218,68009456825640788360175660),(1944,411094333469953443324553259507300576870431),(3130,2942744673365042291180514924056699924397410044421161189406),(2195,557133470315734906639479046149),(3091,6021517023526825666801120238135637260141862961),(2744,168384995154489641127094922146047007596568451685384203)]
noncomputable def s1 := ReplayFast.carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s0,ReplayFast.get4 s0 0) p0).1 a0 = true := by
  simp only [s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : ReplayFast.Good4 f s0) : ReplayFast.Good4 f s1 := ReplayFast.splice4 h ok0

def p1 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 384156806767784521 453390704445301326 45957972566848054 360083974280782198) (.w4 53411567202408646 196686637899514054 259273675515303386 259347620959553394)) (.seq (.w4 61018916055484057 211129855181910 236228224255459658 148976629386117198) (.w4 196833100624234206 82977859988652067 154882587336147143 453250847383421126))) (.seq (.seq (.w4 384005709880429862 63546530192363974 64248628489684746 159393119182327886) (.w4 63967144889232098 451143448681196126 452273725151842458 453109168083153494)) (.seq (.w4 158548140150959874 12174705571332098 363324887884573502 452405112386945938) (.w4 160094899873720994 445650081423790338 445377377752254358 241158413308463238)))) (.seq (.seq (.seq (.w4 83815958621660870 159393119182323746 384437753510046434 188944572978237518) (.w4 118436598803797246 452965116010238422 452404129221382598 81561126229979702)) (.seq (.w4 63546530137442078 64530112064063242 381611660388011230 453390382427214534) (.w4 105912365944517142 270005522232709518 71208703427546 160515969739723174))) (.seq (.seq (.w4 32158600178640738 140256054875194570 143625164663891330 153200278977059514) (.w4 426659382258372714 122936564860791522 63967149169772326 308994316445100638)) (.seq (.w4 145739435324804258 196694407913082998 452405559133672922 160102716402501342) (.seq (.w4 449775660774928982 10907290807640013 384152262653837314 43137021583237926) (.w4 142779691800793070 213716191064458286 46233830764653634 322640694206202842)))))) (.seq (.seq (.seq (.seq (.w4 22448778479608266 206929139542851982 51309442773358522 22447764716455202) (.w4 82552889189695886 291408684295721218 22448778429411898 2326804988113490)) (.seq (.w4 453390704445303462 63967144889233974 381611634617419770 213683435595305670) (.w4 206955514232374022 494172538078182 286471314318098454 79708288266078))) (.seq (.seq (.w4 322641995902428842 196685087836549654 22448778342500062 151926546350018866) (.w4 384143045754958410 453390704680834522 453109181267423798 183321567391843066)) (.seq (.w4 7115620633351330 492759744185334 4574116547985414 196553708796575870) (.w4 160094899873720994 32022604025762226 262521589931905446 383865848286218538)))) (.seq (.seq (.seq (.w4 31318955544879194 63967144889230290 169107815727562818 160655457355903510) (.w4 37651635425456698 14013905052959358 160102716775272670 322689713085035090)) (.seq (.w4 225545249065861245 14013226474345558 37661084727578846 453390704684118510) (.w4 99435808605975094 160515931172051666 123075004663013790 384013960496745194))) (.seq (.seq (.w4 158968823626925862 281558366053667922 147858155611165882 327292715061679866) (.w4 60166867600737254 70392366957830 451134154219257994 196827379819812094)) (.seq (.w4 61867932454161702 82824696979457406 452977331160813874 453399621036216774) (.seq (.w4 60307071658206162 31318989828597974 158545644912050998 115905458720681906) (.w4 64107890967514534 181064308599097122 169107815514843742 291403852457519834))))))) (.seq (.seq (.seq (.seq (.seq (.w4 344881941903384386 118436603138748950 37661101908627926 453390704684118510) (.w4 369057472296071734 435516996131685118 373306310401793434 1338584846899454)) (.seq (.w4 211121287922082 22451986669437926 64108354892533730 147849892275881754) (.w4 145463418039800994 181207528924582322 196833100710876186 381611651797813462))) (.seq (.seq (.w4 31315140373615302 158545644818203390 145741806252011610 74246396687651074) (.w4 135468179884413350 272833066807005314 367823234936811466 75934096375087142)) (.seq (.w4 318994537946883762 315464383808738466 189085310344700362 49471114978070582) (.w4 453245766330692170 2333887388782850 79591935373552294 63546530153827594)))) (.seq (.seq (.seq (.w4 64671880344569610 429608697399412522 188942038829567198 322654416634581298) (.w4 452273725151841574 381611651797814694 281549728889115334 142507930784346710)) (.seq (.w4 286618764973506674 51306500396883166 70400988743014 429608697399410726) (.w4 64389829841063134 2324120680335134 451139179683981918 196825902348965114))) (.seq (.seq (.w4 61867932454161702 37651635801228670 453245766716821958 13585550940901346) (.w4 449735236133523762 81705569128526422 435376284389148454 286616407316967262)) (.seq (.w4 158120052126188966 439879372806356994 180642152079630802 146020914877371402) (.seq (.w4 61858672493146682 160090042329793918 143636438829707830 13585842710188338) (.w4 449071977625755458 158965207252413509 253402282366672478 203860569164817102)))))) (.seq (.seq (.seq (.seq (.w4 348542078770024914 246233217813648414 42718339752068518 124203760585478230) (.w4 304354445786156454 64107899491255982 63967157700067350 381609770546561170)) (.seq (.w4 169107811434954790 13585894380483034 322649284270424430 49482951759954558) (.w4 160655457594443486 148280750330819094 453390704445305426 424820782709060150))) (.seq (.seq (.w4 148696846721811298 424258022769102078 184303809391165442 306747090468806606) (.w4 318277901107789838 189647238179127934 117735458277889314 146019639249277006)) (.seq (.w4 148835891995676718 196833100688459506 63967144924481750 453390704308064394) (.w4 452406422711906898 64248628489695798 319030469404600926 183878203636526153)))) (.seq (.seq (.seq (.w4 212448103011256426 315463082343739162 142779330842405814 148835896573890614) (.w4 63685661431769766 381611651797813518 315503150091932358 20199637201787273)) (.seq (.w4 215643895312886 326729769503100478 30474019241918466 190492865959109230) (.w4 286766318574179602 141656815661420698 147856463623827350 146019639149008250))) (.seq (.seq (.w4 196686638036488238 384146588739113094 125190331776046554 64109853769402526) (.w4 160090402823931674 429605562345927254 115911123959354618 169107738122585894)) (.seq (.w4 360087692775764502 37647963184507550 82828575442538718 142078877586098474) (.seq (.w4 118444402759381526 160090402868505254 142123511230181974 153193686187059349) (.w4 143633131823237446 315603820205641782 32160025953371338 335384714))))))))
def a1 : List (Nat × Nat) := [(1842,1020139065231265206012363382929),(49,653420578392113174704279844719216997630097),(2450,510069683749669418499932676113),(841,8301935647661094346796),(1009,557133470315797958683529674756),(2558,11300046049695179467993708427760885359208831321944600822931467)]
noncomputable def s2 := ReplayFast.carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s1,ReplayFast.get4 s1 0) p1).1 a1 = true := by
  simp only [s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : ReplayFast.Good4 f s1) : ReplayFast.Good4 f s2 := ReplayFast.splice4 h ok1

def p2 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 453248695521585145 452273755216090578 12182045862832123 192324831588090722) (.w4 448471738608327994 112525392365816994 344851766570192406 153202490757415278)) (.seq (.w4 315603820119664790 142079221146387346 452405112485512574 196686638036488238) (.w4 453248695521579142 453390704445303462 381611651797824054 151895271570870982))) (.seq (.seq (.w4 78602224468164790 347844692004115482 415255174415065614 351784001779601446) (.w4 62562355685168594 142778265821974506 11751973288084526 318277844984595430)) (.seq (.w4 248062942351107775 434959857269146506 146020914787193266 414970370883626687) (.w4 231454531560873274 149537054276257650 453249606133556926 148835664602935246)))) (.seq (.seq (.seq (.w4 196833100935793958 69035489766347206 63967144933264510 124202768415526126) (.w4 160805708073600814 64390938250383302 451139179681613602 452404274961650938)) (.seq (.w4 158086818828857910 160524224818119562 158966233963371402 505854838380826) (.w4 354307312278245810 83530244246278366 145738125325307890 118432505740078370))) (.seq (.seq (.w4 124205719356518994 160805708073600814 64390938250383302 451139179681613602) (.w4 112568608610915578 159390103998242973 337291068237483902 231443227126867370)) (.seq (.w4 122936624940650718 116462464254412574 160805708072552206 64248628489686982) (.seq (.w4 188953845792189022 82556343203205098 35114688496734514 118444428689604622) (.w4 339296702352265670 373449139778693833 26529852074168670 230748562490364210)))))) (.seq (.seq (.seq (.seq (.w4 156442738543104106 245237287886981230 31037467628736910 322792242155171426) (.w4 145738125368951618 384004146273654226 64671880318224654 35114688524912426)) (.seq (.w4 318277844999669234 160515991104860754 122938691077610702 160805708073076510) (.w4 64248628489686982 188953845792189022 118574767909964074 339296736710963770))) (.seq (.seq (.w4 339261333233277793 196833100935794650 63967144891060678 115901657579859906) (.w4 169107738122585894 452273725178196502 453389252707289386 447760758377325995)) (.seq (.w4 113799945659287410 154884125249310874 145738043726564478 148843034810323062) (.w4 79591935547870502 430166085280402346 115911158030078426 169107738122585894)))) (.seq (.seq (.seq (.w4 452273725178196502 345336130644380587 20174280717971865 21335368476065798) (.w4 383731058527405810 399626694683334290 283379346231733682 12174744334045606)) (.seq (.w4 429896292699285566 148271808449024398 384154693460241698 63404177797748186) (.w4 64671880318225866 63685661316417322 115901657579859906 169107738122585894))) (.seq (.seq (.w4 30479688711090710 453390704359837954 62571615872684086 443791934887628070) (.w4 54795612771528634 184442098483667322 160520556819198438 447628602037440618)) (.seq (.w4 154884137917559222 49750790384195590 55253008506094174 15129896373913066) (.seq (.w4 375140210159321094 196544427371990178 148835664602928598 124206840343112354) (.w4 160805708073600814 64248628489686982 188953845792189022 105065210157540470))))))) (.seq (.seq (.seq (.seq (.seq (.w4 452405112769024454 453248695521587766 492892907021431 318278244739394634) (.w4 153193686241054874 196835209764866986 118444398750667206 106333591683763115)) (.seq (.w4 433825264288860266 234121255412868215 426651599780917250 188953317413423374) (.w4 160793536347025411 107179678766243915 56514977151913302 17805781516358066))) (.seq (.seq (.w4 426645706746303866 146860958667976746 301675159241425710 153197139375104634) (.w4 4021852473594162 276630853000698158 37647963478762222 196686638074368154)) (.seq (.w4 180368923379828466 51298949965222922 452406242332835842 183183643394118086) (.w4 276307438910245802 447758649437793810 56375098778127686 63966964500727582)))) (.seq (.seq (.seq (.w4 64389503417650594 63836097184073022 228074323360690262 146871301158146086) (.w4 83541385662891890 188944572933803306 148271391556965630 148843034571380178)) (.seq (.w4 41601759861475058 183042527526454910 105066125379441094 452405219826938390) (.w4 440167362234790454 145180758060806402 199642924108681230 379222000742772958))) (.seq (.seq (.w4 117026599708726550 63827451113317718 64400674630348902 435376327405283958) (.w4 143204906601754462 314342005774289858 262128423522080770 146026205868269582)) (.seq (.w4 189093222019436590 180650398304507130 71427462730770 183174726790230230) (.seq (.w4 113790616999758762 30483468527669402 118444432750612738 437777429111153383) (.w4 106612313359855454 249887483365077147 64113126534483942 384433827907699854)))))) (.seq (.seq (.seq (.seq (.w4 106622007105097834 148834350140296534 71453232534542 428656795228647638) (.w4 143202479684131673 158123419392479454 31749543210457730 146867821916652430)) (.seq (.w4 9786768317424278 154882535849919474 183175843461013570 381585973372851666) (.w4 81700068594222874 119699576810839834 147857752116104466 428620927832369582))) (.seq (.seq (.w4 147291374517553462 145738125396612346 453246990499909750 160094479018819586) (.w4 113800026950800470 30483468527669402 118444432750612738 158126078065550055)) (.seq (.w4 204715955029352998 124489371741392106 435936863518002602 117730561938884366) (.seq (.w4 435384788367250742 47219147554893662 277473181879046250 30479259186830594) (.w4 149537053921054978 9782314198959742 183034693915705346 118435138437188522))))) (.seq (.seq (.seq (.w4 453390704445035990 188953846056816758 453294067919164670 389249087500397317) (.w4 49054958501433845 243551156505875806 153475135292906458 23160583637111202)) (.seq (.w4 23715119364771878 351863074784954 117736153962841186 17675575159885902) (.w4 71144743895765098 146025858079067954 182053199128375866 32445976272508362))) (.seq (.seq (.w4 155163332300319554 63967144891067190 159821185702636126 195990754560905306) (.w4 281832814228220582 181769390793536082 40326231910586610 450578591747736362)) (.seq (.w4 45541636748673034 304916974920991942 389214259278316178 351072227013239214) (.seq (.w4 146020910299418586 196123250027868730 159813412012103114 63967144891059622) (.w4 451139583210629726 362910138 0 0))))))))
def a2 : List (Nat × Nat) := [(2597,5753766506563858467269060787570794757645115403),(2266,27520371211995440500392836144569587458026230569873229812334671),(2453,747749938797652129373959348235),(3174,631411384346776202719405924363),(3175,309519164890677054954843529227),(3153,10345222349138320821226805667422346),(2333,2564882459283697279527909993370645340263399562),(3127,46590427306212154350069509926928256227568763920518),(3110,190836675097118612229504207923220590116298679158825098),(3220,1013419878864396332),(2765,1025076619329164385532647120960),(2768,37388716053061348280624123108330569772)]
noncomputable def s3 := ReplayFast.carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s2,ReplayFast.get4 s2 0) p2).1 a2 = true := by
  simp only [s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : ReplayFast.Good4 f s2) : ReplayFast.Good4 f s3 := ReplayFast.splice4 h ok2

def p3 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 281832801594714945 32448526602580562 162068493093642018 60588693626098166) (.w4 637615943913354 45529975912202250 451143324250607694 196123250027868730)) (.seq (.w4 195981829627647434 384143225855095350 453253682103260222 161641319772103103) (.w4 109427943787006954 99716936599014398 27804920757948774 39195401270920770))) (.seq (.seq (.w4 20478509294617250 17671799742332942 146868925712503202 196410888120774494) (.w4 203866290061509526 64108634278660674 147857713245521690 395265919785705918)) (.seq (.w4 391755853390217342 64530112064065698 189086379893008990 451138398008455738) (.w4 452264791619087170 108065038889457090 205555565110690353 99715807038088058)))) (.seq (.seq (.seq (.w4 158831522416759142 56369802962469654 109428952873640458 196410888129544426) (.w4 203866290061509526 64108634278660674 124213815201826586 169107738122848046)) (.seq (.w4 20481683641144574 28499695763390478 634042436091914 426650178029683810) (.w4 153476784692596842 427771598007643106 389636308869255614 451139999813669950))) (.seq (.seq (.w4 453253682341556794 161637660577661431 20477843724905190 39340961981465494) (.w4 203864464835026238 426657359329038414 153476784692596842 143493824787852202)) (.seq (.w4 70504184485118 88737806475407230 64672666267485982 182330576922937130) (.seq (.w4 389636308653126166 452273751034500546 385981274298559403 351210524748092706) (.w4 161641358460131902 425392242318188866 189085327865883246 4439254757742066)))))) (.seq (.seq (.seq (.seq (.w4 79600104218101170 63967144897743426 149817025656982986 188953188582107970) (.w4 381611660388011230 144480799484220102 389355207334366134 159811913077041930)) (.seq (.w4 453253682102874682 91141097236443702 148134386375397806 182337139528509530) (.w4 155174911497409998 363495728942223806 268039393681150181 156724806330821162))) (.seq (.seq (.w4 190353240807506554 143344750645941534 161641947132269046 141375104299248310) (.w4 201190443908534414 146872628344205762 162068475999101402 83118597359741754)) (.seq (.w4 149827058784873226 188944572949015362 196264412718109750 195981829653080742) (.w4 72050271649918 122936625303727998 64110051337899494 64671880318224154)))) (.seq (.seq (.seq (.w4 64248628489684778 63685661351549658 182330576987695710 95961584985775946) (.w4 158826694550555673 41036757035588666 432990898239115238 109425340728414654)) (.seq (.w4 63967144891058390 381611660388011230 203019966745088710 159221300079693958) (.w4 283657719971913506 22311674717081914 63685661606219790 353692861803102))) (.seq (.seq (.w4 105205681381639438 146872589374132670 74485997671100986 93241895449472718) (.w4 64110661390762338 63545263123269402 261459426591835914 153478584360304753)) (.seq (.w4 148134184798990250 142778862939740070 384148998327047666 58477991931352526) (.seq (.w4 63685661646848002 64108414951688406 182190668288821018 64248628489695198) (.w4 203019391240186462 149117135304595090 195981829568139762 304912250717538758))))))) (.seq (.seq (.seq (.seq (.seq (.w4 95217321675043386 280424292566895350 153478717184875438 389223210189525306) (.w4 147284992234819746 122947250631542398 98447825226893582 110697415552861998)) (.seq (.w4 95924244177291030 353692880285570 182190668288820494 161782057297973382) (.w4 139968377876320174 451139583210631618 195981829606945338 453253682204324406))) (.seq (.seq (.w4 158409906897325999 139968365090246574 451138514023681970 159812982315102778) (.w4 304912250741396930 153443319520239434 83673172168223714 195981829547559250)) (.seq (.w4 281839874984706174 83154473544659538 448182803143660025 452414424119840846) (.w4 195981829639967430 83119319237205834 108583011833520603 206821283382888146)))) (.seq (.seq (.seq (.w4 49051531027095326 134198128148811546 161925942989622118 51304842675949658) (.w4 136870547161022466 162062810658704806 124213815201832206 426651466297837358)) (.seq (.w4 159821224483819626 63967144944011942 451139583210629726 452273751034500546) (.w4 247639673319757295 257202495348347042 113649836543905394 162065246047900146))) (.seq (.seq (.w4 425382651483725070 304912280782319726 138419110195431738 64107899557449342) (.w4 4434796458346282 169100969194367582 281832384744206206 452273725178327634)) (.seq (.w4 391043944727425558 12889628650049698 155171810462739862 153486744816259158) (.seq (.w4 316032152716521042 413838586710790194 195560712354337958 149124483710913586) (.w4 122799619908507310 215601266755350 39336143046771798 39195401252569418)))))) (.seq (.seq (.seq (.seq (.w4 182479332896612742 147856502032766430 200204830444033098 19496975315612182) (.w4 156723676740782686 330809168122548386 161641942707676038 246787448716071178)) (.seq (.w4 316030572296212990 58478107906478130 195560416254427138 201753423841269182) (.w4 376826572953425514 493682887430234 431857465097913438 385696251719390274))) (.seq (.seq (.w4 188522777117266026 155136627554588218 119702166767086998 161925728339040886) (.w4 147286293829197762 63828198516135526 200204830444038614 410606356670820886)) (.seq (.w4 238342589549974014 201894084018510666 376826572953426526 451140128689557982) (.w4 121812434776922955 134055702636858174 284091498853372406 288303594749628774)))) (.seq (.seq (.seq (.w4 202173974080330838 201894045414528574 70865199109742 132930588644552178) (.w4 17812133493681562 286058456329682954 120971694588366798 147153901207620042)) (.seq (.w4 376826572953426526 316031602879565962 182752793463427162 431859092784878046) (.w4 289757071898128394 246365820587676077 78755507637914518 142499015749471534))) (.seq (.seq (.w4 319967365135536394 158402141505258550 147291425970532038 81429292304764978) (.w4 182752793729765462 64108354857404174 188664717422169306 311664561680220902)) (.seq (.w4 256357714024804362 122800706576257162 160944817768697198 256402287115441390) (.seq (.w4 144612289768005773 216950787713208726 256358267940057282 316032195714160230) (.w4 238784602 0 0 0))))))))
def a3 : List (Nat × Nat) := [(3205,123708481306668),(2032,8301809540273317462060),(1746,76472860111841351730577452),(1821,24910494563423480379027416455506064937626139120660773796626446)]
noncomputable def s4 := ReplayFast.carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s3,ReplayFast.get4 s3 0) p3).1 a3 = true := by
  simp only [s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : ReplayFast.Good4 f s3) : ReplayFast.Good4 f s4 := ReplayFast.splice4 h ok3

def p4 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 63828430392204405 169242806376409558 115899286723695690 20342324657598258) (.w4 432706919195934730 200204830444034890 316276108060340758 118716806772097370)) (.seq (.w4 124065041972006230 147148545638863562 316032191420373598 122799035740917850) (.w4 188522777298011926 245841937725855290 307029265471580837 182752312690937934))) (.seq (.seq (.w4 129517460897206750 161641418573287298 142778575266980570 147291426101073510) (.w4 413838586660458546 160944817768697466 195568507773850862 31888210472641311)) (.seq (.w4 66502876537885078 50464042653915090 352198074630650 142361134459847950) (.w4 118021589265100186 316032144103378922 75941634445362 161927209939971570)))) (.seq (.seq (.seq (.w4 122798404576811850 188522777298011926 451140175946651194 188108990181118042) (.w4 126882372820471306 64107891042098846 115760121278304418 386548485099167746)) (.seq (.w4 188664717403819290 316032152764486902 72153350869042 356420173964586482) (.w4 139686890007105678 50459124888702346 376826572953423962 160938263777187430))) (.seq (.seq (.w4 200206578496640238 7951944300605974 322511677915332650 58064215063856590) (.w4 153487328582635598 161641942485507742 121953584307834750 147001846477426006)) (.seq (.w4 201753303594248082 145878901657900650 9781420966876234 122806087941424766) (.seq (.w4 188522777298011926 200206578496643010 248758292087419414 74388784268251566) (.w4 316032191420764390 71427589476442 376826572908998130 451140128689557982)))))) (.seq (.seq (.seq (.seq (.w4 5277927539312026 144899588759814522 47784910984782382 145739426746142650) (.w4 52425013082657858 141946386357749374 143342671692763274 41310904860214114)) (.seq (.w4 201753423931314682 376826572953425514 307030553961762906 63404177748726858) (.w4 286053427170191966 200627399417074142 254536105454580246 145593092899541410))) (.seq (.seq (.w4 27521280710214594 34692089515540858 63828430641758210 200204830444038614) (.w4 298398933848756202 237784974085390882 159245436613893818 152215348590217230)) (.seq (.w4 148271245542752510 63547848699742274 1486322830476002 384152584455390986) (.w4 310968850278591070 201753359414662830 182753789946828018 71427623687234)))) (.seq (.seq (.seq (.w4 63828198398045682 61295722668042710 30474040786748826 41310904703066902) (.w4 245802964948029918 159217864393037370 291683277737269478 144618006539341986)) (.seq (.w4 95211992692496978 158831414835612614 159677175523903950 140955451636519414) (.w4 25967297131651650 351858903810622 340514359655994462 45529971466511814))) (.seq (.seq (.w4 121814272901719134 311668783684718678 410752627284054730 41315032432455666) (.w4 201753303576806242 182612459736340074 413838586710797834 63828430370703934)) (.seq (.w4 61299905849666006 200206578496636314 145878901539152662 405541915914383894) (.seq (.w4 158827128331641170 214835907165852067 183773943448147042 215267667176264097) (.w4 23574326187074654 195837608902852622 169246341220861062 437635016403001990))))))) (.seq (.seq (.seq (.seq (.seq (.w4 200629868990639362 414688582328980554 413838586710786174 160944817768695778) (.w4 161920020155670466 188527510187481930 414731961464590426 214554921755154381)) (.seq (.w4 343896624789266722 379639767870416750 413989112656102598 182472164642988566) (.w4 376826572905190470 160945848531357834 36496689868903662 213148676366865450))) (.seq (.seq (.w4 298439911059171442 220053510835083466 276350571905618006 202173974050581422) (.w4 46233431042496070 68903629901334046 314911853447022562 201753423833666038)) (.seq (.w4 376826572953425514 35958778697028082 307441049810970726 182752793730551886) (.w4 286059440004731974 160940819245500110 200211732451099538 145878901539152662)))) (.seq (.seq (.seq (.w4 410004586436047382 342635863051931734 35969172500324642 146868951455041206) (.w4 343897217852190730 155164062694183410 245802964819455498 145878901657903042)) (.seq (.w4 122799031480030282 188522777298011926 234934783452059194 161778582747285094) (.w4 215542008315580646 342634918153228554 61292157634160742 145878901657899146))) (.seq (.seq (.w4 413838586707641306 143634106700991906 60456361595707330 432701890033156102) (.w4 385695598870860870 188522777117266634 124034523096356410 119560759303804910)) (.seq (.w4 352063934892282366 200350988396073458 182611343011816214 122806087941423230) (.seq (.w4 147857936745170710 160938895106976466 200203812525511918 1488177518064150) (.w4 366133148026867978 145878901657899322 385695599058689986 182752793730551886)))))) (.seq (.seq (.seq (.seq (.w4 451140128689557982 139685210758621351 63828670925442586 200204830444038614) (.w4 341965641927963158 375984085077006021 161787138252935078 341923598425856062)) (.seq (.w4 5282528604262134 1484441940210226 149819701389755542 82545068880761098) (.w4 145878901657905318 34692089549886530 413838586710787538 143634106700992122))) (.seq (.seq (.w4 146871339814428610 160938895106977802 366177528032597230 76774986628410617) (.w4 159671514657656874 161788903697230914 140246064660689450 152207638903984270)) (.seq (.w4 153478803265228186 82545068879186226 316030477728552550 34691926306918490) (.w4 94789514143793154 143634106700991906 385695599058689986 63967144924483662)))) (.seq (.seq (.seq (.w4 162072422827895390 200632463158751374 188522777117266634 158368599034762810) (.w4 237361198099279298 122516719197164018 366133517723570686 147849213601972230)) (.seq (.w4 201752354614751242 147291426100942406 182612459736338482 376826572960501154) (.w4 451140128689557982 149791046679728114 153486877660489162 47507769336994234))) (.seq (.seq (.w4 10770908468548090 301953477415076170 161641517641437262 201748171339801502) (.w4 145878901657900650 72153473160258 376826572953431538 195560712488161266)) (.seq (.w4 366141209786258910 200203812562473438 31877368989725206 388224372513112394) (.seq (.w4 301962033127294042 316030512122241670 122799027150983258 286053328447276822) (.w4 413985332986058170 319585404941445286 0 0))))))))
def a4 : List (Nat × Nat) := [(2247,42373909289026056991084078998302629895),(1305,673482906722490017170671599623),(2032,1013404484896407596),(2601,1013404479393202182),(2944,8301809539175148011564),(2270,191585237978127155505016241487290850267777705611460639)]
noncomputable def s5 := ReplayFast.carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s4,ReplayFast.get4 s4 0) p4).1 a4 = true := by
  simp only [s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : ReplayFast.Good4 f s4) : ReplayFast.Good4 f s5 := ReplayFast.splice4 h ok4

def p5 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 161641268428738873 451140128899928574 194297004141749115 205129332451250338) (.w4 147848608024044318 161641268428746738 92257875487695638 143634106700992122)) (.seq (.w4 160944491677294530 414406480261616878 411423497974912570 414414168494900086) (.w4 145878901657899322 451140128689557982 155209438907666418 201751452431224417))) (.seq (.seq (.w4 237365621090784878 188522360563904498 231701725113030246 413983610672848962) (.w4 161641839747731966 209497516159730266 81139845838215130 197107587719956790)) (.seq (.w4 366134539700606430 122797438143631346 72316515976830 182471726758177238) (.w4 188527510187479518 160982269959934042 63546861153890465 159115698862103266)))) (.seq (.seq (.seq (.w4 145593887363371446 357267867446088950 86063570585164515 328271237548540658) (.w4 202172041365756642 158263753230063214 202074751856218466 429753566634517417)) (.seq (.w4 242180155678590738 76784658763680573 159530480782748554 35549163133016442) (.w4 384142976708454486 302243095704307486 104924279367599898 63556181205396062))) (.seq (.seq (.w4 145880529567163306 196827379864768558 188522789860347882 22031581674579882) (.w4 169241311870521358 424257670869489386 30470080918783766 200486314036500030)) (.seq (.w4 188522789979362778 22031581656623018 146870214234673166 429748219420151230) (.seq (.w4 188664717201844946 357268120888481014 425099531452589755 144608441584260718) (.w4 188664717325181570 263079716932358250 306035160929871426 146863170429198734)))))) (.seq (.seq (.seq (.seq (.w4 147850897345816590 161361532799231674 140953514850062598 149115657567408622) (.w4 145878901657899490 160944221128955118 159103904673474235 102115323767359810)) (.seq (.w4 43137021945774386 302234110637573902 353795842576694 390480673441778970) (.w4 432708418452531946 147291426099768018 142784184336322610 357267867441508558))) (.seq (.seq (.w4 243804432084177374 351991953694390 39196913103339534 353190212803691614) (.w4 196826542331337714 197947413015735167 32730925708154382 147854526489240666)) (.seq (.w4 391747280675221850 169242415522848834 158693486410669042 145453089743901110) (.w4 196686638084859578 404977047069857242 139686885798908390 357267029918945178)))) (.seq (.seq (.seq (.w4 147287534966870494 159079192783949874 355022363983027034 115756728110090014) (.w4 42715217533665290 310828542271230030 147850244278260822 405407690642756298)) (.seq (.w4 152078652610784266 12877907537760566 404976802434191346 200627047240765402) (.w4 196544354358993686 149116198786504150 139686885798515178 188522781373305318))) (.seq (.seq (.w4 405012218742387222 263110922794111389 306035895369278894 118013024757555598) (.w4 12174177201623118 391615266582761582 70023448363209014 74946687752543982)) (.seq (.w4 147858198446409694 200345984528100714 316032191419324006 196686638034260058) (.seq (.w4 357266681974952426 245706237989556702 451561086853910753 192462954322402958) (.w4 254524076467625194 237216638155297206 130535336886995270 267614763006758310))))))) (.seq (.seq (.seq (.seq (.seq (.w4 64110656995131394 306034022796034698 63969541470498586 390762148418486282) (.w4 385704292050741854 145739830509377126 161359982270161686 140953514602992110)) (.seq (.w4 404979619747269222 161078885252272026 451139772181587882 32160373718036251) (.w4 49896170529031370 30479469751247166 183174520527331394 169250249431782482))) (.seq (.seq (.w4 93668295761013590 161360459251519646 316030580750618498 196686638034260058) (.w4 188522695492703706 405012218742387222 159530381998099261 194855594850853906)) (.seq (.w4 245522847366975566 187678296296590966 180642083360019666 169247337722349326) (.w4 391606740859956054 102398456604600926 386116651591468850 201753303631596134)))) (.seq (.seq (.seq (.w4 200627408007271666 145878901657900650 158264221428946386 160944221128955118) (.w4 105908049506839798 159530382047652746 316739632655050814 194858296185399262)) (.seq (.w4 123925657126113358 200344739262828010 200486314036500070 147287534966871658) (.w4 357268112531984434 183034620659831262 147854534001397738 316734259499969306))) (.seq (.seq (.w4 169241281618060054 130259166279177690 404977038696056590 160944220884373906) (.w4 144617563086369302 63546951122361154 375844317334711126 152067837713788694)) (.seq (.w4 83391890327798386 204287738019260574 206403898687950926 122659341936567082) (.seq (.w4 169238769093383250 201753303677741910 201894045402469618 196544354358993686) (.w4 404976952583198170 160944221072986270 351744789958038766 152071784668267410)))))) (.seq (.seq (.seq (.seq (.w4 386538056647381302 145880160083318766 147294986801588138 160944328083309538) (.w4 381611651797814694 282929385127482950 152069383900561622 383861626374914074)) (.seq (.w4 156582303605402330 243269161788183018 215090174296130 4716662319819430) (.w4 63967166571422234 147849213676421130 385704292050741854 200633223356553238))) (.seq (.seq (.w4 196544354358993686 158264221428946390 160944221128955118 387393140865477878) (.w4 145603769340629082 396679015573164526 229617943488827386 351845880365190)) (.seq (.w4 149679097103058722 64107890935792902 93663652656525222 115760121376870414) (.seq (.w4 127299749243067138 444532330056061034 122658955360144778 180642087654986838) (.w4 251720910172915470 391043494813051650 201753303590710518 147291426100942066))))) (.seq (.seq (.seq (.w4 161080062117482546 451139772181587882 161497245323537655 288311149593569130) (.w4 196544354358993686 404977876183880162 169242415520488434 63546719122429402)) (.seq (.w4 4728473527462742 293344044787367946 158690282277121826 339813545476297058) (.w4 11188722805444834 391043842629632358 316032139843153830 196826542540264914))) (.seq (.seq (.w4 188664717422169478 245520961628344406 45810071908323810 45247104676594126) (.w4 321093973400027806 201753424116387946 122657215918708330 188528768789972750)) (.seq (.w4 23613625386864690 72554953613709737 149678959915502202 153341836549751162) (.seq (.w4 16255899507563238 321094536082423810 425102095669071066 201753303633572186) (.w4 21992690 0 0 0))))))))
def a5 : List (Nat × Nat) := [(2944,1228113596884441729266712174704),(2941,675199974843782620107741244403154647613552),(1143,123706601488428),(1720,19997175842860991512605),(2250,633898146565621496746078371857),(2752,1153045213155164298),(2877,1013404481674919980),(167,505244607112327355728673262512077614186634550573531803820988702729485039078735747313610006533)]
noncomputable def s6 := ReplayFast.carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s5,ReplayFast.get4 s5 0) p5).1 a5 = true := by
  simp only [s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : ReplayFast.Good4 f s5) : ReplayFast.Good4 f s6 := ReplayFast.splice4 h ok5

def p6 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 316032191418925725 357267029915930714 169241213138572526 122655008238671322) (.w4 160945230085295734 294638610187006486 243832189148802438 292945552366964750)) (.seq (.w4 39204450740928522 353190092323751006 206395308528568094 74880639643574) (.w4 290553522101887638 161360459024500114 149115657567408038 122656584546058910))) (.seq (.seq (.w4 169238769095480406 188805098218924886 147291426099631674 196827379864768562) (.w4 188522777279795682 143634965769564694 149678732009833119 153340109972906166)) (.seq (.w4 33293951962288114 386539113343029558 2885580285349866 71144872732066702) (.w4 384142976613557826 64110850276266470 307160188990850414 139686258883895802)))) (.seq (.seq (.seq (.w4 353795922399130 381621521710649422 23585300060383246 200627446674427890) (.w4 196544354358993686 357267029963380182 144480799489987038 149120904835607798)) (.seq (.w4 341788410161598958 352062697787829090 200210873423040822 145878901657900650) (.w4 188522777279795682 385695599078084618 69035490095206478 200632935513917214))) (.seq (.seq (.w4 239187928324092438 363320489965719862 161497197777983942 149115657567408618) (.w4 161078507293451030 352911042227446 146868792898824206 147850733917122570)) (.seq (.w4 153335664852413138 257908063958149034 381611651797813130 363362778254612038) (.seq (.w4 117871793423974661 161366527832174786 32024421092497074 147291426099627410) (.w4 20337286608916530 353121483031522 64672666335389710 302245479358990122)))))) (.seq (.seq (.seq (.seq (.w4 147850733917114446 153345852514839250 122940357390441634 201760394493888286) (.w4 161085143240347662 109851362919917482 451140141754287922 219491187811450963)) (.seq (.w4 97746672034579414 137717888003936298 430168009516322638 144607857482346638) (.w4 153344581202684638 138418856708086946 109857332774636966 34973573006165798))) (.seq (.seq (.w4 64248641548132858 147849213315974938 385704292050741854 201894049697306214) (.w4 145878901657899054 161080062117615058 451139772181587882 30476367512044190)) (.seq (.w4 204984459022504018 119556507245549550 353193695717956214 188527510176732734) (.w4 357268112247689306 196826542333559454 64821525538606494 321198299649085918)))) (.seq (.seq (.seq (.w4 253971532174426978 155022435794885802 6270688902194650 351863059055586) (.w4 161356919863972194 242289385310980730 444523869128432450 147291425917964366)) (.seq (.w4 357267029963116594 122653440885855470 64821525538606710 353152937935704542) (.w4 217404838449230 298865563488948330 196686637955489858 196826542333695058))) (.seq (.seq (.w4 149649540458549742 209912513021945622 215543954122019306 200204839059789374) (.w4 63546719206446658 32019309817047894 316030941729722862 451138470793778414)) (.seq (.w4 144187559544073462 69456061670164310 192323655797114654 206398718711240366) (.seq (.w4 74880642920374 3036874877641710 201753303587694358 201894045402469618) (.w4 183175426832007838 389916954735743690 63546951134679050 50179024250022742))))))) (.seq (.seq (.seq (.seq (.seq (.w4 147291426063319950 209914643626004530 357275881883245286 159078423701688798) (.w4 156573692068305326 94372275098419202 102106428769243574 321102383243792542)) (.seq (.w4 115761096330381086 119699710294962522 188664760164230126 389915374187778762) (.w4 63546951134679050 161361640050731862 32024184687372134 404976574613234454))) (.seq (.seq (.w4 188518585284628974 323665950473007638 313213812220825909 147854397639430302) (.w4 323633050911846746 209914643579343338 242284514725397390 147291426100942438)) (.seq (.w4 357267029963247666 23585888202462446 63546719239738058 451138930278476630) (.w4 206396008476482279 242283999511259978 200204839059789374 188528768576460354)))) (.seq (.seq (.seq (.w4 63546951361826826 451138930278476630 409057923314129639 149686690596458758) (.w4 42715144426164534 340941077588809206 290554075895243414 140530645028114926)) (.seq (.w4 183034693731684494 404972842209841866 188805098218918370 147287534966871618) (.w4 196686638318555186 161114151422596570 393020497999761833 82966688706007350))) (.seq (.seq (.w4 385703570523762898 158259982258737166 316026715288568414 357267029915930714) (.w4 409102461970092510 161219309199756809 49473047772728794 192322706368956190)) (.seq (.w4 353795920565598 410041466284353010 226248717744155230 362474081035553094) (.seq (.w4 216667959775138218 70865068568816546 409058022178883342 22452407691186334) (.w4 188803753728213598 147287534966871622 160944221128953906 347388726482112630)))))) (.seq (.seq (.seq (.seq (.w4 159107538316628078 393012032625248798 147849256401178622 158658328694034926) (.w4 140251802866358618 338262937811751138 200344240832322790 60588556445880462)) (.seq (.w4 63826678245687306 49475349988181778 316030958606815714 188522596694298714) (.w4 209105634951770646 301390733645260797 184166997354944310 216388417677759610))) (.seq (.seq (.w4 192319287548511898 252980563930715486 390760185799973462 316032191418930790) (.w4 161078580306579546 122655008581292174 196549126341461774 353692752352726)) (.seq (.w4 64108032743909390 72050579277594 307159574827573754 155026855689523278) (.w4 451139772218551018 54793993542641578 152073756058527854 184442098604509506)))) (.seq (.seq (.seq (.w4 161505719093238630 37647671445757578 386540243038310558 316030477727372858) (.w4 357266566060774638 122666140865860066 196549126341461774 352911068304854)) (.seq (.w4 306033670627469326 146868942865106410 147849643232538634 149675468127120227) (.w4 147989327317542826 188804269489729678 92399076833433146 138417426595515222))) (.seq (.seq (.w4 64672911080621854 159532065882048298 160944221128955118 32159832506797743) (.w4 142786769822224046 7534324120627870 274930767265343550 147287534966870326)) (.seq (.w4 149116284835270706 11614706178404562 360780562140693474 63967144879395294) (.seq (.w4 69080690114898526 149674733689708633 153340110024546958 302233900482243426) (.w4 432708418233892874 390797315649512214 0 0))))))))
def a6 : List (Nat × Nat) := [(1832,42014784395051786781851677),(2422,1557187596781339967514683558356237301807172888236604768300),(1144,123706601766956),(2906,1053966019405946924),(3124,1157548810835468332),(1485,4549701872980994679845363844006043354201948201),(2776,14909120269318833649530350966898186972221683684528915098246049595314765830)]
noncomputable def s7 := ReplayFast.carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s6,ReplayFast.get4 s6 0) p6).1 a6 = true := by
  simp only [s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : ReplayFast.Good4 f s6) : ReplayFast.Good4 f s7 := ReplayFast.splice4 h ok6

def p7 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 196686638034266977 70866241309709786 147858198446409602 159080472684204510) (.w4 340944084031439750 286616574810072878 13585898902196450 158272235701997554)) (.seq (.w4 37657073120779958 188803908657029746 147287534966871618 161078580503449650) (.w4 180644248262611086 51586296151610454 45528588265914502 115758540605825958))) (.seq (.seq (.w4 425101120542803746 200344726258389070 158656585181893874 134055152849066734) (.w4 159526855879496082 299430068417794538 153338224709804942 214558684089616694)) (.seq (.w4 11612799242020170 425097594315279578 183174322935235862 169246315481601106) (.w4 316031787692141410 196544354358990062 63545138841195994 451138930355810558)))) (.seq (.seq (.seq (.w4 134059860182346595 158262000846177106 159535746461798890 12184854756531770) (.w4 196826542495833734 34973620480577614 147854530527559690 59606769695108107)) (.seq (.w4 298719758033162678 143350935392953230 10072216035988170 321093969104930490) (.w4 250206972848574570 215830488519616145 72555030939370374 9640923968383034))) (.seq (.seq (.w4 120687324785744838 82972538621988950 64109042314055990 115757651517179578) (.w4 45400812943638534 321098169719391502 200345984551953026 316032139868575334)) (.seq (.w4 196825829335700718 149116284640634794 74944875132170450 160937830208440078) (.seq (.w4 396708169858757142 229481466696376753 144049674942481278 72557423050827350) (.w4 119702063624949718 282110440886052922 143622901084269486 316030477728421490)))))) (.seq (.seq (.seq (.seq (.w4 148277846892679258 71859907569586658 122655609536972766 67630979684838242) (.w4 143346885409572622 57210856334755466 63967145151102986 302245479543155294)) (.seq (.w4 35542222504662482 211568226533378 396681815943225882 67664059539862038) (.w4 349285919871540873 156571432987333009 51164113636492958 161501187818854386))) (.seq (.seq (.w4 286619263459331986 298997685244989930 384145038522917474 10064222971823802) (.w4 146859580117681594 143353237658216462 147287534966871622 196686638318555186)) (.seq (.w4 148271855610172890 147858151281463778 25410840442547042 145734706436580350) (.w4 141617427479598546 8237676687855750 149115816624333174 100559208549027962)))) (.seq (.seq (.seq (.w4 209075862055883106 152067107558595814 45810071797039462 5982968955740542) (.w4 49479885186205338 63824534750953478 51581356834883258 147146917593678154)) (.seq (.w4 353787337974298 386539993948169714 384156179678833246 200627403724755658) (.w4 147287534966871658 196827379864768562 149116284640634794 141796762651799762))) (.seq (.seq (.w4 451138930629084942 225958879188453702 12600366969983202 424541099935604882) (.w4 158260823956202182 70305292518232022 66498817605570870 351863048314882)) (.seq (.w4 45529975536955402 183179219436507214 396673290374156222 316032187125796826) (.seq (.w4 196544354358990062 161084958380463574 63545263128522962 451138930355810558) (.w4 364159090836548619 225113871294992870 12888005262250478 385977241541349686))))))) (.seq (.seq (.seq (.seq (.seq (.w4 309699257831330930 2322200821433834 384142976613557958 307161142473588870) (.w4 146859580117688826 37660483348008958 396673178940024122 441284334004022114)) (.seq (.w4 145739791854276714 145878901539152662 196827379864777238 161078580320610218) (.w4 19329688630005902 32160335155238086 161500758487142358 341788229700224974))) (.seq (.seq (.w4 155031944962181446 200205234209369346 145878901657900650 196826542572638350) (.w4 390337363245467614 20482220435244406 353692740943886 206396008800388186)) (.seq (.w4 188664356581741814 441294165282723390 59436836009751062 148971612864315698) (.w4 370785551160738343 440018998046032738 104921960220659574 64109042308155150)))) (.seq (.seq (.seq (.w4 314623223316286914 200205083854836194 159528290587972010 147291426322456198) (.w4 39195401276952626 341785669974566710 357267876080849038 200345572253045214)) (.seq (.w4 451147486152169026 198097904358174939 43136631013181082 12187221108392850) (.w4 145878901657899318 169242420056756366 161083540903761370 39336143075869994))) (.seq (.seq (.w4 353692736880970 212731883226202 206396008800388182 200486666223817974) (.w4 341785670248770258 160944221128955118 359096084773908699 169242827806282218)) (.seq (.w4 63546719193208282 341785670196996950 206404954999820270 160944220884644094) (.seq (.w4 200486666223817966 307591733534765590 271838944999835250 149676850812489110) (.w4 148839607032677694 143485522319317598 52435144883253466 72166220562682)))))) (.seq (.seq (.seq (.seq (.w4 39196578065874954 310822486172697694 183034693565753142 169240611602761486) (.w4 385704201712642902 200344365601206526 200486314036500070 147287534966871658)) (.seq (.w4 357268121121919026 315152540204339678 204988534940575282 10064669709375150) (.w4 39207160865172310 424966061078941002 201753303580483982 196686638086427890))) (.seq (.seq (.w4 180782816516450218 452686698329904210 451139772165458230 159081662119880618) (.w4 362334331047717846 9640924196311266 37651846070475718 286613404774237606)) (.seq (.w4 147144709968695790 121812017897615270 51581782039801782 122654110618681354) (.w4 64108118592653394 147848264187061158 432710973998574422 202174992333344846)))) (.seq (.seq (.seq (.w4 201893684637275710 148271395853116182 188522596745155042 143346043517743638) (.w4 149686098085064959 356226812280966 441287559772318466 196825829335704342)) (.seq (.w4 188522596745155042 441322490738061846 55950670329221545 158263658746545886) (.w4 423695137318963470 64115394236317810 355014804876496174 115756728110092446))) (.seq (.seq (.w4 360642162134406 45530740113223474 321094519028650062 251720910172922498) (.w4 386548867045593194 200353281686580482 201894049697306214 196825829335704342)) (.seq (.w4 188522596745155042 441322490738061846 391186461176050185 22452459222796598) (.seq (.w4 155035810428027486 316032191408182886 451138470793778414 200485467902125994) (.w4 22454177209684279 199856142 0 0))))))))
def a7 : List (Nat × Nat) := [(2481,111225898279991042988695600),(76,2292852807691071813190417019652561627583969372695335002126),(58,8044812036164645789513741714713551345218379951676495897938616880552505237809097957382),(137,2341933075701829527111250353333078615740582597675289141262),(1424,141302345072684),(1101,123706601209886),(1524,544485686464584286965819833385031035133996)]
noncomputable def s8 := ReplayFast.carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s7,ReplayFast.get4 s7 0) p7).1 a7 = true := by
  simp only [s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : ReplayFast.Good4 f s7) : ReplayFast.Good4 f s8 := ReplayFast.splice4 h ok7

def p8 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 261109774198183889 293345578191094106 34423271910212302 31886599835295794) (.w4 142639353607432378 226659870482698642 149687785797782830 10063273930597102)) (.seq (.w4 633673051341794 321093969147265034 424961332319293546 204284181755539802) (.w4 63548561663397278 387384281420993226 188664760162522738 316030477728552506))) (.seq (.seq (.w4 451138470793778414 357268120884942290 155028461754323422 272259903333635691) (.w4 88326227938843374 159529059049869726 64110850168259410 349531351597523854)) (.seq (.w4 425110552368712922 145880164270551386 188528927488415186 196826542333568938) (.w4 324190619200557483 324905379139617710 10634294299005418 60595196105392426)))) (.seq (.seq (.seq (.w4 409053520642244614 49188948364821590 353193489816686698 122657576698978702) (.w4 63548488751322194 316033712014430922 196686638034260058 143627337923106266)) (.seq (.w4 83813815105556742 188522777279796842 43143248351441430 309657743581971346) (.w4 147008289062327470 161361786077512546 2749309905210694 64117649059155366))) (.seq (.seq (.w4 302243095660265758 147849213315974938 385704292050741854 200623838856417506) (.w4 145878901539152662 196827379864777238 200485467902125994 152108201804370230)) (.seq (.w4 64110605427218413 161498220309843270 344890420447095630 37647963473117254) (.seq (.w4 201892310201471134 357267029966786870 145884051179247066 451139772218152518) (.w4 106195124932284506 198379910910685390 196834333431105094 272087216549859310)))))) (.seq (.seq (.seq (.seq (.w4 352713468354594 321105535504155918 29348110864818818 31177865802093206) (.w4 56547266840168882 163618903411200657 110835881308522886 292675141266509014)) (.seq (.w4 63826407392353894 109990210596449858 167127930011847014 114069673575647810) (.w4 300980787953605922 146163193891466694 187394008079863770 301251430833787594))) (.seq (.seq (.w4 188523846545377714 64390164817420659 249600338759980262 104501835084537602) (.w4 188519907986706410 194012544195695874 114071997187530499 438297468841167478)) (.seq (.w4 63826424632381286 227751175465799086 200771211269868138 416939560747636310) (.seq (.w4 370749929810104922 309106024985331442 182752793561989166 414272172470992943) (.w4 167701424418522446 143487437940526250 169242840736142778 30474208168186954))))) (.seq (.seq (.seq (.w4 309170629122527518 127592339712847285 167688771365972302 20489908311233734) (.w4 415529210494660154 297870909274129734 322088589342748006 146306053275846390)) (.seq (.w4 195842183037129794 12179369915389406 154179179094544518 129804583774529450) (.w4 66643064180644970 106479255401334542 127588469682801254 187115608240759854))) (.seq (.seq (.w4 223688495797438 417218060352302650 297880044669568326 252133124127532022) (.w4 195842183039225838 182752793511138782 30474208289816922 181914106617332886)) (.seq (.w4 370082537138790994 63827803311771070 63545791429938806 106471803674888754) (.seq (.w4 144476968285440614 148272521154859062 352342214400320503 412295594266008966) (.w4 147846632215875966 320821565118284374 146020111328030138 169241990483219506))))))) (.seq (.seq (.seq (.seq (.seq (.w4 368532492019799114 323912374165121374 182470678530827790 196968082992599022) (.w4 142778553621353162 154179179094544518 146025991245734482 309170629122527914)) (.seq (.w4 47793019880022253 182475587704532538 196968082992599022 148830265620632266) (.w4 181914106617332578 355472167573065818 320811106907926097 355433508533503694))) (.seq (.seq (.w4 169242845032420418 357266819338015818 411873226058863666 357267665569909350) (.w4 203584626079371890 257238495919411870 32590519242796621 169242840736142402)) (.seq (.w4 193175471306019914 122663117275470042 169100548679993102 68049107640194122) (.w4 357267665580264790 32027659440923347 30193158671241598 393576799352455218)))) (.seq (.seq (.seq (.w4 412443658708660758 203581280507334942 201615546842420886 126738173812349658) (.w4 64109299757811922 122936135315556142 340668553253424558 190916237845403866)) (.seq (.w4 357266570396243202 147289875599921862 82968230594548786 375278546431815251) (.w4 52855295876730894 16678811880988346 157555633246372586 145603057125622870))) (.seq (.seq (.w4 80723315756569158 195701454188518958 68048759687022626 385552688061420234) (.w4 146028332098981966 169106995203347506 143486226760668234 296891454977254615)) (.seq (.w4 200060416493816058 110131016756965266 63826416018982670 123078702514775278) (.seq (.w4 203302034710269346 146027876908209462 142782706821700978 181914106630311082) (.w4 287574606663585774 310682813790102514 94364539657458194 407941377882132494)))))) (.seq (.seq (.seq (.seq (.w4 147574009111850442 291964624909964950 388514931423385186 126737494967389898) (.w4 64670832330870206 123219422768465702 191198709190561194 203017480224714150)) (.seq (.w4 169100548364774994 148271438912623690 181914106630311082 122656936724573779) (.w4 147287607895464070 373037169636644490 11611111464705182 39337324144164874))) (.seq (.seq (.w4 195701445598585222 390204176327971530 291973107426994894 182470609870327894) (.w4 155727012435399366 357267244665609586 355437652083053618 66646513290916162)) (.seq (.w4 165300580402009326 408216981467377230 32161997492916754 390200237847551346) (.seq (.w4 39336143046779526 385555514231038342 182471730825203766 110555448859660366) (.w4 261988561971517214 144476968290813898 71567454604042886 250454126693517846))))) (.seq (.seq (.seq (.w4 182752789168599034 155731161336582262 417225194471756850 93664746938797226) (.w4 193308848163987702 110131016802309686 123085084781381414 146024634104352162)) (.seq (.w4 310998146102267994 271695033515844281 154188370585519970 393572757835026962) (.w4 352344151270961686 169242733369300634 388508261231957602 64107873816481210))) (.seq (.seq (.w4 441150000338110222 190916237875553746 291969409501041922 182752789202669622) (.w4 155727012371435638 168115424770731602 228742514102314922 342203205265589814)) (.seq (.w4 357267665467549142 113367528097359319 228737063952127026 407929321818488834) (.seq (.w4 181908334420108558 266771961863415722 436217780099288118 386678218559000010) (.w4 64248628489695198 333798594394401374 0 0))))))))
def a8 : List (Nat × Nat) := [(1524,66465476979475863306604767178765246508),(19,86442881931260814988386315),(1339,15100903468),(3123,1094416072420151636605923598493),(1505,470998318254991815729205585777652058554399),(401,2623808232475781565738960597251796364651727715405144621087),(2140,320288177439867969938470940870202940441021509374672927),(1984,42374274382318464918655985816253325356),(1337,1228113596884491285908331798673),(636,9756472921734886856081501643849946),(3182,8681455672771734313145308017688620),(1429,8634103165422302462091),(2840,65468657468973687530120741241320063006),(2634,309519164890677054954038091805),(11,505121550812713109253586657297),(2369,344185717895123634210757410847),(2228,348491517433463836924972233989206099730462),(2964,5192925804920867196176207231197261),(2074,5192925804920867196176207298306125),(2421,6511282395002455442921861014749231),(805,8301976195452313141325),(2371,104499885279684645061939535545121815164623298589277331982632853520)]
noncomputable def s9 := ReplayFast.carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s8,ReplayFast.get4 s8 0) p8).1 a8 = true := by
  simp only [s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : ReplayFast.Good4 f s8) : ReplayFast.Good4 f s9 := ReplayFast.splice4 h ok8

def p9 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 31178930843231501 146588003996238170 167842578180807126 139686215842337438) (.w4 106899079891849358 83813828248408646 259885123464800146 357267081452654726)) (.seq (.w4 412572838452858914 138418955601783534 63827829322745630 64390938229671698) (.w4 146026910586963746 12174744248193734 437523218307030386 1488161080154029))) (.seq (.seq (.w4 34844251481243654 27521281013646298 357267665605431534 334781222434443242) (.w4 83812896113242049 394147922696938794 142782676866764662 412577498691605010)) (.seq (.w4 64109797980442022 63404177805486882 436217788689484874 386678218559000010) (.w4 64248628489695198 169100548646578782 364450580670420042 126879976473170590)))) (.seq (.seq (.seq (.w4 357263065932698278 181907698629542718 64109909587068686 63685661351553826) (.w4 64530112064073838 169100548647627358 80871420433482 249044625753309414)) (.seq (.w4 356712605493170846 145599286241987050 189226683834111586 428202752808528830) (.w4 155728562955945878 135181735871852690 136869576175978970 64670823733201474))) (.seq (.seq (.w4 388507805906700062 146026790331558638 144330651722912454 145322359652944466) (.w4 147289875456921578 377258366709896242 188519693247131018 208784594577723530)) (.seq (.w4 301963819832777010 71229921363062 43559878347392638 219844358767330) (.seq (.w4 324760904945436226 148831352135426774 357267081452655682 147289875456921578) (.w4 169242840692102194 377258366604907594 144330651689885042 357267081406261738)))))) (.seq (.seq (.seq (.seq (.w4 373174303726867506 14707576687100362 34833599962480654 8094233479283666) (.w4 60176720532415062 145734530375026150 303365632831324990 197108425345143874)) (.seq (.w4 144046707140006602 140257471348441718 70865013248674 412583459794135458) (.w4 169241354628829894 265224927201662026 92968632442884186 377569048463217170))) (.seq (.seq (.w4 379087941860534769 377532824662245606 162767262661675602 169241354522529770) (.w4 357267244586046538 377569048267660658 59751638881610261 26952790537602418)) (.seq (.w4 60455738838822290 212169280128490 368802642214725262 377542080051217750) (.seq (.w4 182471284273645278 265220688147059782 197108863386456154 324756880593588938) (.w4 357519927287556010 148138788730375402 167974846105456290 51162588992179174))))) (.seq (.seq (.seq (.w4 145170923274572358 410472144190120974 450439318732090430 162767352891510838) (.w4 48071436836343926 347269759002411998 451134686817615922 265225373978269154)) (.seq (.w4 181914106630312026 193595202445542695 213578156049370838 122656773500902814) (.w4 421440348155481142 167831986858822630 62559735716844198 168112345171045842))) (.seq (.seq (.w4 145739246364463158 143345566776365586 451145274019742526 368843323989630322) (.w4 377568043490552297 122660033482397237 421440348141718582 120122717085306742)) (.seq (.w4 146019896852416822 168115424693916358 368805253324409426 181914106625337834) (.seq (.w4 147845408325936143 12186388033121762 169248351340536846 29207403427861578) (.w4 148272495364742514 376134336091826667 34696599355199518 413275636723548806))))))) (.seq (.seq (.seq (.seq (.seq (.w4 142782629545062910 63547028396507966 63685661351544586 436217805869878494) (.w4 381611668978208202 182752789168597742 357267081406255110 12185314399946710)) (.seq (.w4 412718235984403826 163749315739823587 99434091688563270 357267665844113438) (.w4 143345489304425158 410861312116851518 357267665591537534 157565666553671071))) (.seq (.seq (.w4 410887630903128254 168123542369665066 182748000526478802 147289875456921562) (.w4 181914106625329746 412759390631299030 254109981510410285 5981804988269534)) (.seq (.w4 182759352050319366 26530629342401606 39061501625146423 276761063272416038) (.seq (.w4 29209001168147934 34805791147492830 330381660005269510 182756075040349238) (.w4 61855017507951682 184014942784885831 100558393865474430 140249337721197222))))) (.seq (.seq (.seq (.w4 167842041615682942 147569611078964294 106755537515778630 293097843478958762) (.w4 70592445546825622 265224244330836114 181914106625331290 88737475427642830)) (.seq (.w4 63404177805478966 63685661351544858 388507793034782086 124214145860046826) (.w4 431161096059291438 381611660388011230 169100548639107790 12184278191805514))) (.seq (.seq (.w4 81567689138835786 388519604182255774 146026665778555598 147289875599921862) (.w4 162767262660759586 230567647569848234 207133248569939710 113369164453847761)) (.seq (.w4 313748618657207346 48202643779690830 41312030004942302 8094147443066007) (.seq (.w4 48238639606079878 232710482845178909 145739237787240194 391886888669451331) (.w4 139122900708435870 114502529004382111 109849116623448342 91834022294390542)))))) (.seq (.seq (.seq (.seq (.w4 150521967299200042 144472750878429806 281834514946787926 105662563073856938) (.w4 13053799331735153 238455058525139433 13732472030071686 190915512039706906)) (.seq (.w4 110131253213341602 129594945261734098 346294784334172821 300972949409437058) (.w4 201610835159887302 208370611373542582 92256801715850874 144471556719315210))) (.seq (.seq (.w4 169246766235454038 281834514900391386 195143430519328814 146873288565427126) (.w4 61151694981112714 356982677331185946 90286459719061090 87330452912670486)) (.seq (.w4 252131607817950222 169241423350538058 287080194828998106 207525056767143909) (.seq (.w4 110131205786377234 102531664839904082 110696393478280971 407793205498284606) (.w4 369930822552202822 155588512722129494 145742270098768242 87330452779898062))))) (.seq (.seq (.seq (.w4 150524750465410086 287075247177667226 416830546831804061 341224098753094681) (.w4 167241245316941470 207557161527221522 143205095270455661 91416697795446926)) (.seq (.w4 270568493672111642 150528680437290190 169242342519547818 154010272094688730) (.w4 143623021548996710 271098377733084586 308426207882314006 300973035346007818))) (.seq (.seq (.w4 196826542346145314 150521533406451334 271175892428199338 129834797733186741) (.w4 301117041240641134 86485181744750106 241861430456683718 81422467800699478)) (.seq (.w4 92259778208797998 110694443456734246 195143430465852622 85640799709863451) (.seq (.w4 91976649566530150 125477244169167194 412294984344735266 396251438693686810) (.w4 85169462 0 0 0))))))))
def a9 : List (Nat × Nat) := [(2682,306288361906577044056832807369846919905309),(2919,77077322963117261640540166),(1037,2843651301174561027586536366566095708701966365),(1471,22801118759908658099739859566595432952675355430432904368472110),(2228,42373706417896764561627489274323116062),(293,41873501439110189519405020556789391389),(342,10506553119854976804958581245165597),(1296,53174718076058051576468328551580696597),(2535,347130055983359102554596873777163764023342),(750,2843673079246125233474224042906041617513832512),(92,4685909887318870859781),(2460,539779639639312924125683752965),(1694,124527218602572051773628556),(2039,345766931963728017811144582992622888509519),(2961,7748509380522791348895250800713790),(2310,4259788081074364794181137700912981598649065477),(1474,5620122668424927160434789843788859564448350273),(649,2495567295604805388687265656438682416850457057267004316468958773765176698355297559901249029293932549671059473)]
noncomputable def s10 := ReplayFast.carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s9,ReplayFast.get4 s9 0) p9).1 a9 = true := by
  simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : ReplayFast.Good4 f s9) : ReplayFast.Good4 f s10 := ReplayFast.splice4 h ok9

def p10 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 208227266740029989 81419237702175818 93102253170562254 357266707960760754) (.w4 109848110485444010 207528393903118846 416803995441759950 196686637927571886)) (.seq (.w4 169242419817681078 203160755769906650 357267227395036542 394848220264764842) (.w4 290562799201617578 167412235302405838 253682477509705734 53693209466049110))) (.seq (.seq (.w4 299420529042457290 145456895069594538 252841003301013354 142361791488795878) (.w4 150524746195868658 180642521608950426 169242419817681938 110135225882187226)) (.seq (.w4 449305688062598163 315186714074744546 143487867436872062 143352034818198478) (.w4 163618069971251583 354981329306306 431440775773883190 165159787083006818)))) (.seq (.seq (.seq (.w4 146300112429356458 126043630395789210 130256598176305814 203590303964662978) (.w4 148279526473281362 136589853585248238 76494069871484318 189225081810915926)) (.seq (.w4 150521855915012090 252840616762610378 166004980753041174 325602134614941662) (.w4 390876795004193202 144478325531806770 300864716370259943 300831082213880189))) (.seq (.seq (.w4 187397005988278246 63829044517997142 167556739627420022 432112879187339178) (.w4 167411724314423310 416798622339246046 49891459006014490 29212802310672490)) (.seq (.w4 303360611954655618 169242419830264914 357267227531744730 26815140058338730) (.seq (.w4 143625113310269994 239047732970589070 75655318708364518 31323864500602730) (.w4 135041788578181502 85218497050904786 87330452779765742 166004980813866022)))))) (.seq (.seq (.seq (.seq (.w4 85257688876130270 60875597291258193 325738787534999526 332360497428501142) (.w4 265081900575819146 13023318248723082 66784531986972742 183175426835548678)) (.seq (.w4 87337548114629322 195137640803402650 292249561606038311 167239488626692214) (.w4 85784148863424826 114641192161581634 267617434733315110 22730163120049230))) (.seq (.seq (.w4 132788639909349150 62004649769503938 444949263928466722 56515295203896774) (.w4 272970501385033006 187401627407026770 79449067460300806 146159749382736954)) (.seq (.w4 325600588277289674 167549296324708786 12882227237328298 195140411239764590) (.seq (.w4 311213655745693546 198098286664812098 381328226846582438 228347633598541066) (.w4 167130571371775730 92959986626662926 200034793747322282 63546336918575030))))) (.seq (.seq (.seq (.w4 419224278152709910 118010340452928765 416516696470653038 200071351699180606) (.w4 200908900174990678 104077415297101375 352413133378798 379226368788202766)) (.seq (.w4 435376580768109654 81700077215361630 81418584840538322 298052642263864622) (.w4 274790351957725417 307301686694051842 180642156341698942 187398058313723990))) (.seq (.seq (.w4 81700077120984610 30472146631723090 416945368849882755 41026358841376770) (.w4 154046666739229466 58628247357137691 51439554141560894 49189193338521010)) (.seq (.w4 30475664430801690 162596160849776922 21885330536340770 370075378519581026) (.seq (.w4 298016332690041438 167129257238794898 149115618912571454 146443874449825982) (.w4 189227379394942270 166850294840497454 81982939300827226 63827867677034258))))))) (.seq (.seq (.seq (.seq (.seq (.w4 63546719163451658 64390787590457606 87334922907257106 21335149262604134) (.w4 114358385621009006 264239099112526478 114914171518390362 201608932471803294)) (.seq (.w4 111962571472835954 63695359442228306 221176893762901466 110129577926528082) (.w4 300723312941272374 159958667836592309 59189328953148586 165155444733051986))) (.seq (.seq (.w4 449315158554386750 300693338317989490 374295849320650194 81700077041162382) (.w4 180639983130577978 63695359442228306 166850299032831766 300725529113333894)) (.seq (.w4 288728710806573581 114776522133940210 166993093868064830 70676161698158) (.w4 353181923212328970 155585665186210670 65941511352033634 81277838817168578)))) (.seq (.seq (.seq (.w4 374295694820316770 183034616300901750 196823321293034186 259876473118200454) (.w4 64390787710259334 63828082466556178 416939401926510858 42015021649307198)) (.seq (.w4 59189328953154690 165155444733051986 449315158554386750 235531881209472626) (.w4 122654733476897122 431153794630485774 111962571472833750 180642461334443658))) (.seq (.seq (.w4 63695359442228306 154038111020717530 110978259247897818 118996907292428070) (.w4 166953263357560598 111961222562912806 122656352635133146 221182120658405134)) (.seq (.w4 81418584888904762 110977404598556298 249566138957629222 271418974479781970) (.seq (.w4 103382669709213974 165167487820828470 90575721631516454 32164432629798666) (.w4 202878203006755178 148130100000396598 262414214871455330 71004878329417410)))))) (.seq (.seq (.seq (.seq (.w4 87337754149193538 167413240382557694 196826542295684302 154048242846335322) (.w4 162625026398556806 61573632925801115 233136754171122330 241863569578723126)) (.seq (.w4 138563700366449778 109848970553658446 63826390206580518 92115505860774478) (.w4 105907642529679934 93670735081836590 389466800250489202 272403466772219570))) (.seq (.seq (.w4 165166414107975374 28790825810077686 321242454714548762 239610455183401838) (.w4 183034212652749326 12179799412118614 166848993624527426 95211932471696027)) (.seq (.w4 29917692216805718 221179909008463242 137015588056667702 109848571143982398) (.seq (.w4 84375502320502566 63827210569976342 103374359123659254 165157476369369718) (.w4 3036793468686786 187397074744449690 12179799412118614 154041929428832834))))) (.seq (.seq (.seq (.w4 24427344325087878 52715520228005618 299419025825399498 180923558318637906) (.w4 392693544779453522 27518983036274486 275611172887003914 63545963245148890)) (.seq (.w4 201579680552787858 92256801988482850 325714178302347530 332388797099742514) (.w4 192750579679955773 187401906803249230 145317463396257742 114774910520494930))) (.seq (.seq (.w4 191059204592570430 114386874063588546 435238892629465205 65234113029277878) (.w4 203297782684911374 80718831707428486 300837189820297286 4297194392064234)) (.seq (.w4 143623021344260494 63827979418407558 87892895891664198 189226146735793190) (.seq (.w4 2612715592589674 434848617500319970 4581125934743833 180644248063912094) (.w4 325707615641080522 412063886 0 0))))))))
def a10 : List (Nat × Nat) := [(3065,328071251962842379024033749591134357938310),(2137,163816975730187068092162187),(605,345766931963728017810480491191073508515919),(306,49511200436928195400519263175523024792312241979423),(1835,68459562441308733963042839052700360721),(2709,175118224541532254352693210431842251760434087150968885),(2978,8417833879732631093417170777145440),(2959,5172579017598989796679333480489117),(1952,2544113227425058017387836108529700027205627413748760715293),(2095,4627751754098221703890689696689301937799626817),(788,4627716361574962879746301163678856752317136961),(1702,22016232571714339165114971763711049090456263131201),(178,18636376195512774230896909641697724989694208614405),(2790,21194048689565808851278817107034070339999419080761),(1958,34231758998254175295441367899391303814),(2897,90391682384986077749276143234782969990),(2361,6043820487328995868007924872114078900269727883),(101,175120599548631907648151058317761377815358808332443681),(3089,3367690228623760878995059282336672108718989317),(1369,356568744401276933548946989073),(3143,49513430849013806296217921388211814896286626308230)]
noncomputable def s11 := ReplayFast.carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s10,ReplayFast.get4 s10 0) p10).1 a10 = true := by
  simp only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : ReplayFast.Good4 f s10) : ReplayFast.Good4 f s11 := ReplayFast.splice4 h ok10

def p11 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 63827820474478877 107183557098802226 325601898129459574 280538501029890482) (.w4 61577760174837246 227366516194248398 193875947100115522 34278763391029278)) (.seq (.w4 34698145508955746 110694014002470694 63826446061996606 146307376046998730) (.w4 4442016462869130 2463857679990786 187404548263842118 169242415520488434))) (.seq (.seq (.w4 144612216879125978 22030220869440142 21185954913526822 287918310290690498) (.w4 24563684865675841 92816375986591982 321095931946797590 147856025252335086)) (.seq (.w4 180923558340796406 144612861152137930 22030220869440142 21185954913526822) (.w4 150519407517435754 96337196759949303 357969695417249770 300978541616506006)))) (.seq (.seq (.seq (.w4 370075580282902670 86486148076998454 110552709580261186 64390753230326422) (.w4 90847987970541342 90145116597324302 163611176628455778 145453089742852758)) (.seq (.w4 144613488169394166 22030220869440142 21185954913526822 150519407517435754) (.w4 240312613673279479 191062563252538862 111822289090185034 63545791446583118))) (.seq (.seq (.w4 300838890547906326 66788723734022258 162627049328150962 22448275805508238) (.w4 150523088329969678 374293353077641498 409899874073906282 2472687988050034)) (.seq (.w4 87330453057376582 183033448100078630 365851582921508714 4433233329590378) (.seq (.w4 150526425613146402 166850299114624014 213572641536782623 341189374908896558) (.w4 268320464849147658 56231144613294062 431157436961591958 132930081875103550)))))) (.seq (.seq (.seq (.seq (.w4 63546328290233762 371056907376985878 87618267375537014 352059867420493926) (.w4 162635437408200674 412291084225818910 146864080962006478 226387415085940862)) (.seq (.w4 144330995418204010 169242342572233934 442448072639976922 222442345926432341) (.w4 140531473981050998 242850152415072918 110131253112151454 146303407400618502))) (.seq (.seq (.w4 126034709671519210 167407545227086266 30469668376613462 147856059628979006) (.w4 192745086285447298 335178519993721762 144326940976808010 169242419815455730)) (.seq (.w4 13585542205871578 240595483668222134 136317252228032290 4863885315739730) (.seq (.w4 57069053676029046 9781566962598918 103382618338824790 126034709621182502) (.w4 251714716806877318 183034620659832274 143346223756939978 162625008996778370))))) (.seq (.seq (.seq (.w4 136589853554060742 294392136053104030 32160219100808861 353890455669248666) (.w4 60873711802329126 196540832627490834 13586757696688774 138844913428899619)) (.seq (.w4 85228508637891670 138875557836821710 301679789542019733 155585368875540730) (.w4 183175843494301546 13586259493327562 294397869883330742 167418790621555201))) (.seq (.seq (.w4 37506938260755098 148130671405344587 126034709626818142 63829559918661242) (.w4 353889510722316066 165164648985079238 362480373029737026 148271692070987814)) (.seq (.w4 169242419830396370 13585542205871578 93100513877495990 344430791257428494) (.seq (.w4 165169154536050774 84233880331683574 63544941145952918 92538268098963358) (.w4 91834563757804090 127590492932348926 143484470080769898 325598844423972842))))))) (.seq (.seq (.seq (.seq (.seq (.w4 143341546666398222 196826542337626158 407761917816017542 12879428097084366) (.w4 154050682305454438 325601898199196982 109848381323839922 374302644014357166)) (.seq (.w4 111824183176533302 409901085252585294 142361688363829362 207836119677084710) (.w4 349524385108660549 127306543754973262 144472750683400470 166850299114628134))) (.seq (.seq (.w4 374294702607339043 191057808712469014 110698042745758058 187402108369832510) (.w4 66642041938453542 9783095870399719 12183450178103094 332355948951572806)) (.seq (.w4 359520255656398370 196826542331335698 400436717895225990 155589676803362906) (.w4 444955105429620502 93100513877495926 370495812706701358 338100146695636838)))) (.seq (.seq (.seq (.w4 63837836591041330 442833915283448894 148271301288725658 87337548063904974) (.w4 401703441290168918 146160329240554674 113226971148889243 390900321776905454)) (.seq (.w4 111687457093135602 325600588268508534 127730577270573490 397912415310516406) (.w4 84233880121189542 63544941336923282 92536846536215602 404844921207589434))) (.seq (.seq (.w4 187394300158875674 93100513877495818 143345029759833674 60306801015236898) (.w4 144756914195858666 147005411180479966 140109188461038394 187536798691430462)) (.seq (.w4 431297702008785462 92115793911296106 131101160173536442 109850722879081934) (.seq (.w4 370213118124558850 193731069194480798 155597553735904374 150519158637271066) (.w4 146167188277365914 87337548065869942 113544416304630358 190775496252791449)))))) (.seq (.seq (.seq (.seq (.w4 63545456421838338 126033575559236098 66645542411374570 144329758534339658) (.w4 38882196209732018 216253929087502002 169242346801013538 284193831802705370)) (.seq (.w4 137013766922641006 64395649820069182 227082688472221454 12324187620969982) (.w4 143202741672415558 66645542564990954 166987871357702150 166002996743315274))) (.seq (.seq (.w4 287005265876946074 148272035859598266 92224581943497326 200910691395243822) (.w4 166011156932138770 154005461684391066 64671643235623986 381621680546846422)) (.seq (.w4 40755955428464210 182759214461297454 411873423649899418 166708324670182474) (.seq (.w4 162315179820126874 165582068215655866 31182606491823674 78322793890220631) (.w4 362055882954608590 32863215277513518 452407246972584782 308853518724837662))))) (.seq (.seq (.seq (.w4 196688321583318790 180923558334507102 53129190002327978 4573974859416078) (.w4 321937161379841326 16547819688367186 5849421191512074 492798109220866)) (.seq (.w4 37515326226759818 196826542346145974 439137637502358150 330524811299854114) (.w4 123782488753768222 407794863355662022 163610012519173778 328130341038920278))) (.seq (.seq (.w4 412577953783025670 412296191226613838 325601271292694634 209603392519344654) (.w4 63544983993788814 66783127319161118 147004784398373314 167267993368724702)) (.seq (.w4 7117068168663702 492759492396146 4860406183034902 42014652141338770) (.seq (.w4 241024045026971726 287883697469727650 152354329249776682 143346223713817198) (.w4 195140222109028334 407790143283701855 8455776313026 0))))))))
def a11 : List (Nat × Nat) := [(1993,45309238303343107699244597250921470868054625288257),(2045,280426569713584298723204458914913620066332),(3143,2687520222992653744655813016447388240985718812),(2504,180358164697564197799242812418477940625108638883782661),(986,2687546084784927931421812359090184198808002606),(2688,42374274412022678853319646123316592764),(2514,12103502811861717992605290036135696771570341255422935207911429),(2381,328066433470782927814430299859300322385949),(904,180359078136087529614155005890442357314977247663759389),(2248,42014784273428756037869594),(806,4888565854469271858563524384620616),(2316,277703645271750781805086230196444018991135),(2789,579418507823841381284658118794),(2697,2819569409459591938289646268833818),(2251,42207126972964274479134554379761614880),(2958,272256801678067620439161757567434214334471),(661,10425371487353556237682937002377230),(556,975557808684405155713919336587),(346,18819108528895447655682130877871049028566576758809),(2583,23386524161183251834753956338500751296781286473760),(1968,1830051194779783729510752829072013258164435425151645130974042259988497)]
noncomputable def s12 := ReplayFast.carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s11,ReplayFast.get4 s11 0) p11).1 a11 = true := by
  simp only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : ReplayFast.Good4 f s11) : ReplayFast.Good4 f s12 := ReplayFast.splice4 h ok11

def p12 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 783996929777345 241022502968037454 277185148646266062 169237983242036226) (.w4 195143430519460938 106329120599868675 167700084160276938 325598844379267710)) (.seq (.w4 75652118891539346 317865515460790122 150665058457027634 392282542190176170) (.w4 39630154070069114 139400651873784482 376402419049236246 4574116684697706))) (.seq (.seq (.w4 313920012371825322 336865587597877954 277194459851860306 195555893564482562) (.w4 150664551635293626 143346709237666506 150700620863446002 206966526454728361)) (.seq (.w4 138983370180593014 60166867713200014 184859925913601510 230463927161520150) (.w4 4433388033745190 180781785629921386 365856895877059598 37515326047720138)))) (.seq (.seq (.seq (.w4 166004517155837402 252135808306450614 82263576723523882 195138246487117806) (.w4 3279842245680114 3457940747915222 51862233985422810 31744681227518126)) (.seq (.w4 27240175124027274 196686638097438522 180784985674159554 209245908434227914) (.w4 3738951700119645 136736409852417498 431855291943039338 341618248923944142))) (.seq (.seq (.w4 215686550258156550 148268509540976042 408494552189797803 286931417057664986) (.w4 267897320347470033 281831280895134894 17528389780346306 150249868245926770)) (.seq (.w4 144333881643572318 255547704471914362 145455344973720565 150944806971443702) (.seq (.w4 146161862534693470 395828599140978694 80444705350787187 254812221507968070) (.w4 292245983839062822 90567917514722562 438188135002081038 255511343282456782)))))) (.seq (.seq (.seq (.seq (.w4 75929930292070686 310823254999633186 271976066167281314 353181923176415482) (.w4 142360451403419626 270992613047470750 189086581971421598 65519019713047538)) (.seq (.w4 297449461315307335 27094996613929378 149259964183151718 149397377288186334) (.w4 50883807111221262 147989323879623518 150954607921007734 63826407411096534))) (.seq (.seq (.w4 79730211736454950 103796412614913702 196689241009492146 144330673360278978) (.w4 251713406817601402 169242351096106078 310820270031312346 187404170084161186)) (.seq (.w4 494159785825530 55099476169262174 146870347355455490 339118228146203634) (.seq (.w4 72130396021787426 64107891162422422 90426600092927766 394278812085455366) (.w4 21044861000683010 188946076173533790 195981507410333702 151364146219364771))))) (.seq (.seq (.seq (.w4 297312481923504938 80295090196516094 138424345867790202 195979381400341770) (.w4 118292176231141354 50035576709517322 399911790316429954 20483075020231886)) (.seq (.w4 353692740943886 66115917282215002 151367706388934213 297312529274969330) (.w4 75932227991701738 355577866433794058 80191164866039786 195981571801951813))) (.seq (.seq (.w4 31033151106353387 342069726229762250 195980523938580714 419436472056614990) (.w4 61995840780968958 117027712067899598 399344644050324750 143633458241931494)) (.seq (.w4 111397332023973314 50038183779701842 39336143046779522 212731934081834) (.seq (.w4 352112409642070 143486244131374170 150916624330199118 421724348581095042) (.w4 80295339564279190 151364146021602502 137157755660606250 142641256351207250))))))) (.seq (.seq (.seq (.seq (.seq (.w4 79881897081505582 116752598063591134 66078207207607514 118292176160240034) (.w4 111399728702623754 203867737364566122 399911790316426902 20483075020231886)) (.seq (.w4 60588358504480782 5982530813624514 8804393082880006 143351910146834442) (.w4 387525018682593262 149293271883518098 150238215875925993 412893011047558614))) (.seq (.seq (.w4 297314964335693973 20478831551119858 79589006059175950 82128122376556502) (.w4 395836012576313490 143486243810647602 353181923176416042 142361950350156418)) (.seq (.w4 230037424163166187 493206173587122 142639873311835230 149254612752216230) (.w4 271987276203109846 28503720244609274 310829521289674762 79626578578968654)))) (.seq (.seq (.seq (.w4 58207825992944757 429614946568177358 186690728722636286 244676742817191110) (.w4 67353791153115310 203578303870602530 188945797238429342 60588766544598270)) (.seq (.w4 64673108727246502 63546551660251358 149254612752206030 271987276203109846) (.w4 142360348324069626 353181923176416042 67384053428855426 32022363706298573))) (.seq (.seq (.w4 64673108652262258 149254612752206046 195989032491232726 399911790316429954) (.w4 28505111856485582 39195401252576818 146863947951449910 357829880247979982)) (.seq (.w4 285913351185699406 81289469869630902 64389340166686742 146161862473222350) (.seq (.w4 187396374599767350 493206173585514 82263138889303134 120405403375829490) (.w4 63826935873974623 148696460397187662 145455370596979254 195990522759421226)))))) (.seq (.seq (.seq (.seq (.w4 196826542337624174 68047763178324666 271985742567770402 142360348324069626) (.w4 352713741238770 120405403415282778 211014250543385890 64389421787458162)) (.seq (.w4 444664997385407758 144469349114121310 18799606641397866 196826542199734286) (.w4 143341400578664030 310819277888753646 353181923176416042 79987648892964942))) (.seq (.seq (.w4 159955798684011570 357266574696059542 80685027093452086 75932253953133554) (.w4 107913761364707618 204565948815314869 137151974673946530 63826424612720578)) (.seq (.w4 79881347681822286 294074171049324814 147850562268106810 82263138697159298) (.seq (.w4 107853585679584546 145465523757713174 303372375721579182 195982954934637250) (.w4 145736179671045430 416798960536883234 441850251979465134 345588163712844570))))) (.seq (.seq (.seq (.w4 145311991790633842 144473012721882578 169242419817682126 18797940177311194) (.w4 60588358504480782 39195401252576818 146863947951449910 145735745870565326)) (.seq (.w4 70733410627919411 165582171343629258 346566702894350850 195982954900029930) (.w4 169242351095981994 159422419444241882 441886510217106021 144612822451956677))) (.seq (.seq (.w4 204433354489662626 416800130000294494 441847215420416302 32022643023745026) (.w4 195982954934637162 169242419817680906 310820270031312346 20477877970599954)) (.seq (.w4 60588689180788026 146870347355717642 271979643761919842 399871826633624866) (.seq (.w4 290566242806499770 196686638247118542 196826542333695058 38913917967205774) (.w4 18063282890286902 411533906 0 0))))))))
def a12 : List (Nat × Nat) := [(990,90392676344390196512253297628875915341),(1791,62267206882543922826158219),(2298,3150964991214389419820754419877276585051023520862388224010),(1486,9939674150387039669561752398798643330661933700053373429975243423064899616),(2190,715975203524561329940406527007821240860682),(3068,318540521079530389223205030419872703676555),(2427,21270183513566204248902546811517272106),(362,10466003163182585430232278111682565),(2038,2453365120833211633477273919837459070690361372),(570,519993663700898627588945589173531789615120),(831,1597534001483340162986228416785961062152919646313057795404544893730832),(766,6066148457775640374136405904046197507898851390),(1932,298120587347928600872379469803574729760784),(1132,218867172516634825267969053121548399511977176613559139320369463343),(334,23203780703292098277703556484703672684140590129168),(2841,298121418947079045060094603268125467467792),(3189,324588530344949964829487984610287164452042093893571620715641561118),(3139,6085148752116273687719234236612620)]
noncomputable def s13 := ReplayFast.carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s12,ReplayFast.get4 s12 0) p12).1 a12 = true := by
  simp only [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : ReplayFast.Good4 f s12) : ReplayFast.Good4 f s13 := ReplayFast.splice4 h ok12

def p13 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 448887126496325901 180923554053820550 493154770686666 415426363380139102) (.w4 420183808196552269 17947188870844526 168955881226830418 357268095115137498)) (.seq (.w4 196826542331597838 368209611153543274 145465566984089986 18098440419873970) (.w4 195977478687752702 180923554003882042 310820270076924618 60588689180787222))) (.seq (.seq (.w4 146870347355717642 17982824134018958 113933733735374877 54537389548441822) (.w4 44129468277133774 19638924985180290 183033512573212338 42293507367178954)) (.seq (.w4 160336849164898762 144608420037987494 59467277580699150 42304334856392706) (.seq (.w4 160232063999608546 17948932758248742 357268095159440066 169242415484833770) (.w4 39476884857624026 20477877949366710 44544615508280766 39195401300804774))))) (.seq (.seq (.seq (.w4 353181914586219630 118292369434412898 147850502211832926 191055600902677122) (.w4 17245248399584358 195981855658028574 146869054604775406 189086212308404110)) (.seq (.w4 399911579831047254 160799755346154403 195982349191021110 642804316181194) (.w4 39336143045198946 118292369507821366 418037730383170654 146168086195964886))) (.seq (.seq (.w4 118292369545564142 81286264727506014 143354014703486998 422179598006555958) (.w4 64671790126279749 72552659961972502 231307072457608162 120413804410900850)) (.seq (.w4 435946574478640442 189084425629151490 187397796299347394 310823255079195338) (.seq (.w4 18788963685826578 146870347355848718 271977706718431074 441461570369129567) (.w4 232011670300076641 385836237470894718 276491378046339022 357687468491999274)))))) (.seq (.seq (.seq (.seq (.w4 78745036673068114 85500925656898986 80011287286188458 192321130126968818) (.w4 247770811488738254 191055519295019954 142361688291087666 82263138622312410)) (.seq (.w4 194011015362419635 144609927594187202 73396844363319246 111540328978385146) (.w4 100700814941292362 267192524750398834 75933701224468458 68048605124825038))) (.seq (.seq (.w4 71567222687467810 87048728622336226 106329782004419214 72452235059205326) (.w4 143804449473374817 232011657470750549 144609927594184694 73396844363319246)) (.seq (.w4 339673001424652490 406250943200700938 385834034265527626 87048745808628366) (.seq (.w4 71567454579394926 190916233505738730 142782526470424686 105344520505722722) (.w4 75970672268086222 427351850909370637 193307319162181238 81283043318011250))))) (.seq (.seq (.seq (.w4 79319024437506042 189083150094634990 343436841199932662 168115897350030722) (.w4 182758531509457610 193871798112818550 407968749479337330 343505692590150165)) (.seq (.w4 189085783067791885 32022907927368950 265225558836981066 407968749403967578) (.w4 358388420341731561 66370174977380634 189227314968471074 195137022534946910))) (.seq (.seq (.w4 144470276730039627 128848669048253770 74946219513678406 63826390206842878) (.w4 234119296593365266 69596816212570682 143483903220057954 193308710615844750)) (.seq (.w4 203301493260883190 168123460563670675 365261498627723594 22454081847525722) (.seq (.w4 99437372900415355 152353135441283870 291538113022591926 148280750450223046) (.w4 29207403364159450 68051036126380730 169245297420208438 147289875438835162))))))) (.seq (.seq (.seq (.seq (.seq (.w4 199648267098949519 167278271304767010 122378442473938138 74946339763329182) (.w4 143345626820184058 356036573365604470 122373421647728041 199360740550444998)) (.seq (.w4 81288975908543838 147292645742806794 155591068066582490 203017480217995143) (.w4 122378442584661343 433825264327396666 318570236768784474 34973573278007642))) (.seq (.seq (.w4 39204768568378762 146871335534400198 143345626820185402 114072194818708946) (.w4 10072451333723394 307300316863858058 12179305501627474 400191796382205018)) (.seq (.w4 265224278715476686 196686638031900762 71144936278167610 432136414538307110) (.seq (.w4 142784377668841514 76785448162005050 199500137983838150 145593913132783138) (.w4 317296303518460622 143345489271397746 356036435856658490 64390925057864013))))) (.seq (.seq (.seq (.w4 129414887385401102 147292645839671170 193590189922521206 216813060063729026) (.w4 64107994039003938 123078685280110374 146870157473451426 146167738318262982)) (.seq (.w4 119140479785544483 67912454740978314 452412512635127782 143351996144355958) (.w4 193167977457455162 27520658087384435 27560266302558238 357268094990231385))) (.seq (.seq (.w4 146156403838199643 146197046908231026 136598808601238237 122797201713465102) (.w4 148832443109416610 122766695751290742 136307983483473710 148834388743490838)) (.seq (.w4 367999264174968694 353327209167525425 64107865186831998 147293011159887762) (.seq (.w4 193731060624854902 423938572800040610 154041984955515654 423272744456882014) (.w4 188805111099762602 386958645822795519 154182727099679626 181911297626935626)))))) (.seq (.seq (.seq (.seq (.w4 452413573687481418 345163103358225958 132793815608661222 139264286792683126) (.w4 193590177107480694 82969132505830786 452368035045902674 130684673045234522)) (.seq (.w4 154045541218719186 182753214361967986 242003623985878078 133633842415735494) (.w4 63415314887413838 147286164656162574 188805111046934662 275921758123398402))) (.seq (.seq (.w4 451699040381406378 275956792167440034 212170969958122757 355859779477773634) (.w4 169107815727562818 196833156595912798 195987855452733826 349633087438263550)) (.seq (.w4 33848429232586758 145745770274957990 50853519832843098 47359343848269902) (.seq (.w4 35126387883312498 21885600845464514 76774389604199695 143622978729611590) (.w4 396532467235630350 163612430642512638 103094760869007250 193730927689804038))))) (.seq (.seq (.seq (.w4 154041675935191518 119419356041390738 193316201380130822 64109677659096854) (.w4 63404177790273306 188807700969761374 363041698311017726 51722725956723286)) (.seq (.w4 775243786552394 35115083528994830 35435196169520090 193315939221712557) (.w4 200062877393553250 384285887443577438 110269834444352746 64107873773487898))) (.seq (.seq (.w4 237221585869671850 201047996876655898 306287199385621810 212276659038286) (.w4 45257713579662974 148267612226387970 428339645333213846 22178426610226770)) (.seq (.w4 87199366228283770 162627208002603602 273946451364358282 148267925515866294) (.seq (.w4 71427705055371 7675186260411130 148694196726991762 167419816300456718) (.w4 136870027207321738 4177989011230 0 0))))))))
def a13 : List (Nat × Nat) := [(127,1557179363503053756537229656875742898282478295048650088493),(2970,347124572471599113473181784221626819199006),(2999,36890539555410318947126824044416041094),(791,298121418947009715581674753582370969214992),(3136,1025091429629811465613065961611),(1772,68791991134712585468615751996777046155),(1021,230909522837669),(539,92722050165853193729932853146163486859),(1437,4645211604267372700458028585107598),(508,8377202208739489561200337058103435),(2440,72542928658173156246560813),(471,1031437576043036718),(1444,2832529517943924420147187468570552000696131723),(2917,76775644910535818183549000),(2595,316951037510469631175223926813),(1502,792320314938127972792055078929),(483,47136115350006071651802339313485942593065065078813),(1879,68010305556030303754698836),(1846,2509137403097743071921122938088608866343813149),(2254,11300150268374713266445170088681195066429017493591799852662813),(1575,79924052497858585187638936465101168778),(2760,11074720591833065172227511474847789),(1372,180358530284846944130091433993622824567643634416451613),(195,686051625804459999294369448858583134838809),(2518,309519164890627510410401808413),(1038,4563972997808134958235278993776645),(2614,631425893043256783229475750048),(1960,631425893485996657046482722954),(1392,348491518001423289333607432308628293558276),(2817,15712882233676040793860659945362672289555285155844),(2883,98738911687633264675577323770086493937275668819846830819255754768),(1341,344403809039374270627681800928680290615300),(251,29322804019527495017765468438202374870740989485072),(1685,1557204060232031754431824157857318896199402547649126211712),(2470,849322250791816044418778983697567015555915074366958408621468424470538),(3043,64306597105522679039774808875003904072),(972,32948693314467020944613997936914857248739672529495623832823227434332911120168489250569439720220336144)]
noncomputable def s14 := ReplayFast.carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s13,ReplayFast.get4 s13 0) p13).1 a13 = true := by
  simp only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : ReplayFast.Good4 f s13) : ReplayFast.Good4 f s14 := ReplayFast.splice4 h ok13

def p14 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 64530112064065329 63404177784249758 265230798517502866 201055148318330970) (.w4 157392769415188662 152349007665896646 71155872422892046 193308852415443482)) (.seq (.w4 258477430598731550 201055148281104154 143345725684391530 147289875459671774) (.w4 144609936161418015 382595792329049878 369368211877335702 146862973208302166))) (.seq (.seq (.w4 61858651207177810 147289875459674094 66647560953597902 223820069235010334) (.w4 71297292544708010 358822064985313370 451429265850045078 402311865306649102)) (.seq (.w4 147289875459681054 167552573681507946 358822064927248390 451429265850045078) (.w4 265226683937129358 150529457847079002 339648521093582854 122655210103184006)))) (.seq (.seq (.seq (.w4 63544932409480534 387100413843287914 248204337177636890 351075800250126426) (.w4 388369847266643282 451455271994462346 387111726925814449 193315286259666050)) (.seq (.w4 343331050670720782 451417660777236446 388369847314614170 351078025043318354) (.w4 388404829849587894 387111726925814449 193315286259666050 343331050670720782))) (.seq (.seq (.w4 201045668993107934 212621250146145870 64672236959641729 239890796375377686) (.w4 167268053354352742 38211793997080654 49622800155083214 200908891608257038)) (.seq (.w4 157415557294524126 148977119203362614 273950269233762422 147289875569911546) (.seq (.w4 122655210257685155 387100413843146526 248197881841791002 155588954900207514) (.w4 388365505002279146 201047997045870730 148271537776828010 35115586055613215)))))) (.seq (.seq (.seq (.seq (.w4 14852248424743362 27374843943391894 434118043696706094 193314337347670674) (.w4 81560911614253986 64107891007625274 387100413843801870 201049629022169694)) (.seq (.w4 142219980133174606 265221779079627382 363039344625553498 51581464207631518) (.w4 351867376567286 16537172425375750 45963668422590930 167271003947205386))) (.seq (.seq (.w4 200909540169953110 157415557322972778 163573321725451634 381330941333932722) (.w4 147431313189835414 373451965892597130 425387199735867610 404562917662207122)) (.seq (.w4 65938427520027706 63827803250298302 38495450539167134 142217265886988234) (.seq (.w4 147289875660867382 119848685317592650 150527104094767002 86908004318480283) (.w4 93809110230173486 68193444361220162 26541842535256062 438481116289110614))))) (.seq (.seq (.seq (.w4 155593653606363242 388123303442188030 3598089527830181 323344939989794818) (.w4 17105280678566682 145596185295137810 162622835795627982 634502299163419)) (.seq (.w4 17240920165128034 304215770155913930 402721785681870850 426227965625176726) (.w4 230178646981674774 66503164316944630 147426867881252058 145736557760682178))) (.seq (.seq (.w4 142782706871637578 68198027140992974 160933985935367786 244149320896290162) (.w4 269164206838320841 420316058995462174 165159641071299766 266920490354545302)) (.seq (.w4 367971634802791814 425384884780992642 112664132963348590 244111112797882630) (.seq (.w4 200908900174994802 68191808118398014 162627079223320170 30341261882596123) (.w4 147289875456787290 436079323591519455 143483950477158318 404553357239431459))))))) (.seq (.seq (.seq (.seq (.seq (.w4 81419130301515558 293088128457022883 167234592329375138 76643406098144162) (.w4 426225706205384106 63826390206846210 71004225457694238 200766938810358554)) (.seq (.w4 162626546700850770 147292495596686310 256471222482962322 385832999222184554) (.w4 219071281912024902 112664115448719278 426226135705913366 63544941116206314))) (.seq (.seq (.w4 71294015484135214 200764194016397278 143486226809689682 147292495596686310) (.w4 402866161067165586 357443991099874922 72844958251427253 201049629208413966)) (.seq (.w4 436466335229743066 401033420992089974 38493792681136166 142789089210994502) (.w4 351077427989388658 404129731542847578 82973109914505870 220184974464619946)))) (.seq (.seq (.seq (.w4 63545138622703202 404129731812198662 82977043966268046 351074022133928026) (.w4 402904605006566826 146722381612782225 227541829228761134 402865808533169909)) (.seq (.w4 148277657911241954 147287736783012698 396399417558346979 269583030488336990) (.w4 351081959165595974 187814846332733330 66503164117718230 147289875487986142))) (.seq (.seq (.w4 404167325509816846 80725957007575305 32169126950801486 145605264858227286) (.w4 142360326902847050 193308663555098514 404409175313024262 62562355639157594)) (.seq (.w4 66503164226772338 280115124716377514 146872611166684958 402866173863732890) (.seq (.w4 45259440126628166 148831803425357826 142786542277432906 148271391553562362) (.w4 265221826321122138 193307851688318378 73818948691398750 224979241266776602)))))) (.seq (.seq (.seq (.seq (.w4 81420079778047690 427351331218327578 200908900174999378 307981851712753626) (.w4 340104989397298870 421158447879357982 167271309091869198 117874709778340162)) (.seq (.w4 235812437230301042 70864879586580538 273947602322264026 265220464811118638) (.w4 82969862699946074 187819901435842886 70028481982667187 142780434715711810))) (.seq (.seq (.w4 273947602177042170 35400581885038562 157417129372490442 71287603304269766) (.w4 123078693870569262 193868666974571926 245388822651154542 190914884862161426)) (.seq (.w4 68198027037054542 265220464808762986 164454287182467162 145177175876670890) (.seq (.w4 34694095190040754 331084943605698938 222018351107476918 245389119299587638) (.w4 240455017922498530 271845121224156598 115478684870971046 72834130667834498))))) (.seq (.seq (.seq (.w4 66503164305147662 201049629061092570 68198027037054542 147289875450109546) (.w4 155587825416082070 195567578975409578 49616568462287506 154008601432232054)) (.seq (.w4 140256759469647810 220188604845855378 47371996835813274 340103219680317546) (.w4 70864848487858 421157584637068174 68198027037053454 82969128242716266))) (.seq (.seq (.w4 195140621626574558 46069196966269018 148417716712451718 347130829790585218) (.w4 210052447324406990 43699000872206342 45397317129937978 147704013398672658)) (.seq (.w4 346716150604301634 34696315944371618 363039345822991650 51300702164026430) (.seq (.w4 404553357212553319 122797214598367014 268880953983667339 235812604700592734) (.w4 404413603054031082 6264018 0 0))))))))
def a14 : List (Nat × Nat) := [(3202,14795441792329356804256),(1510,36631717306954428777354968238345385031221308956702),(1023,38884564063553650152181337662763917448),(3144,37819198529491609837314671356483314981464945336459),(1896,15311946122792858411153),(761,347126898742288671182410814952334674763915),(2862,42373706457512055113577207869590847564),(1616,20554786683523508070756199832236657868199577485353),(2872,171378698816209091858328398340295910960926711266000972),(3036,20088282748317596353157975081277218227412865674809743003205662),(1332,104500839534028989184528154489099053464185424442123780880620429342),(1537,4103682864684650409906257043919305410376761391),(2992,2832539043357388616938574875938181808334159948),(1049,25913433145284860979310427867596192587655728878814762954375184),(802,17746839777679653855374),(47,2367159358433995322945438347029649096804561816629418332453740823402706620628471730825876386276596217507225630)]
noncomputable def s15 := ReplayFast.carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s14,ReplayFast.get4 s14 0) p14).1 a14 = true := by
  simp only [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : ReplayFast.Good4 f s14) : ReplayFast.Good4 f s15 := ReplayFast.splice4 h ok14

def p15 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 328839101049667773 34694322896438074 38221307212793470 265221684491522010) (.w4 167549494014447706 148129653386980538 195316809945909138 87897586000932957)) (.seq (.w4 435692458394191998 195285606820161537 49056972612240186 38221307212798322) (.w4 265221684491522010 162635463019663450 148138500993910146 273956234943072566))) (.seq (.seq (.w4 212590862323258794 49614927736156754 265230510734515818 82969128242712666) (.w4 275112560709931674 421163537459516053 66645688488235534 275081799916532306)) (.seq (.w4 273946687215052878 143486394453266394 402866173633300790 38249907325574514) (.w4 143486226820569357 295912209958406454 228774437489290886 331656947544040506)))) (.seq (.seq (.seq (.w4 157424860405761590 45252215722414030 47922950932989238 55984291121398622) (.w4 13309801178798533 279858525108506906 167408168016222322 273947602322264026)) (.seq (.w4 147289875487330422 154003705137795738 143483898924958554 167552474817300190) (.w4 413668386947804346 154039515430203730 145453081154097750 444277561230695794))) (.seq (.seq (.w4 295901890142346805 308013311250072046 309838745496002942 46937333238924066) (.w4 384817888904025938 76493507533936254 444244292386098126 187539422856422478)) (.seq (.w4 142784317349367942 160935849881046990 83204405403274 265224910021788734) (.seq (.w4 148272899088126042 55986696474143930 47359897867060529 378945014114226774) (.w4 193315947640197198 70871803019069198 275076332337694690 36382073503158798)))))) (.seq (.seq (.seq (.seq (.w4 200908891433664514 143486214064643690 147289875487330422 36421780459295386) (.w4 453250044281035021 265224154070319710 82969128241796522 450998389422526582)) (.seq (.w4 117317704055860450 128002693486029498 435655379918198398 275082985261173186) (.w4 32018734382518870 148273431564324906 351075795955422794 265228157022965710))) (.seq (.seq (.w4 167550511903871066 435618822336359610 31319054147587630 425070794974233486) (.w4 112663883673046114 332495763009902758 68193439966236206 405652191197071670)) (.seq (.w4 167418583288064542 94228299102622174 130259205129314162 112662577838232130) (.seq (.w4 76638247740446430 167556374536326242 147289875506998458 112947789730222606) (.w4 273956234943073618 287608634916247635 94369397383955294 213433510110235254))))) (.seq (.seq (.seq (.w4 434393132042751910 193308848163991894 112948609920085894 402866173831878218) (.w4 147289875506990418 167137331772852114 219099040224454394 26254192632071833)) (.seq (.w4 287598391091594950 633342351967178 183874157768279002 303088929601945602) (.w4 169242797786731998 3137421132109226 199213917197369442 239505520737329246))) (.seq (.seq (.w4 356493048360061 293231661575903670 196968082992727766 331934067350770378) (.w4 157427188110143826 144610644853592542 275075799842230234 68195407349224090)) (.seq (.w4 195137628231242254 147426262320222322 273949182870231098 160901014488813658) (.seq (.w4 140528415945731270 222016267872045002 397385606386617758 265221877850248778) (.w4 119981240839770202 127167034877874702 273951476211456082 34411125659965887))))))) (.seq (.seq (.seq (.seq (.seq (.w4 403143594256437158 350508653926756526 145734307370173278 148134566759567342) (.w4 147287736783013582 70159577188838599 403297104886443198 167556374534229978)) (.seq (.w4 265222328800586938 378940650294939738 202596135122315002 190923414628798542) (.w4 148273629217364414 130651873533564494 238624360843513478 351081963497131930))) (.seq (.seq (.w4 426370133175244202 219061781343966514 403045342618521718 167409705982430193) (.w4 81279187431796910 94369397296540870 146861908083804790 231869975088796978)) (.seq (.w4 148275338848835666 265224244307764986 167550511903871066 195140887870254266) (.w4 146864068475656275 71749860794966 435657935377204286 49613411507968166)))) (.seq (.seq (.seq (.w4 212585086547723634 402866173779710606 351075791550483794 195140621725665170) (.w4 56648657019703386 148979034831521138 363038666144711878 38634019261325910)) (.seq (.w4 493670025724930 275354740712210438 306288363381920874 45389019011295310) (.w4 60448604527198222 363068457181938763 74111737413049893 147285404588387858))) (.seq (.seq (.w4 440726979450734706 228353517823531606 68192422340920158 144330840667004522) (.w4 145313486176715374 369235879711803506 119983457064911762 147286139135139186)) (.seq (.w4 119429207855044010 118715230595788270 70305095056436226 65374730266417054) (.seq (.w4 87892883294324502 273947602229728850 363037052116207942 155590393680439550) (.w4 142788895979408722 301929766155784282 417357775794678010 211121477190738)))))) (.seq (.seq (.seq (.seq (.w4 34833600316506114 27373886320608218 266632276410173142 201047245501569198) (.w4 119983456938299398 148834388866040634 157423198064282926 273947602322266226)) (.seq (.w4 154039730129932250 266632163721975210 154038012105920746 111536785307508123) (.w4 65799120571673202 60306573262162386 88458023637558078 144334654613684710))) (.seq (.seq (.w4 17140744333230906 63273976026965173 347247043978006534 272407220869988406) (.w4 38913982119488634 70375186957090 142357028213294050 2217283336082858)) (.seq (.w4 214140788079401673 124486361002486462 71708037465967294 397514876496021863) (.seq (.w4 142361078379644474 79412591496336026 47929251807825710 269314157054334270) (.w4 63546414221308010 188379454271326566 273947602182280398 145173268321996806))))) (.seq (.seq (.seq (.w4 27378546078192194 227512185142317610 2191904358994154 351080743713965922) (.w4 167130571369943002 265223458410136438 220148683987292250 65662376998810122)) (.seq (.w4 273947602127882698 363037052132067170 119983457064911734 147286139135139186) (.w4 123369741256857002 339532916649692590 269877343204477046 266769913176731758))) (.seq (.seq (.w4 126738229412310250 63828228454288442 47924737720522934 68193444360950990) (.w4 21885566484422250 363037052132067170 119983457064911734 147286139135139186)) (.seq (.w4 138147151747847594 122093321048630882 139548982962883978 142783900797046330) (.seq (.w4 83529728848103314 340093981212842167 185845298645900946 47922611633983594) (.w4 273949865650360986 31184432682304110 265223458410140302 47960793973335802))))))))
def a15 : List (Nat × Nat) := [(3095,39549036084578883043476129224716304523),(1492,25812999517512371372447494628547507288079965062606569584566302),(1954,180357890688312027507345269398001612603291725734617151),(2692,40047557430227038078128225457221542027),(1701,579707971666694019245048991671177219873057505699699431610999495540741),(2865,6654088999283063180978059741120744334424207917190546051216341898730266669),(852,557134680274635251341010255948),(274,4270919397860798549748707234542914963769761808),(2579,19000948686818026062958703321066076905041744338960),(2949,2676395711853274459079958870518575846377750573),(1579,3310498699812067347867423815235643254871435077521672347676),(628,732326537731655636407594071109963286143018),(121,3298083073137253434137529523238374631331094313823168233517),(2904,118239959390548473233077197294112221342587426930155536),(1581,347129391044783244686593131612920943353995),(340,186345845773713653260076691782940805836856146715435053)]
noncomputable def s16 := ReplayFast.carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s15,ReplayFast.get4 s15 0) p15).1 a15 = true := by
  simp only [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : ReplayFast.Good4 f s15) : ReplayFast.Good4 f s16 := ReplayFast.splice4 h ok15

def p16 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 328799420861973841 167271309185450762 433545966898293307 76221872031477886) (.w4 187404973190352194 200908891531058162 135040169201963098 88175316018694263)) (.seq (.w4 269303510043528758 108159364803661226 64670815136984298 71426437922752278) (.w4 93386043350779874 187396374573689402 145319816944227918 154039730129932334))) (.seq (.seq (.w4 155590393679521870 142788895979408722 222964829618770010 17101544078903938) (.w4 154039210454746450 273947602128283726 145744383123197958 155586244867719790)) (.seq (.w4 195137022534946130 47366070053143891 152360445111238874 279157156915515674) (.w4 94790445973966218 367971171033220886 200766384620120850 145315861279348302)))) (.seq (.seq (.seq (.w4 31174240717186810 21889204299043142 273949178385472882 169209409784058382) (.w4 333201675231503022 143625156073171986 119983457060723774 195137022534943342)) (.seq (.w4 154048247141276735 128154172835704242 167412355668843582 62981935209583250) (.w4 147289875684855770 195136189209192186 63556282932498574 119850656764471762))) (.seq (.seq (.w4 254421053009627026 53833625043666581 12033070287488414 214704713072968014) (.w4 234544189213054434 56928316196324338 167549858975264342 183884598967606334)) (.seq (.w4 351070036564971598 265223458410136438 127723679605264474 214736177985953386) (.seq (.w4 194151847095774605 225399654274642442 154039210454752834 187394824164808662) (.w4 273947602128280562 167130318266765402 63546718182675882 83531300684893582)))))) (.seq (.seq (.seq (.seq (.w4 20910230880192354 195137022534947342 373556205680135490 167242722631680346) (.w4 202737465350096598 338690665106452810 63546719177746018 66501012424688102)) (.seq (.w4 273947602128278734 20904617433310970 195137022534947342 28782188889548387) (.w4 185852166453793898 154049294971513210 214700001340237410 31174240716785374))) (.seq (.seq (.w4 147289875541463366 20911634254894506 195137275702350350 450440070477163543) (.w4 450465887395192454 167549292052547229 140532053673974846 167412836640687814)) (.seq (.w4 327145376161660950 332210843421180246 12178957624488446 146870639530153066) (.seq (.w4 31184067793463674 397094721211928538 119979600173531354 273951476192976242) (.w4 267728597856224594 83105625746982 157425590484271382 93664696602788454))))) (.seq (.seq (.seq (.w4 68189200790924310 12174683977490026 164457366689349850 265231197933086790) (.w4 119983457052725338 415676342328858026 295209944143990330 127451284155733378)) (.seq (.w4 267758034450584206 83105625738574 276909656264872314 351078025043190638) (.w4 184014637566460790 146870639530153066 144612470263979378 28077857206608751))) (.seq (.seq (.w4 23444154155996294 218482870780710 11470167587095514 169250571804540930) (.w4 142782526715405166 145315904420644754 7670564657234806 146870639548241006)) (.seq (.w4 119983457052731770 147289875799552594 450713946763269546 125471427778678746) (.seq (.w4 64675063196618378 71004242941249302 334853628242630218 131110226921860226) (.w4 61577760174843414 68191670508530826 167130318076976498 428030130400728490))))))) (.seq (.seq (.seq (.seq (.seq (.w4 441989529071591622 68193440252628302 436052167356650126 202736232722796374) (.w4 243971840221425771 63549437875653842 68193440122997898 125338820719382062)) (.seq (.w4 167273821791653355 167549850402624150 127726716196818254 21608244758122874) (.w4 273947602052907602 167130318074488570 195137022534943362 251018872238020219))) (.seq (.seq (.w4 68193444547597618 401213350056759438 165166371477197081 61304188156056214) (.w4 167553806146930446 127723160181480726 66651443729337886 33570991434969682)) (.seq (.w4 273951652288332418 155596007309909362 22627964513750354 83538628286950797) (.w4 426369261464528966 190914884878019730 187399961232869134 351075795901160434)))) (.seq (.seq (.seq (.w4 22592780071670086 127441676346791554 162622806019344230 147289875684855342) (.w4 64673004562257322 272550668243775522 165166843913505094 68191670586905806)) (.seq (.w4 351074159632653930 144613724368998726 366246652260319874 190923414939568266) (.w4 202597801451394638 453247115034037790 273949418917921362 140532337232125298))) (.seq (.seq (.w4 381195979552952058 279016771639906538 127168447823022026 140953703607250054) (.w4 157416914518085530 32018416423088722 127723159926805146 265221877904248794)) (.seq (.w4 144618483262754906 202775896690590338 165166444524933697 92258124796465386) (.seq (.w4 434669680630892878 66641865882677606 22179986509599098 202737452269896286) (.w4 147289875684857422 195136189209192186 167378246021746702 401313860750748234)))))) (.seq (.seq (.seq (.seq (.w4 32171021300863530 92258536834664214 105917654012602694 200907109322396226) (.w4 12176457832007570 128041885140589938 164463993951825273 100137757515125290)) (.seq (.w4 434679314302446734 152350888858167790 362751247904345654 68193444306948378) (.w4 119983457236229738 162628354716012558 66639877340201566 147289875450114642))) (.seq (.seq (.w4 269304462220957098 64670815177739394 402018815248895078 370504703452711474) (.w4 143343681303682626 162624201542929974 187392633632404050 351078024919717454)) (.seq (.w4 155589788307099694 202736765236481362 223856317902258799 200061984088460782) (.seq (.w4 123081447108587322 404563390154214530 64391178448867070 71285485679871758) (.w4 370493604972922846 187396340247109186 66643695483033166 382597939795241251))))) (.seq (.seq (.seq (.w4 70863273213767946 200907109161175010 441743620642638266 332926767270010373) (.w4 167415521104178850 221454808181575766 124915832068971186 162623140779199618)) (.seq (.w4 125475831126625434 12178304747776270 129806434917749062 90146336367511946) (.w4 344322780378367758 119980789851435274 87613787404963846 113509747212882298))) (.seq (.seq (.w4 202743658815099478 22596727361835022 147289875450106510 319275762666280362) (.w4 163608148436266134 152359332856540542 167409409513827462 401464966324619022)) (.seq (.w4 21045058750722406 113507458127168394 154048251294454358 68193444236044578) (.seq (.w4 265224244571217514 144611430889623642 21889779901727362 415954664774800810) (.w4 397095472850479110 92402478570082586 10508774737894 0))))))))
def a16 : List (Nat × Nat) := [(2702,22655550326893055276808032847546884917980605931565),(541,49513720489197752978311186395979824429681125449756),(340,326708460919589154673109693689703975837741),(867,191582497417220376002064191155861378425031375368732717),(2654,391231065907177025008686063645),(439,37388675488229748270075058806120210477),(3200,2819571873552643713764367158992925),(2821,37388675488233073037484963917138976813),(1902,5172571584517517845348044197994638),(2577,37388675488233073037484991405064028219),(1306,5192853997446637856907659209457804),(921,545855456725650931912147154853513504317552),(3098,348489191568467041361726424534158927069296),(1733,23386713743381890156328927308430496096730213343344),(890,348491185451057729521795251814619623284848),(160,4564047300809295443124396826918961),(1440,4848053029953023803521036655886385),(155,4564047300809295443115600733896753),(3138,545852964362353696042296827206174417977483),(2632,4564047300810328487819619884171313),(2446,15129430143148341269255376532523201206445331734556976918681911650049957919)]
noncomputable def s17 := ReplayFast.carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s16,ReplayFast.get4 s16 0) p16).1 a16 = true := by
  simp only [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : ReplayFast.Good4 f s16) : ReplayFast.Good4 f s17 := ReplayFast.splice4 h ok16

def p17 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 155596007493410409 162628354829651282 160933977358402130 195137022534953250) (.w4 332916369349846587 167411733039623842 146448916762136550 404561586251311922)) (.seq (.w4 126597346073972194 63544923820327826 371760890927977114 164454987493481914) (.w4 154041564160927750 187400283197218578 273947602128277454 144611430889629434))) (.seq (.seq (.w4 21889779901727362 123920017920950790 162624850322327326 265231103456903762) (.w4 268992649805238362 380910661670996302 338267662304094214 429043346811327042)) (.seq (.w4 415961915419601422 389076124760737930 92679632653986842 125049126398536314) (.w4 63826424565794642 266207126101624798 142782526470425026 351078024919717450)))) (.seq (.seq (.seq (.w4 22592780071670086 18226172765083266 21608008402932238 147289875774771678) (.w4 115758879900374442 115802276241542594 112671704835361773 111677888157780994)) (.seq (.w4 70874306985789198 376551467560273902 165156394258073926 344316221734325466) (.w4 68193444306949326 155589741142417002 202733041452780882 20904479875863182))) (.seq (.seq (.w4 147289875774771678 83817383392548266 191625714866655262 167553089152165894) (.w4 378237018939266614 402023149055715854 112662655450820142 126736936621901846)) (.seq (.w4 123781981928099298 63826424565794590 71004242637162470 68193440011588814) (.seq (.w4 265224544903303694 163574369742032986 145171537520691858 378805247248378442) (.w4 426227299630648038 119417706696868754 398360276226871962 105917653842468282)))))) (.seq (.seq (.seq (.seq (.w4 279861145232413250 397091195063044118 187819905611010330 18230467723339322) (.w4 370496349409968742 22594553801806478 200766371672821774 265228157022967374)) (.seq (.w4 119983457236226138 61300892489586090 415109734119969430 167560987311932306) (.w4 92266108914042646 200765259381546478 351078024919717454 12179520256541314))) (.seq (.seq (.w4 265223458410139930 66510581651935322 144472986830967262 9928429216371927) (.w4 70375187226934 34692853916832938 157415681769023618 31606567836393234)) (.seq (.w4 142782590895198786 145744383242995602 155585665024197250 66503164117716306) (.w4 160939273043647858 17250222082721638 69993316071582090 26252345559689762)))) (.seq (.seq (.seq (.w4 142789183637096782 360538691190201714 157417438403825897 434399819391249170) (.w4 195137022534944658 240451938137714747 61296289448926486 148280200515621526)) (.seq (.w4 27660021169325970 27696055943241074 425101026120895701 119849243719310002) (.w4 369226709969212054 34555603934843534 200763000302928842 145744383242995602))) (.seq (.seq (.w4 12179524509303426 154038102387134790 397095863675854194 195134561421559650) (.w4 119420271129560011 112671777822942194 360501024249021398 164453922020197250)) (.seq (.w4 34133803935670034 273947602182411850 142497396437755642 119983456920605914) (.seq (.w4 265221826321122138 66644112213086298 226527753014118247 18543252882264070) (.w4 451274995117660257 12178755894062706 76323861238042 212379699577818))))))) (.seq (.seq (.seq (.seq (.seq (.w4 183038356356039646 144476161016276158 331366521691907518 155585664924319762) (.w4 71461995090202 415677338700055514 164464363106274874 31878005361676814)) (.seq (.w4 147289875851839378 332221047563589034 352769593588394238 12185211051386058) (.w4 217061348151622 34691793037624286 167276548837901279 415821470365065778))) (.seq (.seq (.w4 119850579330412070 162627281106309718 31878022541935478 374150614982263774) (.w4 273947602128274394 154037552540624634 147289875541463366 62288619164243370)) (.seq (.w4 278172750449545878 415680861721669166 164456795398934074 31596517622485658) (.w4 265224239978972050 64672940041539674 425103491412860050 279965960735240070)))) (.seq (.seq (.seq (.w4 142649640408123998 11340386561364494 9786059494719490 7818088192093966) (.w4 83530257135374570 180500577039228274 347986940192592914 453249593111555938)) (.seq (.w4 328143268866888334 150525652543930438 394563057067952462 120127806610019802) (.w4 211746382513114446 95493205609614066 63826407429049790 132649139495440078))) (.seq (.seq (.w4 33147589251634490 145171747914449834 139545753179463026 33746295014493858) (.w4 123782673716419857 98026647848683278 167410496185207523 347833851419759190)) (.seq (.w4 442419068726095942 70980920480854 265228582372049022 180644247993258074) (.seq (.w4 287922077140062922 167139599493435917 265220481873150554 21220770092224602) (.w4 305449036718747933 167552942751557886 147849432627095346 4433233371402318)))))) (.seq (.seq (.seq (.seq (.w4 49193265005140258 147289875841749646 21186998666867266 394812625893265590) (.w4 297172319974009086 407788820372203834 76493498689719246 165160435617300554)) (.seq (.w4 145453085448799254 143347014172090666 37648779382038518 35690454683428510) (.w4 212233717481754 4433370503380994 265226705682114718 180644248027598938))) (.seq (.seq (.w4 273951527753028694 167372705512624310 80009277405078358 250453138851038302) (.w4 191056966702271770 75650783179644522 12882228283511066 167380011369438578)) (.seq (.w4 165158696308386198 2616603754430578 49198526257111670 183175353919410282) (.seq (.w4 155585424556626634 13585868530188654 453253033635415086 310436308544462194) (.w4 81986882186981369 353051283258149090 309561574025794062 196681789123011190))))) (.seq (.seq (.seq (.w4 273951527753028814 155587601925738482 13585868530188654 147289875851841718) (.w4 138877125547826415 436361691840058009 145594888175689290 115488284196670526)) (.seq (.w4 239044563551721014 146302655796418618 321102026565554254 193307452463850114) (.w4 196686638035574130 75652406660371538 273950269310183250 355156164294186190))) (.seq (.seq (.w4 164454944256103062 187959359065102550 234124437747339818 80011764294033638) (.w4 155587602092198422 71118359431018 355118641155081478 436361691665335182)) (.seq (.w4 109849155271859786 453250667042245142 155589994355694962 79450484851640855) (.seq (.w4 191197717179338134 146302655806517242 196686638197449310 187402774043365610) (.w4 196826542438951190 155589530513506378 90889185393057386 0))))))))
def a17 : List (Nat × Nat) := [(160,557134680274572197643598528561),(2700,29322246431471786344349266725066920206519706558476),(3086,191584689915030853592189679126505668924616175990177849),(473,39549096921902057658056545209087017036),(131,10506540739849825938479333849276428),(1386,436959947801973220160010480925549110329404),(224,239472982935474931633747138858698556611392901507973151),(910,5192913427031373398510109883695288),(239,23295459094028173618430549383596982284236161089593),(696,132689054557202854736380120),(3143,328066433470782927814430299859300322385952),(150,306288361987842866153327749858511465021472),(1851,306288361987842857387877548243278232911905),(986,328069590427847647878639203990501000831055),(2629,99153451909265343916041610343966221062705555988837589400630312974),(645,3415251591516655044530515937709735680873983466624751729292619434504492901065472311313)]
noncomputable def s18 := ReplayFast.carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s17,ReplayFast.get4 s17 0) p17).1 a17 = true := by
  simp only [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : ReplayFast.Good4 f s17) : ReplayFast.Good4 f s18 := ReplayFast.splice4 h ok17

def p18 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 154051013009279509 265220189799121282 13620735152689242 122373670761336225) (.w4 147287616455122094 57773470428663794 34692257263194774 229616401287946822)) (.seq (.w4 223702244183310346 20196441630773626 28924420922746642 234121805183517170) (.w4 81988630174444886 300830313523777226 64672228205332690 123219439948334886))) (.seq (.seq (.w4 180783301828611498 66784463107068950 296186745230395494 183034066443248286) (.w4 169242419881645070 202885671826036186 218041315339474310 223495073769578)) (.seq (.w4 59608564814779578 290553522140553694 139687066193171098 121957359700086926) (.w4 258336847762230702 196686638034654710 14008029527216078 154037574139324242)))) (.seq (.seq (.seq (.w4 162622247541874914 147289875433722962 169242419881645070 187404556696884698) (.w4 106610586999366303 167550653885910914 265232757153141334 183034616431054938)) (.seq (.w4 354167927542584406 296182123875209498 424718915821441738 370073630409687425) (.w4 2609650203959522 162635128001857386 12882228525993834 335179829881667706))) (.seq (.seq (.w4 296221822220574066 248613398502380117 109846810179207182 118016027166451510) (.w4 258332698812813390 354170852676407358 4294531501723498 442412995620438382)) (.seq (.w4 187396460675409206 150527104133173962 314619301755790647 335171428812791022) (.seq (.w4 169241324677566470 335206106612962778 106338440648004249 165155462235230734) (.w4 4997682083605722 226390065105806966 154042771073080306 352622877383010714)))))) (.seq (.seq (.seq (.seq (.w4 147289875569902186 81676743637537482 208364314759990918 155585729397853134) (.w4 300228684350165002 306737477482939194 180644247855508698 21754703026525270)) (.seq (.w4 169241324677566646 775646591686106 355010896626259830 251710907322148674) (.w4 196826542333694990 165129620202914410 147846176787079510 366414799089893994))) (.seq (.seq (.w4 169241423563788570 371452208576009690 87893806422102146 155587602075556354) (.w4 234297842906370330 234266807198622357 198378708984202398 196540025152415594)) (.seq (.w4 183034616431056342 150524750465406038 8801206470251022 321093969104929914) (.w4 356957223321734 321097061523468594 306742465063363202 452688490145457190)))) (.seq (.seq (.seq (.w4 37652026551248678 21749660855511214 335180096384864538 169241423351979378) (.w4 438302906386814426 193307061406340750 419188556894253050 127581017908912318)) (.seq (.w4 403717801272878894 291260748354621574 196686638032954406 146870751184229462) (.w4 14008029527220866 12882228600703078 187403401239012258 60588981255471610))) (.seq (.seq (.w4 15130660830249422 355018756176805894 321093969104928902 265230025690382954) (.w4 180644247993258074 276663078071636682 309564430394921625 276624496199544026)) (.seq (.w4 155585304118634346 321096962708800782 180644248036254626 21752302288048842) (.seq (.w4 265224390585299478 17251575035695194 265220460706475226 355021499921174618) (.w4 14284861664329858 30330382892597774 180644248036251090 273951527753028690))))))) (.seq (.seq (.seq (.seq (.seq (.w4 47679336183693930 191619083392457917 432147005879818898 245945905622618690) (.w4 46947392342524614 36241644864995342 211679610736718 18516989411534470)) (.seq (.w4 152353371315831278 251715000153342358 147849256435782670 118723253505958950) (.w4 403991923203052182 187402774050580262 154046975811455078 265230025690392986))) (.seq (.seq (.w4 196826542303285338 42720975725764202 8515844297527962 29062293493068082) (.w4 4433370606404614 118718980223345774 162632104245793430 75657208604601562)) (.seq (.w4 180644248027598830 451145454416888426 150523238726313270 320960202531476170) (.w4 71709300358678631 234686129263414046 146300980840439410 303220535747614486)))) (.seq (.seq (.seq (.w4 19353133428449746 196545015676732810 183175426867665906 320956367291355418) (.w4 163618494982858790 53128580105831246 40039950728627886 7107399928972590)) (.seq (.w4 16536803058582502 140537598434279434 12887493929013910 150519407438926150) (.w4 265228157142766282 366420279817867354 106476506586449199 46659023737261610))) (.seq (.seq (.w4 145463157270713550 154038068069468274 30334037735057818 75651148089336942) (.w4 196826542303281770 451138513853292138 223809216053716278 92257171169807962)) (.seq (.w4 189223501102522730 432147006124791110 147850450309682826 145463359119500194) (.seq (.w4 374718263658619942 162623054859143618 30334037735057378 75651148089336942) (.w4 196826542303281770 451138513853292138 157382019198166326 105916090651839226)))))) (.seq (.seq (.seq (.seq (.w4 254946134255018042 16538976389239018 5841063218053322 492592100479530) (.w4 29063199731023894 5137066505736230 367545964707643518 75651148089337826)) (.seq (.w4 374714226461976750 265224390585299478 251714716855504986 273951527753028626) (.w4 32170501525644599 140953707902341778 130264556715708314 63826390262156818))) (.seq (.seq (.w4 157421978244811322 18941774595949158 299428809739407466 87893793860944730) (.w4 183175426882473114 164456138340635338 265222328833747006 273948070290198618)) (.seq (.w4 325641592233993254 71092728963573 299419305001156626 7671084578973406) (.seq (.w4 196686638033732470 350130748514833490 180782296716870321 274517671953404950) (.w4 9649505222597422 47368071202284490 147846232992581038 55672455145918542))))) (.seq (.seq (.seq (.w4 52567026038800590 38915296411714414 351863048962214 16818647402086406) (.w4 45951286032007638 157416802743955162 99152577902744210 183034693641243390)) (.seq (.w4 251714162878387218 196827379864769742 164456194145721962 97570686679847030) (.w4 199782957190679262 97639538348597138 400196254538477421 201330695877494022))) (.seq (.seq (.w4 115480269769348702 45957156346629562 159952555726806894 147848835746171718) (.w4 180641370360451670 39627224897786902 155589994230258190 101405730560739450)) (.seq (.w4 134487707633520370 6826264271062374 97333057998880770 101827096960896678) (.seq (.w4 273951523483486942 166002884864838290 167269526561688310 165159881524579074) (.w4 99050104323641922 0 0 0))))))))
def a18 : List (Nat × Nat) := [(1835,2509136040971435530889257148532858771564929041),(2133,344181487060592369726055120941),(2179,356568746098616096155121328145),(2381,557135284885303658280240382024),(2313,328069590427847647879081934856568460378184),(2487,1739611946242904969014206120989876307806593029),(172,419261775417416304458360581715922505637893),(1029,18819108528903091568543861133999421332303838134326),(693,34231758998254175295441367899391303734),(1398,162619486918929084264276070),(703,3298102529195313439217902036924468496591628850168227872773)]
noncomputable def s19 := ReplayFast.carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s18,ReplayFast.get4 s18 0) p18).1 a18 = true := by
  simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : ReplayFast.Good4 f s18) : ReplayFast.Good4 f s19 := ReplayFast.splice4 h ok18

def p19 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 169102240690539261 39621852997651199 9645627034509518 145457771400069986) (.w4 167411492543957751 351747186299835454 87191836900524630 166994047245685186)) (.seq (.w4 155585677994951782 34694885498095722 98732049058435670 98768096753680578) (.w4 433788796739853833 83529741968676570 102107004179910838 95221415816268534))) (.seq (.seq (.w4 273951033842275534 30474367144498770 30052446691594690 145461211526402646) (.w4 182330993334885746 157392202228503238 436785853972552818 87199885698994702)) (.seq (.w4 371484080416688574 155587606293581142 199367157205770082 201049590417790554) (.w4 79311091741824606 159949085519710614 295479252456506206 182752724855099430)))) (.seq (.seq (.seq (.w4 16255388368442430 164460381729893759 180508333711887318 295479252456510482) (.w4 182752724855099430 422283042273563710 182755988966282302 164429459081466566)) (.seq (.w4 422287264093511570 145461211527057962 182753192915049842 66925268500058822) (.w4 157421939524708386 74806993908206366 83389150523885642 159953148808597738))) (.seq (.seq (.w4 30470591822369050 180501921412489422 265225932421534734 169101656559260298) (.w4 74945463490904190 110025970505813046 93664279991224261 378518437897638070)) (.seq (.w4 197948808683393678 355158029085120014 148971600209839294 183034612087461410) (.seq (.w4 182330512390034898 353692708708894 273951523581396238 169101682346103882) (.w4 162629226719903879 182753192846101098 9081938320205679 349522804569346374)))))) (.seq (.seq (.seq (.seq (.w4 199642215491634018 191619654694278158 307306140714734850 301672195711893790) (.w4 201049079385757142 281237073260909654 165160405447017054 264805111520890922)) (.seq (.w4 199499768574714046 62562171005507114 182330993334885746 293340694803976902) (.w4 293239512995660494 278732113978532550 180218762625745802 45810071922742738))) (.seq (.seq (.w4 352911039201610 183175843592209678 92641073692607682 205409171082251698) (.w4 162624837235837522 182753192945325614 29353323817177798 31878559403278914)) (.seq (.w4 155589195489149014 62566199559921466 144331858594045298 76143515348790) (.seq (.w4 273951523581396230 169101682346103882 114081489175879299 139723229866561410) (.w4 191618464882304381 367370336005461298 164456718131726930 154048243038499342))))) (.seq (.seq (.seq (.w4 122234174536099198 79309317824645694 426225422721812246 274794458284896342) (.w4 273951669516833998 182752724855101010 190916177695020094 101374760732005690)) (.seq (.w4 103375767662299794 12179790818378442 201051862607008322 169101656559260310) (.w4 74665885925480006 102256095483733726 187398049636485282 191197704232310314))) (.seq (.seq (.w4 155585665078730346 169101656559259930 133738894094177530 102388900301317506) (.w4 137289430730342686 125758152333657358 64400687541587666 187400549393173314)) (.seq (.w4 273951523476673622 167130262352238162 155589994396323714 182753394792797766) (.seq (.w4 102253895524127430 87190011598407462 165160435889934310 379221674530247182) (.w4 274800612910379534 139264003343585938 362469772926983994 196545677246271814))))))) (.seq (.seq (.seq (.seq (.seq (.w4 147289875616964202 154043007258137230 188945238690042954 274795054065620550) (.w4 435375150543998838 77759401554021790 120128446729619606 199501108754583534)) (.seq (.w4 191197652701484586 167130262352237886 200626853958455170 281304821001294922) (.w4 301671302414533893 435377688869676910 189227143168198634 200627055899252182))) (.seq (.seq (.w4 274830290959275602 163612439403375677 104078561788235918 123077332637912466) (.w4 21330115469445338 107035900189807170 294923488059268562 199642215481806166)) (.seq (.w4 191338450310600274 167130262352236590 200626853958455170 143346898040984650) (.w4 337672501253179246 293339638180939994 42855963223852286 3026828856074950)))) (.seq (.seq (.seq (.w4 144610606397202814 274796214656241202 246644413356650582 281265912981688646) (.w4 147289875559813774 183175405392434382 196545728787582982 200627055899252182)) (.seq (.w4 139722302138160722 205410828960861369 199356827763678094 281305190396794438) (.w4 157415828092426585 144610606198362638 182753751275082382 42018405111534278))) (.seq (.seq (.w4 307301523488310398 426792440086986754 71004225450739470 37377376194336462) (.w4 182331560289571470 273951523478246482 182753764177024250 216075311110623942)) (.seq (.w4 307301789789521246 196825889444921346 70863273213767522 148269819654244322) (.seq (.w4 163612439135067494 145455370440872558 248615172153086550 281265835499920226) (.w4 201330695974750062 190916250686395478 201051862452606270 169101656559260298)))))) (.seq (.seq (.seq (.seq (.w4 266318100649809478 155589663582129526 435379887764080422 307300316698968350) (.w4 449595349074510938 199642215522698046 190916177705899022 13868778218919378)) (.seq (.w4 182330993322824330 309452675173126854 200627373541232873 169101669443769898) (.w4 191655109656909126 126033575606164405 207345781611500862 140109278559678946))) (.seq (.seq (.w4 180782812302611090 200627055899251774 13867803176408658 337563612902428642) (.w4 199501108629669046 273951347376592426 182753764177024250 9537458137010886)) (.seq (.w4 62703655761416853 191614380375607042 74946876751155262 435373359464908766) (.seq (.w4 199501108678308002 165160143582205186 182753394854535770 74701582517605958) (.w4 63826952900255121 221595365283269682 220470384517124070 492888626766778))))) (.seq (.seq (.seq (.w4 45248496223453186 307309512124073230 309416408362848362 180642658900967818) (.w4 191479192093267030 201051862452606418 182755215832584842 200627055801603134)) (.seq (.w4 155589844128014939 40604047696790754 307300716002346218 147850579115315262) (.w4 109707176606243726 109847548905467990 137012134781585190 189227641384408610))) (.seq (.seq (.w4 166991165549516246 200626866897096986 188949520836921974 254631606288061502) (.w4 109144668945844906 63826390230960978 163609802042575110 299425605721722854)) (.seq (.w4 180782816568874534 196544307147773010 145316157755825770 200626037834976098) (.seq (.w4 169101656623354954 242995031355591603 63826407405718566 152354178812545114) (.w4 321801015308910974 98140446 0 0))))))))
def a19 : List (Nat × Nat) := [(703,5999180884974451323275010931896082001115430966),(2099,10953132610958103252463494729007109),(156,673463260054445653231614918664),(781,735095652927588688768106436074931585785888),(33,36225600991922480205524848539385724983),(2523,6004098382669744787976551630561285),(2399,8357367931918385415083004204818570),(950,601661597996624780543853857394983612702749),(1952,11155852696757099614703314939682871),(1752,1366750185054248414808026259594),(992,77077322994627618310070407),(1998,1361801750586867514402514501767),(1766,67707704990605341055131783),(1361,1837585756694044696),(995,153542914265088014882922669),(67,166839622140455937725177951),(2198,596754806640543897841627619393),(536,10324343243065340852744535147683975),(748,2431404215073643236082410442952539368568828845025797198911301466548069517221251308215491796710902343145857029)]
noncomputable def s20 := ReplayFast.carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s19,ReplayFast.get4 s19 0) p19).1 a19 = true := by
  simp only [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : ReplayFast.Good4 f s19) : ReplayFast.Good4 f s20 := ReplayFast.splice4 h ok19

def p20 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 633333828096661 125470148987256842 425239710530209042 201471433615810942) (.w4 191338390137017430 273951523483489602 200626866809017938 182331182392216418)) (.seq (.w4 233986374912938694 199501108626267030 264628804124218922 298828949948007430) (.w4 167410560317853738 344741582425493418 39195401285863098 183030626418499974))) (.seq (.seq (.w4 273951519183279190 109149599569090130 13453716679229710 438047371753493830) (.w4 189227271959548010 169101656559259930 247884423148803322 155595814055251846)) (.seq (.w4 9507354775067130 70863698432429430 435373359464909854 75509491603681442) (.w4 199501108678298466 182752724785894658 251571136147297862 169101656565031514)))) (.seq (.seq (.seq (.w4 137011937491454051 140676497904701546 167408481614105482 182331135235797482) (.w4 191479192093267202 201049624767438442 266314359714813002 77479683234932102)) (.seq (.w4 75085745757030174 12314940545373510 251570564838919678 199642215522706010) (.w4 154042277161408082 169101656559262618 266319956086559994 77479683234932102))) (.seq (.seq (.w4 75085745757030174 201049594712495310 114915657724102811 37371891460147166) (.w4 166991165549515406 200626450223535178 115197132700814531 191616386115504102)) (.seq (.w4 266350066850398590 45669330303390022 9790633782740098 196834745550704746) (.seq (.w4 114914098495556970 154046623646155814 187398049721818010 180782816568874534) (.w4 190916177708127294 188948438454048210 169101669461202502 63828619441249179)))))) (.seq (.seq (.seq (.seq (.w4 191615342448677526 180636860521716706 191479192086058046 307306308223959042) (.w4 189227272250658922 201049624767438442 223533981480719434 63835641620803878)) (.seq (.w4 124767952023523442 221595266488929022 184723062482343178 234545752611816274) (.w4 77198946998361058 180782816516318570 191479192093529394 248617036071902578))) (.seq (.seq (.w4 115478521632852118 70864822013406 147854109761541594 273951295841710242) (.w4 182330993322825298 124945827939291846 355153815879750009 162627186523838894)) (.seq (.w4 87753068936105782 163612370563567094 30470578936681110 169101669443769926) (.w4 148692994226422611 49478687112499862 114071443171911934 64110094277876622)))) (.seq (.seq (.seq (.w4 191616381830891286 145593844662993274 154047482600294654 183035196203013666) (.w4 196545745969419570 139687070488403314 16257660320684954 45810071970316290)) (.seq (.w4 187405333968527742 201051862452606210 182331538785113174 77375594796750074) (.w4 369229763825570389 164455236300770246 71291924006770382 271696193097893670))) (.seq (.seq (.w4 273951613680555554 167552474817304146 147847212092428162 155591068134879394) (.w4 182753394792797766 77337292241703622 369226310671310379 167554115502936718)) (.seq (.w4 169101669460808766 148128876232089219 149120893292581390 274793427172529258) (.seq (.w4 75792177905992570 155587653523676714 183175426885228078 273951523483489586) (.w4 167552474817304146 182331182389464962 92117846701971014 189227272250658922))))))) (.seq (.seq (.seq (.seq (.seq (.w4 71287530138667159 199501473796001174 248617268041159994 144618981450356027) (.w4 282532060712212470 286617678290816502 290558203482804886 274791455833261650)) (.seq (.w4 146300100372015358 143482850984006970 45528588276795542 51308192847561918) (.w4 438045434791134566 92116098592609754 183175426886931662 196545728787582982))) (.seq (.seq (.w4 265225932421535190 248617036090773594 182753751275083002 221596214598406854) (.w4 311531980387324566 201475092922707766 273947030947828822 200626853936698962)) (.seq (.w4 367361767524996170 360926329182816850 246645263837243102 435384427595630358) (.w4 282676264083984490 12605417628696770 201330695986152338 189227070147335774)))) (.seq (.seq (.seq (.w4 196545745969419570 147289875616964202 146298906393906982 248194042129486478) (.w4 199499077032282078 248617036090775074 182330993366209786 26389315239252678)) (.seq (.w4 308285659388256162 34699596983107602 341218042721535682 180501332984144446) (.w4 196545492557960210 56647945150337070 32024472458790475 13309311365875274))) (.seq (.seq (.w4 165164125004834170 273951519138453034 191616510747024754 369229901110118482) (.w4 182753751281242778 12600384084448318 435373385250834594 223423578291377358)) (.seq (.w4 190923410321903174 201048014166365786 70868899667971970 199360740483991310) (.seq (.w4 47227259774933914 29210186613467078 183034680790942074 144614406301783506) (.w4 66926957293932582 46233830658740506 70667257840602 142784008088789566)))))) (.seq (.seq (.seq (.seq (.w4 145739804807861714 191616510747024754 369229901110118482 63545138739612842) (.w4 167554063893990762 200627055875657602 143487029951272010 13307497856729446)) (.seq (.w4 6271500773560602 31314110486483542 56929712093725574 12600384104767870) (.w4 114072100301908222 74946876751156550 120825072996780238 147289875559813786))) (.seq (.seq (.w4 273951519188655002 188945852878755138 201049590418576930 182330933217924098) (.w4 189261898039628874 162625004701685617 182331538775802766 155556554834383946)) (.seq (.w4 87198064954772430 182753192946373838 366729530062344902 294497723452039541) (.seq (.w4 50179973397022362 66925376896176654 199362480036057466 196686638068209198) (.w4 182753764177026666 148976552216957638 236063144041060210 157416390697885650))))) (.seq (.seq (.seq (.w4 366694401477776014 51584694140999538 353692749857762 45247104668861710) (.w4 301672200006993394 148973451240740310 200629650090558654 53590959264699986)) (.seq (.w4 284087203799699737 312093766546164906 53555654745850746 196544307147641918) (.w4 64108560992251782 352387060805674 183175843592209678 146872542155441958))) (.seq (.seq (.w4 248195025520632350 189234642065754078 182753764177026666 199360740545991366) (.w4 114072829266858122 182327050457131262 428899435006598030 201049624846603522)) (.seq (.w4 199501108650120266 131805675490219554 162627272578638994 256497965974229370) (.seq (.w4 114070610056385162 182331538826270242 130255180592780362 120129746837934222) (.w4 283275502337593670 0 0 0))))))))
def a20 : List (Nat × Nat) := [(1662,24006383577956931642500396714375510903708841426184195992698944),(1880,296752146477107114151562286016444126961669),(895,4888588135273842122063035739930653),(550,8296060190924453132213652582096926),(816,1337047786242447749105893646471),(1952,76775644901492882385223742),(1344,959361839124324487),(1500,8721941265629912010979065844998207),(2605,1846932436981723214488524207058525604516286143604936862020361391947841),(380,505131827973744684629232533569),(925,6021604140299733632753769964361092965036204097),(2012,309829032884864737321561824094033241116855695466627102)]
noncomputable def s21 := ReplayFast.carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s20,ReplayFast.get4 s20 0) p20).1 a20 = true := by
  simp only [s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : ReplayFast.Good4 f s20) : ReplayFast.Good4 f s21 := ReplayFast.splice4 h ok20

def p21 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 182331508761239409 394671746573341770 143490178250909058 167417483891646322) (.w4 130257645853542130 411170076418314382 428058983035244326 63545138739615322)) (.seq (.w4 11616926796296094 16256569327288606 196689846281109506 64108414951691350) (.w4 273954899281522730 167553754645075538 182753751275079154 337852384969855686))) (.seq (.seq (.w4 283238574359780998 157416923003031834 162625004859365070 180361239759099426) (.w4 193731051939104734 352911207772038 183175843592209678 433825264288860318)) (.seq (.w4 53555727763968078 114917723527905610 273951296066619150 169101669461202502) (.w4 370781555945608398 200629649974169882 394738631038015058 131814034633465105)))) (.seq (.seq (.seq (.w4 164462559289216894 388930911996416378 286616437331134318 49751353049286054) (.w4 167129274588270602 193306992940617734 51586433831605630 16256569327289710)) (.seq (.w4 196689846281109506 128706922106786902 433825264341815042 248195025619325006) (.w4 189234642065754078 199501108679876202 182327050555430434 11616003362723398))) (.seq (.seq (.w4 154037604359898611 114072830552639342 64391865551881714 70861344822205326) (.w4 146861508319194930 199364030715863422 182331504467973326 273951523476673622)) (.seq (.w4 169101669461202502 120545904590750027 449309179975111318 201330696034393958) (.seq (.w4 273946803317315110 154038420115887698 169101656559260298 369511383885256262) (.w4 165169154406942454 274086681664103314 205410828935434522 121106977480186766)))))) (.seq (.seq (.seq (.seq (.w4 64108088572579622 428488522930259726 199501533868922402 201051862452474962) (.w4 11615355049547138 166987905601836290 200626450223535178 61998838768770671)) (.seq (.w4 169101669443769926 165156398521159287 43844213985188002 167549502492317446) (.w4 353203333174354 351496986068190298 75464891105674 201049221237245010))) (.seq (.seq (.w4 200626450223535178 147004745690162299 139123085622321346 146301423187600506) (.w4 86346613307939962 199501486635419614 193729510099850258 11615355049547142)) (.seq (.w4 16680268038345986 351496986067664910 75464891105674 187400330566632530) (.w4 169101656559261266 145460527646873158 180784689263480914 143208130936804426)))) (.seq (.seq (.seq (.w4 344034132470596790 253579286697939974 97604469819114433 165156209332915146) (.w4 145739804807861714 200626866818716310 283342990215418942 21043495090848574)) (.seq (.w4 157418774264748462 115338359823213738 242002292437617058 199782948671131350) (.w4 39336143043235846 167408438547383266 166990542537041670 187404178520866818))) (.seq (.seq (.w4 169101656559261266 31315909133571654 196545492558619054 289013418581923286) (.w4 256499035508900438 64390164814829814 147001644676091702 183035200497851430)) (.seq (.w4 194012544195698282 10063797758267470 39900274097455354 180636989685699222) (.seq (.w4 400188235696902794 182752329658340558 21081561514579006 90287095456410965) (.w4 71004242630608686 211177243511036814 49892730358534742 199501473694421658))))))) (.seq (.seq (.seq (.seq (.seq (.w4 194012539975438298 189221907566243670 60590364355663454 351496986067533834) (.w4 75464891105674 187400330566632530 63546895235880530 182330993322823286)) (.seq (.w4 164420547023934150 127582555582437806 256504150943404410 115338359692922562) (.w4 136587697455827362 167270583207137078 149113260904354458 13873369439735414))) (.seq (.seq (.w4 180642663195808026 193871798069956614 189221907566243670 182752724695848542) (.w4 38913917835220030 400188248582193626 200627425185832558 290279438491487863)) (.seq (.w4 157422184630256374 165160551583126058 384569625876569210 255652299942600102) (.w4 63826424590698966 66926944283854830 16678811879673462 38913930562699702)))) (.seq (.seq (.seq (.w4 199363017076835422 180501964362552526 169101669443769366 189221907566243670) (.w4 94228273388787294 104082384325221999 66928477772654626 189225910472478698)) (.seq (.w4 182752737595558406 361525545846117438 246083941787701825 317297415798593622) (.w4 154038111162013042 167268354164336674 41589712368243350 140530683670495510))) (.seq (.seq (.w4 39199799446933646 188240340018593794 116746228761832790 130960169327859162) (.w4 64670815136722786 71426437922621206 147285262865991650 199359177091128942)) (.seq (.w4 199642215535678670 196545492558615614 182753764245312982 426370133175243462) (.seq (.w4 201471489174999146 236091939818542662 86772235984769086 199501486635419626) (.w4 201471489301884758 62563949189858678 274091358856480062 169101669460808766)))))) (.seq (.seq (.seq (.seq (.w4 106757732339582955 259876520538607658 182331508846043998 196686638068995154) (.w4 10067890990816874 400188244287096506 30475788892050638 200629486740480863)) (.seq (.w4 169101669443769898 102811984480607699 165159812839573934 268597868299229186) (.w4 163617052027596738 189227070147471898 11619207393772918 39195401253756522))) (.seq (.seq (.w4 154043316540222574 200626450223535178 165123371098114898 362477868940339402) (.w4 201049624846603326 122345784642573386 429613580634229994 64671704431923526)) (.seq (.w4 322222944439175150 199358180665922194 189227138884638246 10064150040878698) (.w4 154041675724685322 167126121800730354 169101669443772014 64391156980320530)))) (.seq (.seq (.seq (.w4 39336143075870698 200627425185836142 146303824099577259 71004702363819130) (.w4 426370309274670626 49193900602101866 47219336643419754 182333780768784714)) (.seq (.w4 116922829024597574 165168553044150521 370778958515474758 123079896724472414) (.w4 81701649004693270 199642215414564646 274091358891480322 20481786609205578))) (.seq (.seq (.w4 400188248582194622 182752329658340558 116923791084557374 246224700825866897) (.w4 157417043355704206 80856167815644942 13312803170619626 29214155091419162)) (.seq (.w4 136592503618608846 199642215533841622 426370137470342610 49193900602101866) (.seq (.w4 273945875673715342 39336143075872846 39195401283371294 147287917099166830) (.w4 116887593052475674 200626450223535178 9644888350828667 359137844631243002))))))))
def a21 : List (Nat × Nat) := [(2012,68795865201224323764242335264914071582),(2804,37820926865828215005073464855228599565180687884335),(82,61661600094451255447732289),(2334,3114221026694949531605956343696850801674065110646204473373),(1719,5754283757530912051260239917938444432614490117),(1801,263423615885097262973260340940342736477424911934267397),(754,63475788847720097965981662596831862789),(1947,72845307682574187470315585),(506,91391889142079845224645048992814571585),(1908,8397548992434737147866258730967070),(2263,71451765482899400464617849107238871069),(830,306290521983276595519772467826434704908353),(2590,737769560464328875482385183637149951516737),(2551,11430464824807318380338183279525726669047843971107424371207274499573784581)]
noncomputable def s22 := ReplayFast.carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s21,ReplayFast.get4 s21 0) p21).1 a21 = true := by
  simp only [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : ReplayFast.Good4 f s21) : ReplayFast.Good4 f s22 := ReplayFast.splice4 h ok21

def p22 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 199642215682609477 10067212470916562 400188244287095974 154041675875423438) (.w4 200626450223535178 90006024338843615 375703688124245214 277473679974404694)) (.seq (.w4 140255866092716378 146301423396000402 86486002176564346 364582411418274058) (.w4 199359353205887638 196544307162977838 147857743301383554 167127268700656898))) (.seq (.seq (.w4 273945875588259438 51721652045812810 352150847684622 201049221237245018) (.w4 56367139090437702 167412282601047358 255657797629710374 63827206264654906)) (.seq (.w4 66928920093984738 147857743229554666 167131915843862858 169101669443772014) (.w4 353121528516686 201049221237245018 96444859789678150 102811640848386754)))) (.seq (.seq (.seq (.w4 248195553680231170 146301659565200018 47223876561738118 193871978511271666) (.w4 189226065353971082 274091358891480670 51725509024088394 23715454346396346)) (.seq (.w4 162626580910243858 164454617885510226 39336143043241838 182753764164709486) (.w4 23754611732977222 354030144882158669 223708283042728850 221877690892755202))) (.seq (.seq (.w4 144329049612422954 49193668678062186 20478492114230890 400188248582194622) (.w4 167412205420614862 200626450223535178 359095354674553091 182331504467317062)) (.seq (.w4 282358240113792074 165159933129330338 187251763014474834 167270158121631830) (.seq (.w4 248198036241459022 71004547633581914 167410839710664470 162626971868660386) (.w4 92959973717256046 199501473702023182 201471489301884758 182333780768785782)))))) (.seq (.seq (.seq (.seq (.w4 169101669529092426 51722163008504282 187404178521260046 293618081025168978) (.w4 154047207730514914 79731968448864422 186549505918312426 281268889303319834)) (.seq (.w4 50881565103296890 67494464038442790 193729565886581354 189226065353971078) (.w4 16677746750723678 39336143075869730 37367733920672878 167131903037870730))) (.seq (.seq (.w4 169101669460808766 114914098548379202 80822715232489562 199642215527945566) (.w4 137433140308776303 53977360288657306 204145166603199018 179797606887396306)) (.seq (.w4 178390223413253106 177686510200631118 176982801283355574 176279088070988702) (.w4 175575383448818574 174871670236451702 173886477752406882 173464252401915294)))) (.seq (.seq (.seq (.w4 172901285268099902 172197576350962478 171634609217016602 171071642083207786) (.w4 170508674949387002 199642215483252642 337141852575306754 169804966032118502)) (.seq (.w4 199360160708629202 174731310710067926 177124273228944258 201471850196571606) (.w4 180923962052908422 182753192946372934 204004463473529542 63828619566945959))) (.seq (.seq (.w4 422426210711965734 213710475295792734 164458813951250810 406244650852488870) (.w4 287462098989159262 186412496479654846 297596894678554406 199782948676108894)) (.seq (.w4 183175340986013222 193731060586321366 15412256246666630 45670451009225178) (.seq (.w4 39336143075869994 39195401300804578 5982530813625810 187404178520997894) (.w4 201051862304229126 182330993335276174 167512979311628998 182329906592030162))))))) (.seq (.seq (.seq (.seq (.seq (.w4 182753764177026666 114638257616687814 199501473631112394 201051862424945702) (.w4 182753751275082382 268598618693669574 180360591218770014 162628303410499546)) (.seq (.w4 200626450223535178 318566759001129055 162622268738569398 146865154867134634) (.w4 10064089809223786 81277095673922726 131945314594916922 236092829802235662))) (.seq (.seq (.w4 64108569737105786 199781076121488586 201471489301884758 400188248582194622) (.w4 273946661443278030 147286877601470034 200626854035919502 211317693257815114)) (.seq (.w4 86631751807206006 37370014481057566 494159746896522 187398049938998366) (.w4 189226065353971246 274091358891480670 200629649815180350 147322126509348434)))) (.seq (.seq (.seq (.w4 58196521300199041 56226802037097314 11615384775492926 196552871397233294) (.w4 64392986714775146 154043325351529694 63545138699765614 187397740465827730)) (.seq (.w4 200626450223535178 9077815113319999 180782816518409082 169101656559259930) (.w4 366696565076497990 273951085253566346 169101669461202502 72204892177186))) (.seq (.seq (.w4 51721042035672498 53165160332067286 167556623520046333 103379100592309734) (.w4 426370141765308422 424962994345414762 201331112708216274 114914794288518226)) (.seq (.w4 64108414951693934 205408406655021098 147294857650964446 56229735636079874) (.seq (.w4 200626450223535178 103408439379820826 283242036033950293 182330993322823542) (.w4 323454183743361734 139264858195035022 103376171462497406 193729510136026118)))))) (.seq (.seq (.seq (.seq (.w4 273951519401248118 136450580752963154 64108414951689410 199502964054765610) (.w4 22168317123299182 86348533166051706 187396460827445006 11615355049547310)) (.seq (.w4 274091359033300226 182330993231729302 60166657290736326 493652851359746) (.w4 318564266685990334 369229914122559034 211451986641894 424958411652399106))) (.seq (.seq (.w4 201331112708216274 92402525661107282 433825264288860318 70867593954005274) (.w4 189226048176064270 169101656559260878 145181857173050950 131801609207225490)) (.seq (.w4 362479711481302746 143483177203073370 196686139856723826 140249608175033962) (.w4 169101656559260310 369519445160334918 42867899043483426 11340171958620050)))) (.seq (.seq (.seq (.w4 157415557235151510 199783133464037230 426370137470342526 167127268700655722) (.w4 196552871152784446 182753764177026666 132788455383176274 102113412357623590)) (.seq (.w4 64110051337898142 425101124838043690 70868899697989210 189226048176064270) (.w4 132827088642315470 121530526011036305 155586859206780750 32027191357800450))) (.seq (.seq (.w4 201330695997303038 196546050919831078 146301719606271594 169101656559259930) (.w4 313356099451983430 272256763594876290 360929932876517358 196686230051033370)) (.seq (.w4 182330516625235562 360961633832736326 235254920326615637 182325508535821154) (.seq (.w4 273947022345311314 169101669461202502 16257020317180771 164452290197399482) (.w4 80574525022999126 120160723286560086 0 0))))))))
def a22 : List (Nat × Nat) := [(2551,68792112866309616376075049349056831518),(1371,125133083582015411772776478),(1908,8397422708344228210006103838941214),(818,1356854826871013833504279634055),(1046,66196215674693727009431617),(943,61661710833470739869392961),(2564,1030186398425375524299614543807879878050184775017512775906649236656066806833078313),(2264,2623803742742450603364950285763899231008877245552063275039),(853,421698154872785396486987526846722482738979022018178034844657646336272536302073180556137578501)]
noncomputable def s23 := ReplayFast.carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s22,ReplayFast.get4 s22 0) p22).1 a22 = true := by
  simp only [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : ReplayFast.Good4 f s22) : ReplayFast.Good4 f s23 := ReplayFast.splice4 h ok22

def p23 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 360931014952554821 116040032773804410 102107416552222514 424960353333741342) (.w4 49193337972659666 193590331737448042 144609828808495630 70868899697987262)) (.seq (.w4 63545727104652838 167131486308085650 189226065353973358 182331538651027038) (.w4 441530746010801226 211322443490070418 308426207925970766 67488739168813966))) (.seq (.seq (.w4 93806498970150930 146300671581686354 81561499878235022 136448501896382622) (.w4 63544932458104798 428488522930401070 274091358891479130 147857743300990342)) (.seq (.w4 201330696026915146 183034667923871270 200629649987409154 11651187734812242) (.w4 205414166190032865 94089133503744902 169101656399879150 74805280234047343)))) (.seq (.seq (.seq (.w4 41174432124965098 163617674775167194 103660386612089430 199359091200822114) (.w4 154042698058634794 71004010709980222 71144756791281926 63548982504259862)) (.seq (.w4 182755988966410206 71184107398828742 145594454326452525 268181703045746774) (.w4 183035196203017498 353692959446102 201049221237245018 182753192946372934))) (.seq (.seq (.w4 237646928489059014 155595491848171426 182331508762285262 207354599158518858) (.w4 408354927167866598 165160435565663946 262128672655868774 429039528457601374)) (.seq (.w4 154040052358907026 130959576654350806 81278079281335890 110562373418037150) (.seq (.w4 196821379653632278 273951523366438670 166987201230345810 11618520213561162) (.w4 169101604912567358 200064260489939462 200623456520965178 129023134881223938)))))) (.seq (.seq (.seq (.seq (.w4 167130872236286029 140387171498132382 242003074217742238 180218449299709110) (.w4 273951523434861578 20477775035307394 187404178521260046 182330993335277138)) (.seq (.w4 59571238458299078 49900697454186638 268742720263887798 134198235647387186) (.w4 183034620531114334 154043179059713110 428900839522109910 157418254709235102))) (.seq (.seq (.w4 71426248958745722 9787352234399266 273951523483746306 400188244287096506) (.w4 201045664690810770 166987201230344194 67765455212191562 194012539804390414)) (.seq (.w4 71004010745501238 167409284830139650 169101656559259218 193025606764697158) (.w4 167409310570327322 200064251785842258 136588213191515550 70863273213758522)))) (.seq (.seq (.seq (.w4 199642215522699234 281831916644537602 169101656559255882 81244077101094470) (.w4 140673010265821014 103943236054880018 155585647945912982 426370137470342206)) (.seq (.w4 182755988957768366 201471489351422662 63546481888171590 406247764612288414) (.w4 199642215476827474 251573369395552074 426369785247498570 182755988957768366))) (.seq (.seq (.w4 201471489351422662 247076340026283590 90005122274496414 90567286135917614) (.w4 137012134714477618 426370133175635798 144332442728606382 281832956047463682)) (.seq (.w4 110134658949122674 167410414417679910 200626037747686382 138174189766251582) (.seq (.w4 121106977480186361 64107208095239362 428488522930259726 201330695986155350) (.w4 273951519181706322 94091611793069650 182752737589790574 182325770733426246))))))) (.seq (.seq (.seq (.seq (.seq (.w4 149118985091912390 282815610076995142 424958785447068802 187404513891135366) (.w4 42438350831425114 166985405930479210 169101656559259930 192040457550927430)) (.seq (.w4 75236326409739190 39619559471515650 43843243209199690 199640677880893334) (.w4 166985405998367926 39195401285865754 103938851043748974 146302196316314606))) (.seq (.seq (.w4 199360740474035086 182325770761602926 201049221040771782 3032827936347718) (.w4 145595717127836174 108724110086580134 130678105948753082 64390753228885198)) (.seq (.w4 140674736863252286 193871810840953486 426364236185146754 411176785327621214) (.w4 187397074705518422 189225910472480350 182753764177026666 11618520130985802)))) (.seq (.seq (.seq (.w4 146298661559800894 199360740474035086 132507697632678551 167272769213238318) (.w4 30614881257722410 262132232904315534 273946816290029918 154038437517137490)) (.seq (.w4 182330993441837706 89975410730930886 88597777311018914 109143870046407174) (.w4 281831916544658466 182325770733423218 193729634805682838 187403697845376394))) (.seq (.seq (.w4 201048662688996970 194047934733423874 165160556159242765 108727357042265014) (.w4 166994000117699978 11618520130985802 248195025395455038 167413326405635130)) (.seq (.w4 193871797973221378 182755989141270358 44549563486376646 39195401300803870) (.seq (.w4 200627425185836142 42305237026647895 186552641320063642 180356811718861834) (.w4 166992707370816598 146868947298492234 39336143070240362 39195401300805258)))))) (.seq (.seq (.seq (.seq (.w4 155591428912131182 169101669443769926 30613451148920459 58903679324593222) (.w4 13445178404966634 426368771726442846 251571131875921882 199498750786736190)) (.seq (.w4 154042289906849314 11619443616843630 146864729671799882 10064089810796546) (.w4 400188244287095034 8837400057418958 397804855401720001 63826390213920850))) (.seq (.seq (.w4 334185815477651718 262131906579202430 8800531967450058 38913926267732254) (.w4 146871782124487770 199642271357277730 189225910472479762 41173392785219178)) (.seq (.w4 166987072334008982 182330993190182730 155562323004822214 337994798569823634) (.w4 199642215522701910 154042277170847338 200626450223535178 155585669477601879)))) (.seq (.seq (.seq (.w4 81562414741527034 109145429173143710 424958785326351530 41177928482500650) (.w4 94085053365949078 11619443695620746 201330696096388562 182753192946767430)) (.seq (.w4 273986480196752466 206255232650128197 155726127635306330 41166619745917490) (.w4 199642215535023310 180642070472496722 183175426869630014 62418160573944518))) (.seq (.seq (.w4 297730545600726003 255375124170346734 154190333485059362 406110445900334066) (.w4 439314808332816386 142783759120012298 199507448206790702 70864888989914)) (.seq (.w4 252699204949060926 90287503331503406 182338608222504726 211215941441094) (.seq (.w4 63556344215839266 183034874107201502 425102065533129814 94094953182072030) (.w4 189227697299592398 80997729595457639 100897098 0))))))))
def a23 : List (Nat × Nat) := [(2374,563543991375548159930189004711179540242462),(1773,1257824460501553204927873384572),(1946,918829442477990023),(25,58337607551388278668189821),(769,170330211405735128561678712689048301406016007980378824688242245656)]
noncomputable def s24 := ReplayFast.carry4 6 s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s23,ReplayFast.get4 s23 0) p23).1 a23 = true := by
  simp only [s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : ReplayFast.Good4 f s23) : ReplayFast.Good4 f s24 := ReplayFast.splice4 h ok23

def p24 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 262127942291886317 338967497214861238 103797061049061934 199642211056554022) (.w4 367682463082025998 432280759799327710 75367130666833490 9793197657229586)) (.seq (.w4 70863264944160770 180360810163935574 214943630374539974 418769204973473934) (.w4 406110450404765638 118153208366960702 286623300558597434 48626367812539046))) (.seq (.seq (.w4 438045434791136346 425100338903461182 131664101566514958 64389567799561438) (.w4 406954389948542974 200627433775762034 182330920352159270 144331454882190410)) (.seq (.w4 273947572106630402 157562179166308979 149118204579877538 135884800384765586) (.w4 63828915693752082 64389568142839606 182753347742800214 273949375879385094)))) (.seq (.seq (.seq (.w4 200627425167739794 167798452873532478 135745772259448798 182751058287987830) (.w4 182331538827448998 236939014592893638 113792820240260626 63826618011291710)) (.seq (.w4 183035191907912826 41589145549866870 111257466440320234 92969890821640862) (.w4 297739384538206590 286616076273651726 144331884378522982 167978552615964382))) (.seq (.seq (.w4 180497394501097030 147845227773236246 383305976705028806 104218041056955554) (.w4 137010820481094302 147848126813642706 183175418295293134 166142655983325190)) (.seq (.w4 118150687035165298 200627425167744618 244218814561195070 367678618957191758) (.seq (.w4 146300091811698194 297735274300383882 144610644853065694 133925088616449806) (.w4 199501108678299726 183034680789636106 166148965333406806 94089146483807294)))))) (.seq (.seq (.seq (.seq (.w4 44263209265731142 299707712257560287 63269560825749902 228217058126401550) (.w4 70865790111386790 147846671059591122 187404986337537842 180220489386628698)) (.seq (.w4 183175426869630014 48626153032716998 236939014734185906 333347962053140806) (.w4 180220476451130530 183175426869630014 383301974008894150 187396477711885570))) (.seq (.seq (.w4 146863926513309222 200627425167740190 244226425243243582 233705820057180678) (.w4 146300091811698194 425247815115676122 70870411536964494 387241138522098282)) (.seq (.w4 187398049923281058 180782812275611174 183175426869629974 16260306066150654) (.w4 48626153032712890 163752549548623282 94088081420390110 144332069147051894)))) (.seq (.seq (.seq (.w4 200626450223535698 113940408254238431 169101669459760334 383342094124257242) (.w4 367680161218632589 383303667113985798 187398049812253982 189225957752903206)) (.seq (.w4 126314767139276662 182331538827448998 155698907328090822 240173229027302698) (.w4 182336636953631310 154149965959205574 145605685762924046 293652976778024630))) (.seq (.seq (.w4 164597614502809454 51722103075317582 44824905074147802 64391629538526454) (.w4 147846237308787838 183033585761198470 79306762364327166 180367527464341286)) (.seq (.w4 168124293787354886 367682265733343790 200627425167742158 297699201870140478) (.seq (.w4 426650208093283666 367681496603103074 144610606198362782 424398360931011746) (.w4 63545138739616086 264093899088407870 200627008585142898 180501333003540006))))))) (.seq (.seq (.seq (.seq (.seq (.w4 183175418279302166 67206508068410054 135854921302482538 163057705525119458) (.w4 409199227678437534 187396486244536866 180501328708965958 144331454881403926)) (.seq (.w4 92961524320769278 153896690697678971 165018852023012250 166567905261465758) (.w4 436639610391955206 94088528019266422 146309811225169934 9787043086275866))) (.seq (.seq (.w4 248194033538106802 199360740558712782 196552871328814142 147853478401352062) (.w4 439875022047358814 182753214489501010 136449399606940758 64393120070567694)) (.seq (.w4 189227697440361694 15693044000529271 168400773968765098 187393857737003706) (.w4 182330228843680778 163855548371112646 274235974704104182 157701877050708658)))) (.seq (.seq (.seq (.w4 168433711822607422 397802536379160521 148555353455530226 367682458802787874) (.w4 148589725964506174 168674856945656469 148558600335856774 45810071826138346)) (.seq (.w4 367678614804308350 16256590988645438 183175560253079554 165549406133883986) (.w4 437908786131051174 166286313975257402 131523347069211318 71848908089265390))) (.seq (.seq (.w4 428488252089239310 94088785736576862 92959986673980882 190070443044964970) (.w4 71779656078622 367682274103865558 264107037582363810 199360740558705870)) (.seq (.w4 200626450223537770 168674857287064439 200627008537964702 301358685805024318) (.seq (.w4 32019593362870394 196686638055490738 187405389665469674 367681226131706966) (.w4 59502895835583550 147145800851458289 168393240326643834 50037204508018330)))))) (.seq (.seq (.seq (.seq (.w4 228914496293372326 199500533121880450 16260701253604906 71779682157530) (.w4 183034693680574678 200626450223540434 270713353151809002 153054361626673546)) (.seq (.w4 419615116207130866 199642215535022382 169101656576693842 294500648551487207) (.w4 19639118080054794 493206297187390 196545488374400094 230319358707532335))) (.seq (.seq (.w4 182331508761237062 155273181463384774 148974305913938074 354032210754867242) (.w4 406525799512217318 41589145464537550 64390937904219370 201049624949502038)) (.seq (.w4 39336143062373630 63267499074331014 439875022049842982 187405647409255506) (.seq (.w4 206292121959994454 162204394203065421 163048621813862166 186694572959016782) (.w4 144328224943576246 367690112248645042 46233766254810174 81699308138989242))))) (.seq (.seq (.seq (.w4 131523347244320550 71848908089265390 189092547716515598 146868783987490822) (.w4 190210188176331858 430593919934207258 92959973840066086 201056694242314870)) (.seq (.w4 448325043827054150 169101682333391734 206294033318090334 164315448036362961) (.w4 429464884832436906 294224963065025062 187401356846108526 180783396390377006))) (.seq (.seq (.w4 307762863234028566 307724436034618785 16261474326090250 71968667271866) (.w4 95777425298370774 60588899679537898 64389894187581450 116464285388058710)) (.seq (.w4 63545168647096402 216876879130786 183033585685693526 190071782778148306) (.seq (.w4 199508530427269182 94226585367156258 200627425413894158 247359817579039346) (.w4 91591886 0 0 0))))))))
def a24 : List (Nat × Nat) := [(668,869289846576914567),(2368,2256105845448651120673078291788071276183383650926705885228),(2723,72846488485871235200327815),(1876,6383294105167537864782),(1757,8043559626843561713788),(328,291201543260700949189418043232794683260201612030765464852526986825828066805732761964141771978630857613360),(139,652219758518099743613507298931905910605142908922156425909434841600707695971999749),(698,23295503729549465766838255449065969433218699091973)]
noncomputable def s25 := ReplayFast.carry4 6 s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s24,ReplayFast.get4 s24 0) p24).1 a24 = true := by
  simp only [s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : ReplayFast.Good4 f s24) : ReplayFast.Good4 f s25 := ReplayFast.splice4 h ok24

def p25 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 201470875154451177 301357148295208554 186418852913287290 42293498866637754) (.w4 200626089427800706 196686638055887934 76774770733057398 32018725786686058)) (.seq (.w4 199642215535022122 19602466045891646 156301700511377230 37230629986967530) (.w4 353692740943886 183033585685693530 208504519769264838 308286450030514523))) (.seq (.seq (.w4 186693048016635058 63263053820007606 182330920351765122 60588689180791894) (.w4 212731914158090 183033585685693526 53305824988697286 46233890977680105)) (.seq (.w4 136446191109211834 79307861866778266 224474377422842 196544384567805014) (.w4 81703886750815518 189092547714025254 367684236920959430 44263505773137058)))) (.seq (.seq (.seq (.w4 71427490776222 169101678034497750 187405106428710974 92959973840066086) (.w4 273958713210374774 94091070658516562 430735562858532826 287456919259123754)) (.seq (.w4 50881754027463866 157839023972493134 53282503285215870 37226914696463734) (.w4 136446951394184414 79307861866778266 492591946860538 39056592311748390))) (.seq (.seq (.w4 435379252136707162 384433664702885690 367684236870103494 39900347152795058) (.w4 190071782778143706 93809110163722302 439879433021229650 264099895223201742)) (.seq (.w4 199501512394085922 183034667923871314 189225910495548502 264131952711636222) (.seq (.w4 153056650953560429 14146538146965326 63548776656470410 298300680783077198) (.w4 196553043263696798 199501512394085922 169101678033704530 264095806266873090)))))) (.seq (.seq (.seq (.seq (.w4 123359411836126306 99584746190605538 155730684853029858 154186841300995746) (.w4 57920805976216134 302385297937073298 16256384790110534 351863048307954)) (.seq (.w4 324612406356149510 201331971493926774 201049594713544238 183175405392434782) (.w4 350796550055727814 199679371168518262 426505360431059273 319830454374306078))) (.seq (.seq (.w4 297740428310943142 35678321260564862 352936832217302 70375187218446) (.w4 51441139032458682 200627008585401778 180923549763966546 183175426869630014)) (.seq (.w4 264095806266872518 154178341938566699 382457966863125794 391463491067250454) (.w4 199359116908632974 199501512407061710 182753192947160658 67207921154462406)))) (.seq (.seq (.seq (.w4 31039583727885930 267198146942931502 419621897618524366 13159386950471918) (.w4 356548899052202 157557007772615826 49337696210067858 350794282322167174)) (.seq (.w4 201049624765989926 183175405392434782 273947572106760902 62601057510428790) (.w4 117738580700115145 391463491067250454 187398049672272782 169101669459760730))) (.seq (.seq (.w4 273947572106630402 384436146942159735 201049624765992442 384467994125997118) (.w4 155871821385374857 50036886932757966 201471304655122886 301953481710174790)) (.seq (.w4 182331551681287634 146864729672455750 268457689317416399 94226169036341250) (.seq (.w4 384437817888933646 144331884378526926 273947572106629082 182337362958294354) (.w4 335002139621528262 123782617591656674 430588293451027102 200627008465602542))))))) (.seq (.seq (.seq (.seq (.seq (.w4 189085976178398802 163897977114758795 267190600776353298 155875588212592882) (.w4 44129468276867474 40464448373464966 39900428775130282 428488251966685882)) (.seq (.w4 395554442908860418 146302419835097758 130963807302004510 201330696026916594) (.w4 180782812275217958 142783772006880278 62706911278732546 169101656753645778))) (.seq (.seq (.w4 124730509487576646 200626407482274018 169101656576300582 155703240832652542) (.w4 240173229027307158 229200146200986770 44263505981539366 125893078630596610)) (.seq (.w4 382466560820187242 63555949056429538 71004225499236118 391327551064049446) (.w4 201330695899515498 180360591220610642 189086590323332182 367678601991358326)))) (.seq (.seq (.seq (.w4 200626450223541110 192048694973537618 425101361117473398 383302086500750610) (.w4 167690682389040642 21333671854944254 201330695899516942 169101656576300614)) (.seq (.w4 67207921154461702 49194200058142314 40470899409323383 49197130522231978) (.w4 146297836809815474 409201821568012822 430599769678088822 199359619568185342))) (.seq (.seq (.w4 180220489385579726 183175426867926026 367678601991360518 200626450223541110) (.w4 87471154868755794 123790292668460986 115899269488521010 228207802381830126)) (.seq (.w4 62563334840986482 199501486637257934 62601358275974402 634600783029513) (.seq (.w4 47218829692707358 62418628909016074 157278607903360390 248190563016970762) (.w4 144610644852279914 196693832369647830 199501108678300274 273951111154046546)))))) (.seq (.seq (.seq (.seq (.w4 391472544708364914 94124317970994238 354034629181641097 270850797623641606) (.w4 39900428763727078 49750704320218238 187397968371590786 367678601906820178)) (.seq (.w4 346888847057163326 32017780796102661 346852670768884270 182336636824786514) (.w4 435487559550964422 147849488346188686 311522522960042330 290561858700248026))) (.seq (.seq (.w4 42292592402563074 168685950982493654 187402550848202778 183175426869630546) (.w4 169101656731485942 167657947290605126 146297759690338254 92959973822894094)) (.seq (.w4 199501108678298230 273947572063508050 182337362958294354 94084920265347782) (.seq (.w4 103237555659377271 200623967646191654 144331454881404498 31315802987334079) (.w4 70667326132826 407509879468920314 63555949025241718 70866455833282326))))) (.seq (.seq (.seq (.w4 228219029420181474 62700460263025522 264105843692735090 189229913423677302) (.w4 201049624778970318 183175426869236742 405258594016137926 162767713523796406)) (.seq (.w4 31174004378902010 406103067354006338 90286876320139710 9785702941921286) (.w4 134337327924052954 212951182545578 183175426836210210 83250878096941730))) (.seq (.seq (.w4 154180429046679286 143628184049886982 182331538827449602 106897214595764934) (.w4 167695711749476882 92260220744437822 168115029446166498 307441049810968366)) (.seq (.w4 199501486635421774 67206508104586322 282676268373706486 6831285147341130) (.seq (.w4 152493580786668554 180647293128476990 201049624761275466 311985602028966598) (.w4 60490364630276281 0 0 0))))))))
def a25 : List (Nat × Nat) := [(1184,2341933080085977510126307664478799037164921494622756667440),(349,911161652015348929291719548976),(1344,95118494408839),(2216,5753912163037581167059876719968916120099471425),(429,36541466104010395754400937087087033460652188631056)]
noncomputable def s26 := ReplayFast.carry4 6 s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s25,ReplayFast.get4 s25 0) p25).1 a25 = true := by
  simp only [s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : ReplayFast.Good4 f s25) : ReplayFast.Good4 f s26 := ReplayFast.splice4 h ok25

def p26 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.w4 63544262401132213 201330696240312110 201364518866195538 300545857743035897) (.seq (.w4 367402164910101038 21322406094770558 146302423949842802 70864140945402046) (.w4 382456063842781698 146869089183543458 282678025120847450 83248734912581962))) (.seq (.w4 44263505930686750 187398049572651994 180501964362290758 182753192927892494) (.seq (.w4 144331454882190418 188945852834320346 62702998563525886 7395497886519343) (.w4 325037934494026046 201049624982397318 182753192927892490 62702934233912402)))) (.seq (.seq (.w4 21333341081480859 363748784183251546 201049624668082506 62702934246626310) (.seq (.w4 419755174873207974 35823190668280914 155696523523593278 21326696881657434) (.w4 212693264308594 30479783295516690 64108745765097758 197256610527384234))) (.seq (.seq (.w4 184018747860659834 146302423949848218 90144524015052990 35818878724409102) (.w4 199356565798977538 201049590418576590 182753192927499266 143626964268422230)) (.seq (.w4 62735786457240834 438049025363357897 222719237897531282 169101669448486050) (.w4 67207921154199514 63546582016494755 187398762596872394 188944435518837834))))) (.seq (.seq (.seq (.w4 48626368052758495 74880646055146 428487719783567438 189086581766952142) (.seq (.w4 182331551631217310 333314634086027974 44404247425385830 307452732065906690) (.w4 167694307445773318 169101656576298150 354029959267980870 418769518743455098))) (.seq (.w4 433970816565710486 136447746064061646 51725539232777998 232294553933774862) (.seq (.w4 146865146248238086 167690648139403250 126314058451192998 113797479995740838) (.w4 169101656575907410 222158778115917686 180782812275217990 155697627330188350)))) (.seq (.seq (.w4 83248747799060158 232294554046109866 774281681376262 183034680757920790) (.seq (.w4 146302393862656006 70864802319107846 67204064254037510 182328888987817554) (.w4 210729124927574726 89721121656475650 154186708241165950 201049624630730598))) (.seq (.seq (.w4 63267275733012486 182329928331367962 199113522224501834 216760566219017) (.w4 229198324901287686 182330933218055170 345832810042430574 145457238810886374)) (.seq (.w4 243693715189469226 184014916863728078 199077929736540446 64111430032499770) (.w4 325046249954021482 63274577102834178 70865790111519390 187393879309487622)))))) (.seq (.seq (.seq (.seq (.w4 182753764175975982 189225936242283606 113797479999935738 62739858067756094) (.seq (.w4 49755420421329165 151512721898014078 367682776745185570 196546025121584190) (.w4 143482060510664150 40616485817716719 63266644382789678 82263585370607758))) (.seq (.w4 199501473906635118 201478692241872154 428899435067675902 301672204302095610) (.seq (.w4 42018569414317526 222721539982041630 142780232970612686 113797480113573874) (.w4 71852842226750 183034822413463766 144331454882190410 351641086622468387)))) (.seq (.seq (.w4 149113299657232718 64111086518867526 351673565196005418 145456637612331281) (.seq (.w4 208937705909196946 154323369975943438 67206555364692218 445228608648194258) (.w4 200627425412327614 201478692010137122 428899435024553214 37085198087034106))) (.seq (.seq (.w4 301672195711894010 17843637222839766 214284076777416101 89452205325493662) (.w4 190070382610156022 433825264285193502 87477515950855418 287464942264586354)) (.seq (.w4 169101656574858822 230462668893001174 433827970187730786 184723594922494270) (.w4 351638943590847626 642065433037090 71848908146540554 45529975752034818))))) (.seq (.seq (.seq (.w4 425247527367149326 180509510720237470 143627011525776402 182328888987817218) (.seq (.w4 201471485283866070 199501473906627834 222722880147623998 67208273352798158) (.w4 44262238594338778 62711974982649190 169101678034490574 63262796141462887))) (.seq (.seq (.w4 182331538797171030 27241668824240838 154745496418714230 147142339326710094) (.w4 182331538833354490 143348585846866906 439875022040797262 182753214404957390)) (.seq (.w4 234825645797774022 34696341456357090 244255054361341686 143628184015145278) (.w4 182328888987817218 146302707447179454 222722862967887130 67208273352798158)))) (.seq (.seq (.w4 71719550128090 183034693564444886 136458010995659462 64390989775701774) (.seq (.w4 187393449794023510 276906060699899134 63274744692543778 182331538814734478) (.w4 50041056020370118 162908042968105866 362192979517577150 180219110659006142))) (.seq (.seq (.w4 367678739351408626 366979003273120930 199360774918451150 439875022011176486) (.w4 438047371767649366 20477775030719694 146868783987752974 183030587655008090)) (.seq (.w4 196577000451281606 422709446810866025 182332187386386366 430593142586021146) (.w4 187274834 0 0 0)))))))
def a26 : List (Nat × Nat) := [(808,8301958167861543444615),(503,626468994176528551573804122247),(1281,34730239642893093134146129595325857836),(1578,10330861302643583205408),(1307,1739632368834686894372065735475883655177674757),(445,61963942288366150154305601),(126,153415290301491754278439136906490250971699778135752730),(3082,25512765393309340148790917447001099953551914974638280834908298),(345,61963942288366150154534977),(3093,4158329775934292467370820180607041),(1059,380156674338652124184199860414095279317344735296233504),(1396,42040993696473898773045765501919035457),(1428,63166547382715882952693116508145032570061620049625518867277284385794803502049791871942661)]
noncomputable def s27 := ReplayFast.carry4 6 s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s26,ReplayFast.get4 s26 0) p26).1 a26 = true := by
  simp only [s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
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
  let v : Nat := (if page < 56 then (if page < 28 then (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then 0x27ea4fd09f993f227e24fc09f793ee27da4fb09f593ea27d24fa09f393e627ca4f909f193e227c24f809ef93de27ba42807df0ee71b9636ec6db0db11b422a2c5420a7d14f229cc5340a6414c0297050609c1136024f43c587760dda1ac435405eb0ad814e01fb03f107940e641c4820103da042000c8014 else (if page < 2 then 0x286a50d0a199432286250c0a17942e285a50b0a15942a285250a0a139426284a5090a11942228425080a0f941e283a5070a0d941a28325060a0b9416282a5050a09941228225040a07940e281a5030a05940a28125020a039406280a5010a019402280250009ff93fe27fa4ff09fd93fa27f24fe09fb93f6 else 0x28ec51d4a3a147328e451c4a38146f28dc51b4a36146b28d451a4a34146728cc5194a32146328c45184a30145f28bc5174a2e145b28b45164a2c145728ac5154a2a145328a45144a28144f289c5134a26144b28945124a241447288c5114a22144328845104a20143f287c50f4a1e143b287450e0a1b9436)) else (if page < 5 then (if page < 4 then 0x296c52d4a5a14b3296452c4a5814af295c52b4a5614ab295452a4a5414a7294c5294a5214a329445284a50149f293c5274a4e149b29345264a4c1497292c5254a4a149329245244a48148f291c5234a46148b29145224a441487290c5214a42148329045204a40147f28fc51f4a3e147b28f451e4a3c1477 else 0x29ec53d4a7a14f329e453c4a7814ef29dc53b4a7614eb29d453a4a7414e729cc5394a7214e329c45384a7014df29bc5374a6e14db29b45364a6c14d729ac5354a6a14d329a45344a6814cf299c5334a6614cb29945324a6414c7298c5314a6214c329845304a6014bf297c52f4a5e14bb297452e4a5c14b7) else (if page < 6 then 0x2a7054dca9b15352a6854cca9915312a6054bca97152d2a5854aca9515292a50549ca9315252a48548ca9095202a3e5478a8e951c2a365468a8c95182a2e5458a8a95142a265448a8895102a1e5438a86950b2a145424a8415072a0c5414a8215032a045404a8014ff29fc53f4a7e14fb29f453e4a7c14f7 else 0x2af055dcabb15752ae855ccab915712ae055bcab7156d2ad855acab515692ad0559cab315652ac8558cab115612ac0557caaf155d2ab8556caad15592ab0555caab15552aa8554caa915512aa0553caa7154d2a98552caa515492a90551caa315452a88550caa115412a8054fca9f153d2a7854eca9d1539))) else (if page < 10 then (if page < 8 then 0x2b7056dcadb15b52b6856ccad915b12b6056bcad715ad2b5856acad515a92b50569cad315a52b48568cad115a12b40567cacf159d2b38566cacd15992b30565cacb15952b28564cac915912b20563cac7158d2b18562cac515892b10561cac315852b08560cac115812b0055fcabf157d2af855ecabd1579 else (if page < 9 then 0x2bf257e0afb95f62bea57d0af995f22be257c0af795ee2bda57b0af595ea2bd257a0af395e62bca5790af115e12bc0577caef15dd2bb8576caed15d92bb0575caeb15d52ba8574cae915d12ba0573cae715cd2b98572cae515c92b90571cae315c52b88570cae115c12b8056fcadf15bd2b7856ecadd15b9 else 0x2c7258e0b1b96362c6a58d0b1996322c6258c0b17962e2c5a58b0b15962a2c5258a0b1396262c4a5890b1196222c425880b0f961e2c3a5870b0d961a2c325860b0b96162c2a5850b0996122c225840b07960e2c1a5830b05960a2c125820b0396062c0a5810b0196022c025800aff95fe2bfa57f0afd95fa)) else (if page < 12 then (if page < 11 then 0x2cf459e4b3c16772cec59d4b3a16732ce459c4b38166f2cdc59b4b36166b2cd459a4b3416672ccc5994b3216632cc45984b30165f2cbc5974b2e165b2cb45964b2c16572cac5954b2a16532ca45944b28164e2c9a5930b25964a2c925920b2396462c8a5910b2196422c825900b1f963e2c7a58f0b1d963a else 0x2d745ae4b5c16b72d6c5ad4b5a16b32d645ac4b5816af2d5c5ab4b5616ab2d545aa4b5416a72d4c5a94b5216a32d445a84b50169f2d3c5a74b4e169b2d345a64b4c16972d2c5a54b4a16932d245a44b48168f2d1c5a34b46168b2d145a24b4416872d0c5a14b4216832d045a04b40167f2cfc59f4b3e167b) else (if page < 13 then 0x2df45be4b7c16f72dec5bd4b7a16f32de45bc4b7816ef2ddc5bb4b7616eb2dd45ba4b7416e72dcc5b94b7216e32dc45b84b7016df2dbc5b74b6e16db2db45b64b6c16d72dac5b54b6a16d32da45b44b6816cf2d9c5b34b6616cb2d945b24b6416c72d8c5b14b6216c32d845b04b6016bf2d7c5af4b5e16bb else 0x2e745ce4b9c17372e6c5cd4b9a17332e645cc4b98172f2e5c5cb4b96172b2e545ca4b9417272e4c5c94b9217232e445c84b90171f2e3c5c74b8e171b2e345c64b8c17172e2c5c54b8a17132e245c44b88170f2e1c5c34b86170b2e145c24b8417072e0c5c14b8217032e045c04b8016ff2dfc5bf4b7e16fb)))) else (if page < 21 then (if page < 17 then (if page < 15 then 0x2ef45de4bbc17772eec5dd4bba17732ee45dc4bb8176f2edc5db4bb6176b2ed45da4bb417672ecc5d94bb217632ec45d84bb0175f2ebc5d74bae175b2eb45d64bac17572eac5d54baa17532ea45d44ba8174f2e9c5d34ba6174b2e945d24ba417472e8c5d14ba217432e845d04ba0173f2e7c5cf4b9e173b else (if page < 16 then 0x2f745ee4bdc17b72f6c5ed4bda17b32f645ec4bd817af2f5c5eb4bd617ab2f545ea4bd417a72f4c5e94bd217a32f445e84bd0179f2f3c5e74bce179b2f345e64bcc17972f2c5e54bca17932f245e44bc8178f2f1c5e34bc6178b2f145e24bc417872f0c5e14bc217832f045e04bc0177f2efc5df4bbe177b else 0x2ff45fe4bfc17f72fec5fd4bfa17f32fe45fc4bf817ef2fdc5fb4bf617eb2fd45fa4bf417e72fcc5f94bf217e32fc45f84bf017df2fbc5f74bee17db2fb45f64bec17d72fac5f54bea17d32fa45f44be817cf2f9c5f34be617cb2f945f24be417c72f8c5f14be217c32f845f04be017bf2f7c5ef4bde17bb)) else (if page < 19 then (if page < 18 then 0x307460e4c1c1837306c60d4c1a1833306460c4c18182f305c60b4c16182b305460a4c141827304c6094c12182330446084c10181f303c6074c0e181b30346064c0c1817302c6054c0a181330246044c08180f301c6034c06180b30146024c041807300c6014c02180330046004c0017ff2ffc5ff4bfe17fb else 0x30f461e4c3c187730ec61d4c3a187330e461c4c38186f30dc61b4c36186b30d461a4c34186730cc6194c32186330c46184c30185f30bc6174c2e185b30b46164c2c185730ac6154c2a185330a46144c28184f309c6134c26184b30946124c241847308c6114c22184330846104c20183f307c60f4c1e183b) else (if page < 20 then 0x317662e8c5c98b8316e62d8c5a98b4316662c8c5898b0315e62b8c5618ab315462a4c5418a7314c6294c5218a331446284c50189f313c6274c4e189b31346264c4c1897312c6254c4a189331246244c48188f311c6234c46188b31146224c441887310c6214c42188331046204c40187f30fc61f4c3e187b else 0x31f663e8c7c98f831ee63d8c7a98f431e663c8c7898f031de63b8c7698ec31d663a8c7498e831ce6398c7298e431c66388c7098e031be6378c6e98dc31b66368c6c98d831ae6358c6a98d431a66348c6898d0319e6338c6698cc31966328c6498c8318e6318c6298c431866308c6098c0317e62f8c5e98bc))) else (if page < 24 then (if page < 22 then 0x327664e8c9c9938326e64d8c9a9934326664c8c989930325e64b8c96992c325664a8c949928324e6498c92992432466488c909920323e6478c8e991c32366468c8c9918322e6458c8a991432266448c889910321e6438c86990c32166428c849908320e6418c82990432066408c80990031fe63f8c7e98fc else (if page < 23 then 0x32f665e8cbc997832ee65d8cba997432e665c8cb8997032de65b8cb6996c32d665a8cb4996832ce6598cb2996432c66588cb0996032be6578cae995c32b66568cac995832ae6558caa995432a66548ca89950329e6538ca6994c32966528ca49948328e6518ca2994432866508ca09940327e64f8c9e993c else 0x337666e8cdc99b8336e66d8cda99b4336666c8cd899b0335e66b8cd699ac335666a8cd499a8334e6698cd299a433466688cd099a0333e6678cce999c33366668ccc9998332e6658cca999433266648cc89990331e6638cc6998c33166628cc49988330e6618cc2998433066608cc0998032fe65f8cbe997c)) else (if page < 26 then (if page < 25 then 0x33f667e8cfc99f833ee67d8cfa99f433e667c8cf899f033de67b8cf699ec33d667a8cf499e833ce6798cf299e433c66788cf099e033be6778cee99dc33b66768cec99d833ae6758cea99d433a66748ce899d0339e6738ce699cc33966728ce499c8338e6718ce299c433866708ce099c0337e66f8cde99bc else 0x347668e8d1c9a38346e68d8d1a9a34346668c8d189a30345e68b8d169a2c345668a8d149a28344e6898d129a2434466888d109a20343e6878d0e9a1c34366868d0c9a18342e6858d0a9a1434266848d089a10341e6838d069a0c34166828d049a08340e6818d029a0434066808d009a0033fe67f8cfe99fc) else (if page < 27 then 0x34f669e8d3c9a7834ee69d8d3a9a7434e669c8d389a7034de69b8d369a6c34d669a8d349a6834ce6998d329a6434c66988d309a6034be6978d2e9a5c34b66968d2c9a5834ae6958d2a9a5434a66948d289a50349e6938d269a4c34966928d249a48348e6918d229a4434866908d209a40347e68f8d1e9a3c else 0x357c6af4d5e1abb35746ae4d5c1ab7356c6ad4d5a1ab335646ac4d581aaf355c6ab4d561aab35546aa4d541aa7354c6a94d521aa335426a80d4f9a9e353a6a70d4d9a9a35326a60d4b1a9535286a4cd491a91351e6a38d469a8c35166a28d449a88350e6a18d429a8435066a08d409a8034fe69f8d3e9a7c))))) else (if page < 42 then (if page < 35 then (if page < 31 then (if page < 29 then 0x35fc6bf4d7e1afb35f46be4d7c1af735ec6bd4d7a1af335e46bc4d781aef35dc6bb4d761aeb35d46ba4d741ae735cc6b94d721ae335c46b84d701adf35bc6b74d6e1adb35b46b64d6c1ad735ac6b54d6a1ad335a46b44d681acf359c6b34d661acb35946b24d641ac7358c6b14d621ac335846b04d601abf else (if page < 30 then 0x367c6cf4d9e1b3b36746ce4d9c1b37366c6cd4d9a1b3336646cc4d981b2f365c6cb4d961b2b36546ca4d941b27364c6c94d921b2336446c84d901b1f363c6c74d8e1b1b36346c64d8c1b17362c6c54d8a1b1336246c44d881b0f361c6c34d861b0b36146c24d841b07360c6c14d821b0336046c04d801aff else 0x36fe6df8dbe9b7c36f66de8dbc9b7836ee6dd8dba9b7436e66dc8db89b7036de6db8db69b6c36d66da8db49b6836ce6d98db29b6436c66d88db09b5f36bc6d74dae1b5b36b46d64dac1b5736ac6d54daa1b5336a46d44da81b4f369c6d34da61b4b36946d24da41b47368c6d14da21b4336846d04da01b3f)) else (if page < 33 then (if page < 32 then 0x377e6ef8dde9bbc37766ee8ddc9bb8376e6ed8dda9bb437666ec8dd89bb0375e6eb8dd69bac37566ea8dd49ba8374e6e98dd29ba437466e88dd09ba0373e6e78dce9b9c37366e68dcc9b98372e6e58dca9b9437266e48dc89b90371e6e38dc69b8c37166e28dc49b88370e6e18dc29b8437066e08dc09b80 else 0x38006ffcdff1bfd37f86fecdfd1bf937f06fdcdfb1bf537e86fccdf91bf137e06fbcdf71bed37d86facdf51be937d06f9cdf31be537c86f8cdf11be137c06f7cdef1bdd37b86f68dec9bd837ae6f58dea9bd437a66f48de89bd0379e6f38de69bcc37966f28de49bc8378e6f18de29bc437866f08de09bc0) else (if page < 34 then 0x388070fce1f1c3d387870ece1d1c39387070dce1b1c35386870cce191c31386070bce171c2d385870ace151c293850709ce131c253848708ce111c213840707ce0f1c1d3838706ce0d1c193830705ce0b1c153828704ce091c113820703ce071c0d3818702ce051c093810701ce031c053808700ce011c01 else 0x39027200e3f9c7e38fa71f0e3d9c7a38f271e0e3b9c7638ea71d0e399c7238e271c0e379c6e38da71b0e359c6a38d271a0e339c6638ca7190e319c6238c27180e2f9c5e38ba7170e2d9c5a38b27160e2b9c5538a8714ce291c5138a0713ce271c4d3898712ce251c493890711ce231c453888710ce211c41))) else (if page < 38 then (if page < 36 then 0x39867308e609cc0397e72f8e5e9cbc397672e8e5c9cb8396e72d8e5a9cb4396672c8e581caf395c72b4e561cab395472a4e541ca7394c7294e521ca339447284e501c9f393c7274e4d9c9a39327260e4b9c96392a7250e499c9239227240e479c8e391a7230e459c8a39127220e439c86390a7210e419c82 else (if page < 37 then 0x3a067408e809d0039fe73f8e7e9cfc39f673e8e7c9cf839ee73d8e7a9cf439e673c8e789cf039de73b8e769cec39d673a8e749ce839ce7398e729ce439c67388e709ce039be7378e6e9cdc39b67368e6c9cd839ae7358e6a9cd439a67348e689cd0399e7338e669ccc39967328e649cc8398e7318e629cc4 else 0x3a867508ea09d403a7e74f8e9e9d3c3a7674e8e9c9d383a6e74d8e9a9d343a6674c8e989d303a5e74b8e969d2c3a5674a8e949d283a4e7498e929d243a467488e909d203a3e7478e8e9d1c3a367468e8c9d183a2e7458e8a9d143a267448e889d103a1e7438e869d0c3a167428e849d083a0e7418e829d04)) else (if page < 40 then (if page < 39 then 0x3b08760cec11d813b0075fcebf1d7d3af875ecebd1d793af075dcebb1d753ae875cceb91d713ae075bceb71d6d3ad875aceb51d693ad0759ceb29d643ac67588eb09d603abe7578eae9d5c3ab67568eac9d583aae7558eaa9d543aa67548ea89d503a9e7538ea69d4c3a967528ea49d483a8e7518ea29d44 else 0x3b88770cee11dc13b8076fcedf1dbd3b7876ecedd1db93b7076dcedb1db53b6876cced91db13b6076bced71dad3b5876aced51da93b50769ced31da53b48768ced11da13b40767cecf1d9d3b38766cecd1d993b30765cecb1d953b28764cec91d913b20763cec71d8d3b18762cec51d893b10761cec31d85) else (if page < 41 then 0x3c08780cf011e013c0077fceff1dfd3bf877ecefd1df93bf077dcefb1df53be877ccef91df13be077bcef71ded3bd877acef51de93bd0779cef31de53bc8778cef11de13bc0777ceef1ddd3bb8776ceed1dd93bb0775ceeb1dd53ba8774cee91dd13ba0773cee71dcd3b98772cee51dc93b90771cee31dc5 else 0x3c88790cf211e413c8078fcf1f1e3d3c7878ecf1d1e393c7078dcf1b1e353c6878ccf191e313c6078bcf171e2d3c5878acf151e293c50789cf131e253c48788cf111e213c40787cf0f1e1d3c38786cf0d1e193c30785cf0b1e153c28784cf091e113c20783cf071e0d3c18782cf051e093c10781cf031e05)))) else (if page < 49 then (if page < 45 then (if page < 43 then 0x3d0a7a10f411e813d0079fcf3f1e7d3cf879ecf3d1e793cf079dcf3b1e753ce879ccf391e713ce079bcf371e6d3cd879acf351e693cd0799cf331e653cc8798cf311e613cc0797cf2f1e5d3cb8796cf2d1e593cb0795cf2b1e553ca8794cf291e513ca0793cf271e4d3c98792cf251e493c90791cf231e45 else (if page < 44 then 0x3d8a7b10f619ec23d827b00f5f9ebe3d7a7af0f5d9eba3d727ae0f5b9eb63d6a7ad0f599eb23d627ac0f579eae3d5a7ab0f559eaa3d527aa0f539ea63d4a7a90f519ea23d427a80f4f9e9e3d3a7a70f4d9e9a3d327a60f4b9e963d2a7a50f499e923d227a40f479e8e3d1a7a30f459e8a3d127a20f439e86 else 0x3e0a7c10f819f023e027c00f7f9efe3dfa7bf0f7d9efa3df27be0f7b9ef63dea7bd0f799ef23de27bc0f779eee3dda7bb0f759eea3dd27ba0f739ee63dca7b90f719ee23dc27b80f6f9ede3dba7b70f6d9eda3db27b60f6b9ed63daa7b50f699ed23da27b40f679ece3d9a7b30f659eca3d927b20f639ec6)) else (if page < 47 then (if page < 46 then 0x3e8a7d10fa19f423e827d00f9f9f3e3e7a7cf0f9d9f3a3e727ce0f9b9f363e6a7cd0f999f323e627cc0f979f2e3e5a7cb0f959f2a3e527ca0f939f263e4a7c90f919f223e427c80f8f9f1e3e3a7c70f8d9f1a3e327c60f8b9f163e2a7c50f899f123e227c40f879f0e3e1a7c30f859f0a3e127c20f839f06 else 0x3f0a7e10fc19f823f027e00fbf9f7e3efa7df0fbd9f7a3ef27de0fbb9f763eea7dd0fb99f723ee27dc0fb79f6e3eda7db0fb59f6a3ed27da0fb39f663eca7d90fb19f623ec27d80faf9f5e3eba7d70fad9f5a3eb27d60fab9f563eaa7d50fa99f523ea27d40fa79f4e3e9a7d30fa59f4a3e927d20fa39f46) else (if page < 48 then 0x3f8e7f18fe29fc43f867f08fe09fc03f7e7ef8fde9fbc3f767ee8fdc9fb83f6e7ed8fda9fb43f667ec8fd89fb03f5e7eb8fd69fac3f567ea8fd49fa83f4e7e94fd21fa33f447e84fd01f9f3f3c7e74fce1f9b3f347e64fcc1f973f2c7e54fca1f933f227e40fc79f8e3f1a7e30fc59f8a3f127e20fc39f86 else 0x400e8019002a00440068009000a0003ffe7ff8ffe9ffc3ff67fe8ffc9ff83fee7fd8ffa9ff43fe67fc8ff89ff03fde7fb8ff69fec3fd67fa8ff49fe83fce7f98ff29fe43fc67f88ff09fe03fbe7f78fee9fdc3fb67f68fec9fd83fae7f58fea9fd43fa67f48fe89fd03f9e7f38fe69fcc3f967f28fe49fc8))) else (if page < 52 then (if page < 50 then 0x408e8119022a04440868109020a040407e80f901ea03c407680e901ca038406e80d901aa034406680c9018a030405e80b9016a02c405680a9014a028404e8099012a02440468089010a020403e807900ea01c4036806900ca018402e805900aa01440268049008a010401e8039006a00c40168029004a008 else (if page < 51 then 0x4110821d04320854108820d0412081410081fd03f207d40f881ed03d207940f081dd03b207540e881cd039207140e081bd037206d40d881ad035206940d0819d033206540c8818d031206140c0817d02f205d40b8816902ca05840ae815902aa05440a68149028a050409e8139026a04c40968129024a048 else 0x4190831d06320c54188830d06120c1418082fd05f20bd417882ed05d20b9417082dd05b20b5416882cd05920b1416082bd05720ad415882ad05520a94150829d05320a54148828d05120a14140827d04f209d4138826d04d20994130825d04b20954128824d04920914120823d047208d4118822d0452089)) else (if page < 54 then (if page < 53 then 0x4210841d08321054208840d0812101420083fd07f20fd41f883ed07d20f941f083dd07b20f541e883cd07920f141e083bd07720ed41d883ad07520e941d0839d07320e541c8838d07120e141c0837d06f20dd41b8836d06d20d941b0835d06b20d541a8834d06920d141a0833d06720cd4198832d06520c9 else 0x4290851d0a321454288850d0a12141428084fd09f213d427884ed09d2139427084dd09b2135426884cd0992131426084bd097212d425884ad09521294250849d09321254248848d09121214240847d08f211d4238846d08d21194230845d08b21154228844d08921114220843d087210d4218842d0852109) else (if page < 55 then 0x4310861d0c321854308860d0c12181430085fd0bf217d42f885ed0bd217942f085dd0bb217542e885cd0b9217142e085bd0b7216d42d885ad0b5216942d0859d0b3216542c8858d0b1216142c0857d0af215d42b8856d0ad215942b0855d0ab215542a8854d0a9215142a0853d0a7214d4298852d0a52149 else 0x439487250e421c7438c87150e221c3438487050e021bf437c86f50de21bb437486e50dc21b7436c86d50da21b3436486c50d821af435c86b50d621ab435486a50d421a7434c86950d221a3434486850d0219f433c86750ce219b433486610cba196432a86510c9a1924322863d0c7218d4318862d0c52189)))))) else (if page < 84 then (if page < 70 then (if page < 63 then (if page < 59 then (if page < 57 then 0x441488251042207440c881510222034404880510021ff43fc87f50fe21fb43f487e50fc21f743ec87d50fa21f343e487c50f821ef43dc87b50f621eb43d487a50f421e743cc87950f221e343c487850f021df43bc87750ee21db43b487650ec21d743ac87550ea21d343a487450e821cf439c87350e621cb else (if page < 58 then 0x449489251242247448c8915122224344848905120223f447c88f511e223b447488e511c2237446c88d511a2233446488c5118222f445c88b5116222b445488a51142227444c8895112222344448885110221f443c887510e221b4434886510c2217442c885510a221344248845108220f441c8835106220b else 0x45168a29144a288450e8a19142a28445068a09140a28044fe89f913ea27c44f689e913ca27844ee89d913aa27444e689c9138a27044de89b9136a26c44d689a9134a26744cc8995132226344c48985130225f44bc897512e225b44b4896512c225744ac895512a225344a48945128224f449c8935126224b)) else (if page < 61 then (if page < 60 then 0x45968b29164a2c8458e8b19162a2c445868b09160a2c0457e8af915ea2bc45768ae915ca2b8456e8ad915aa2b445668ac9158a2b0455e8ab9156a2ac45568aa9154a2a8454e8a99152a2a445468a89150a2a0453e8a7914ea29c45368a6914ca298452e8a5914aa29445268a49148a290451e8a39146a28c else 0x46168c29184a308460e8c19182a30446068c09180a30045fe8bf917ea2fc45f68be917ca2f845ee8bd917aa2f445e68bc9178a2f045de8bb9176a2ec45d68ba9174a2e845ce8b99172a2e445c68b89170a2e045be8b7916ea2dc45b68b6916ca2d845ae8b5916aa2d445a68b49168a2d0459e8b39166a2cc) else (if page < 62 then 0x46968d291a4a348468e8d191a2a34446868d091a0a340467e8cf919ea33c46768ce919ca338466e8cd919aa33446668cc9198a330465e8cb9196a32c46568ca9194a328464e8c99192a32446468c89190a320463e8c7918ea31c46368c6918ca318462e8c5918aa31446268c49188a310461e8c39186a30c else 0x47188e2d1c5238947108e1d1c3238547088e0d1c1238147008dfd1bf237d46f88ded1bd237946f08ddd1bb237546e88dcd1b9237146e08dbd1b7236d46d88dad1b5236946d08d9d1b3236546c88d8d1b1236146c08d7d1af235d46b88d6d1ad235946b08d5d1ab235446a68d491a8a350469e8d391a6a34c))) else (if page < 66 then (if page < 64 then 0x47988f2d1e523c947908f1d1e323c547888f0d1e123c147808efd1df23bd47788eed1dd23b947708edd1db23b547688ecd1d923b147608ebd1d723ad47588ead1d523a947508e9d1d323a547488e8d1d123a147408e7d1cf239d47388e6d1cd239947308e5d1cb239547288e4d1c9239147208e3d1c7238d else (if page < 65 then 0x481c9035206240b481490252042407480c901520224034804900520023ff47fc8ff51fe23fb47f48fe51fc23f747ec8fd51fa23f347e48fc51f823ef47dc8fb51f623e947d08f9d1f323e547c88f8d1f123e147c08f7d1ef23dd47b88f6d1ed23d947b08f5d1eb23d547a88f4d1e923d147a08f3d1e723cd else 0x489c9135226244b489491252242447488c9115222244348849105220243f487c90f521e243b487490e521c2437486c90d521a2433486490c5218242f485c90b5216242b485490a52142427484c9095212242348449085210241f483c907520e241b4834906520c2417482c905520a241348249045208240f)) else (if page < 68 then (if page < 67 then 0x492e925924aa49449249245248248f491c9235246248b49149221243a486490a9211241a4824902920123fa47e48fa91f123da47a48f291e123ba47648ea91d1239a47248e291c1237a46e48da91b1235a46a48d291a1233a46648ca9191230a45f48bc917522e245748ac915522a245348a49145228244f else 0x49b0935d26b24d549a8934d26924d149a0933d26724cd4998932d26524c94990931d26324c54988930d26124c1498092fd25f24bd497892ed25d24b9497092dd25b24b5496892cd25924b1496092bd25724ad495892ad25524a94950929d25324a54948928d25124a14940927d24f249d4938926924ca498) else (if page < 69 then 0x4a32946128ba5164a2a9451289a5114a20943d287250d4a18942d28525094a10941d28325054a08940d28125014a0093fd27f24fd49f893ed27d24f949f093dd27b24f549e893cd27924f149e093bd27724ed49d893ad27524e949d0939d27324e549c8938d27124e149c0937d26f24dd49b8936d26d24d9 else 0x4ab8956d2ad25594ab0955d2ab25554aa8954d2a925514a9e95392a6a54c4a9695292a4a5484a8e95192a2a5444a8695092a0a5404a7e94f929ea53c4a7694e929ca5384a6e94d529a25334a6494c5298252f4a5c94b5296252b4a5494a529425274a4c949529225234a449485290251f4a3c947528e251b)))) else (if page < 77 then (if page < 73 then (if page < 71 then 0x4b3e96792cea59b4b3496652cba5964b2a96512c9a5924b22963d2c7258d4b18962d2c525894b10961d2c325854b08960d2c125814b0095fd2bf257d4af895ed2bd25794af095dd2bb25754ae895cd2b925714ae095bd2b7256d4ad895ad2b525694ad0959d2b325654ac8958d2b125614ac0957d2af255d else (if page < 72 then 0x4bd0979d2f325e54bc8978d2f125e14bc0977d2ef25dd4bb8976d2ed25d94bb0975d2eb25d54ba8974d2e925d14ba0973d2e725cd4b8e97192e2a5c44b8697092e0a5be4b7a96f12dda5ba4b7296e12dba5b64b6a96d12d9a5b24b6296c12d7a5ae4b5a96b12d5a5aa4b5296a12d2a5a44b4696892d0a5a0 else 0x4c5298a1313a6264c4a9891311a6224c42988130fa61e4c3a987130da61a4c32986130ba6164c2a9851309a6124c229841307a60e4c1a9831305a60a4c129821303a6064c0a9811301a6024c0298012ffa5fe4bfa97f12fda5fa4bf297e12fba5f64bea97d12f925f14be097bd2f725ed4bd897ad2f525e9)) else (if page < 75 then (if page < 74 then 0x4cda99b1335a66a4cd299a133326654cc8998d33126614cc0997d32f265d4cb8996d32d26594cb0995d32b26554ca8994d32926514ca09939326a64c4c96992532426474c8c991532226434c849905320263f4c7c98f531e263a4c7298e131ba6364c6a98d1319a6324c6298c1317a62e4c5a98b1315a62a else 0x4d5c9ab535626ab4d549aa535426a74d4c9a9535226a34d449a85350269f4d3c9a7534e269b4d349a6534c26974d2c9a5534a26934d249a45348268f4d1c9a35346268a4d129a21343a6864d0a9a11341a6824d029a0133fa67e4cfa99f133da67a4cf299e133ba6764cea99d1339a6724ce299c1337a66e) else (if page < 76 then 0x4dde9bb9376a6ec4dd69ba9374a6e84dce9b99372a6e44dc69b89370a6e04dbe9b7936ea6dc4db69b6936ca6d84dae9b5936aa6d44da69b49368a6d04d9e9b39366a6cb4d949b2536426c74d8c9b1536226c34d849b0536026bf4d7c9af535e26bb4d749ae535c26b74d6c9ad535a26b34d649ac535826af else 0x4e5e9cb9396a72c4e569ca9394a7284e4e9c99392a7244e469c89390a7204e3e9c7938ea71c4e369c6938ca7184e2e9c5938aa7144e269c49388a7104e1e9c39386a70c4e169c29384a7084e0e9c19382a7044e069c09380a7004dfe9bf937ea6fc4df69be937ca6f84dee9bd937aa6f44de69bc9378a6f0))) else (if page < 80 then (if page < 78 then 0x4ede9db93b6a76c4ed69da93b4a7684ece9d993b2a7644ec69d893b0a7604ebe9d793aea75c4eb69d693aca7584eae9d593aaa7544ea69d493a8a7504e9e9d393a6a74c4e969d293a4a7484e8e9d193a2a7444e869d093a0a7404e7e9cf939ea73c4e769ce939ca7384e6e9cd939aa7344e669cc9398a730 else (if page < 79 then 0x4f5e9eb93d6a7ac4f569ea93d4a7a84f4e9e993d2a7a44f469e893d0a7a04f3e9e793cea79c4f369e693cca7984f2e9e593caa7944f269e493c8a7904f1e9e393c6a78c4f169e293c4a7884f0e9e193c2a7844f069e093c0a7804efe9df93bea77c4ef69de93bca7784eee9dd93baa7744ee69dc93b8a770 else 0x4fe09fbd3f727ed4fd89fad3f527e94fd09f9d3f327e54fc69f893f0a7e04fbe9f793eea7dc4fb69f693eca7d84fae9f593eaa7d44fa69f493e8a7d04f9e9f393e6a7cc4f969f293e4a7c84f8e9f193e2a7c44f869f093e0a7c04f7e9ef93dea7bc4f769ee93dca7b84f6e9ed93daa7b44f669ec93d8a7b0)) else (if page < 82 then (if page < 81 then 0x5064a0c5418282e505aa0b1415a82a5052a0a1413a826504aa09141128215040a07d40f281d5038a06d40d28195030a05d40b28155028a04d40928115020a03d407280d5018a02d40528095010a01d40328055008a00d401280150009ffd3ff27fd4ff89fed3fd27f94ff09fdd3fb27f54fe89fcd3f927f1 else 0x50e4a1c5438286f50dca1b5436286b50d4a1a5434286750cca195432286350c4a185430285f50bca17542e285b50b4a16542c285750aca15542a285350a4a145428284f509ca135426284b5094a1254242847508ca11542228435084a105420283f507ca0f541e283b5074a0e541c2837506ca0d541a2833) else (if page < 83 then 0x5164a2c545828af515ca2b545628ab5154a2a545428a7514ca29545228a35144a285450289f513ca27544e289b5134a26544c2897512ca25544a28935124a245448288f511ca235446288b5114a2254442887510ca21544228835104a205440287f50fca1f543e287b50f4a1e543c287750eca1d543a2873 else 0x51e6a3c9478a8f051dea3b9476a8ec51d6a3a9474a8e851cea399472a8e451c6a389470a8e051bca37546e28db51b4a36546c28d751aca35546a28d351a4a34546828cf519ca33546628cb5194a32546428c7518ca31546228c35184a30546028bf517ca2f545e28bb5174a2e545c28b7516ca2d545a28b3))))) else (if page < 98 then (if page < 91 then (if page < 87 then (if page < 85 then 0x5282a50149fa93e527aa4f149da93a5272a4e149ba936526aa4d1499a9325262a4c1497a92e525aa4b1495a92a5252a4a1493a926524aa491491a9225242a48148fa91e523aa47148da91a5232a46148ba916522aa451489a9125220a439486a9095210a419481a90251fca3f547da8fa51f0a3dd47b28f4 else (if page < 86 then 0x5306a6094c0a98052fea5f94bea97b52f4a5e14bba97652eaa5d14b9a97252e2a5c14b7a96e52daa5b14b5a96a52d2a5a14b3a96652caa5914b1a96252c2a5814afa95e52baa5714ada95a52b2a5614aba95652aaa5514a9a95252a2a5414a7a94e529aa5314a5a94a5292a5214a3a946528aa5114a1a942 else 0x5386a7094e0a9c0537ea6f94dea9bc5376a6e94dca9b8536ea6d94daa9b45366a6c94d8a9b0535ea6b94d6a9ac5356a6a94d4a9a8534ea6994d2a9a45346a6894d0a9a0533ea6794cea99c5336a6694cca998532ea6594caa9945326a6494c8a990531ea6394c6a98c5316a6294c4a988530ea6194c2a984)) else (if page < 89 then (if page < 88 then 0x540aa811501aa025402a8014ffa9fd53f8a7ed4fd29f953f0a7dd4fb29f553e8a7cd4f929f153e0a7bd4f729ed53d8a7ad4f529e953d0a79d4f329e553c8a78d4f129e153c0a77d4ef29dd53b8a76d4ed29d953b0a75d4eb29d553a8a74d4e929d153a0a73d4e729cd5398a72d4e529c95390a7194e2a9c4 else 0x548ca9155222a435484a9055202a3f547ca8f551e2a3b5474a8e551c2a37546ca8d551a2a335464a8c55182a2f545ca8b55162a2b5454a8a55142a27544ca8955122a235444a8855102a1f543ca87550e2a1b5434a86550c2a17542ca85550a2a135424a8455082a0f541ca8355062a0b5414a821503aa06) else (if page < 90 then 0x550eaa19542aa845506aa09540aa8054fea9f953eaa7c54f6a9e953caa7854eea9d953aaa7454e6a9c9538aa7054dea9b9536aa6c54d6a9a9534aa6754cca9955322a6354c4a9855302a5f54bca97552e2a5b54b4a96552c2a5754aca95552a2a5354a4a9455282a4f549ca9355262a4b5494a9255242a47 else 0x5590ab1d5632ac55588ab0d5612ac15580aafd55f2abd5578aaed55d2ab95570aadd55b2ab55568aacd5592ab15560aabd5572aad5558aaad5552aa95550aa9d5532aa55548aa8d5512aa15540aa7d54f2a9c5536aa6954caa98552eaa5954aaa945526aa49548aa90551eaa39546aa8c5516aa29544aa88))) else (if page < 94 then (if page < 92 then 0x5612ac21583ab06560aac11581ab025602ac0157faafe55faabf157daafa55f2abe157baaf655eaabd1579aaf255e2abc1577aaee55daabb1575aae955d0ab9d5732ae555c8ab8d5712ae155c0ab7d56f2add55b8ab6d56d2ad955b0ab5d56b2ad555a8ab4d5692ad155a0ab3d5672acd5598ab2d5652ac9 else (if page < 93 then 0x5694ad255a42b47568cad155a22b435684ad055a02b3f567aacf159dab3a5672ace159bab36566aacd1599ab325662acc1597ab2e565aacb1595ab2a5652aca1593ab26564aac91591ab225642ac8158fab1e563aac7158dab1a5632ac6158bab16562aac51589ab125622ac41587ab0e561aac31585ab0a else 0x5714ae255c42b87570cae155c22b835704ae055c02b7f56fcadf55be2b7b56f4ade55bc2b7756ecadd55ba2b7356e4adc55b82b6f56dcadb55b62b6b56d4ada55b42b6756ccad955b22b6356c4ad855b02b5f56bcad755ae2b5b56b4ad655ac2b5756acad555aa2b5356a4ad455a82b4f569cad355a62b4b)) else (if page < 96 then (if page < 95 then 0x5796af295e4abc8578eaf195e2abc45786af095e0abc0577eaef95deabbc5776aee95dc2bb7576caed55da2bb35764aec55d82baf575caeb55d62bab5754aea55d42ba7574cae955d22ba35744ae855d02b9f573cae755ce2b9b5734ae655cc2b97572cae555ca2b935724ae455c82b8f571cae355c62b8b else 0x5818b02d6052c095810b01d6032c055808b00d6012c015800affd5ff2bfd57f8afed5fd2bf957f0afdd5fb2bf557e8afcd5f92bf157e0afbd5f72bed57d8afad5f52be957d0af9d5f32be557c8af8d5f12be157c0af7d5ef2bdd57b8af6d5ed2bd957b0af5d5eb2bd557a8af4d5e92bd157a0af3d5e72bcd) else (if page < 97 then 0x589cb1356262c4b5894b1256242c47588cb1156222c435884b1056202c3f587cb0f561e2c3b5872b0e161bac36586ab0d1619ac325862b0c1617ac2e585ab0b1615ac2a5852b0a1613ac26584ab091611ac225842b08160fac1e583ab07160dac195830b05d60b2c155828b04d6092c115820b03d6072c0d else 0x591cb2356462c8b5914b2256442c87590cb2156422c835904b2056402c7f58fcb1f563e2c7b58f4b1e563c2c7758ecb1d563a2c7358e4b1c56382c6f58dcb1b56362c6b58d4b1a56342c6758ccb1956322c6358c4b1856302c5f58bcb17562e2c5b58b4b16562c2c5758acb15562a2c5358a4b1456282c4f)))) else (if page < 105 then (if page < 101 then (if page < 99 then 0x599eb339666accc5996b329664acc8598eb319662acc45986b309660acc0597eb2f965eacbc5976b2e965cacb8596cb2d565a2cb35964b2c56582caf595cb2b56562cab5954b2a56542ca7594cb2956522ca35944b2856502c9f593cb27564e2c9b5934b26564c2c97592cb25564a2c935924b2456482c8f else (if page < 100 then 0x5a1eb439686ad0c5a16b429684ad085a0eb419682ad045a06b409680ad0059feb3f967eacfc59f6b3e967cacf859eeb3d967aacf459e6b3c9678acf059deb3b9676acec59d6b3a9674ace859ceb399672ace459c6b389670ace059beb37966eacdc59b6b36966cacd859aeb35966aacd459a6b349668acd0 else 0x5a9eb5396a6ad4c5a96b5296a4ad485a8eb5196a2ad445a86b5096a0ad405a7eb4f969ead3c5a76b4e969cad385a6eb4d969aad345a66b4c9698ad305a5eb4b9696ad2c5a56b4a9694ad285a4eb499692ad245a46b489690ad205a3eb47968ead1c5a36b46968cad185a2eb45968aad145a26b449688ad10)) else (if page < 103 then (if page < 102 then 0x5b1eb6396c6ad8c5b16b6296c4ad885b0eb6196c2ad845b06b6096c0ad805afeb5f96bead7c5af6b5e96bcad785aeeb5d96baad745ae6b5c96b8ad705adeb5b96b6ad6c5ad6b5a96b4ad685aceb5996b2ad645ac6b5896b0ad605abeb5796aead5c5ab6b5696acad585aaeb5596aaad545aa6b5496a8ad50 else 0x5b9eb7396e6adcc5b96b7296e4adc85b8eb7196e2adc45b86b7096e0adc05b7eb6f96deadbc5b76b6e96dcadb85b6eb6d96daadb45b66b6c96d8adb05b5eb6b96d6adac5b56b6a96d4ada85b4eb6996d2ada45b46b6896d0ada05b3eb6796cead9c5b36b6696ccad985b2eb6596caad945b26b6496c8ad90) else (if page < 104 then 0x5c26b849708ae105c1eb839706ae0c5c16b829704ae085c0eb819702ae045c06b809700ae005bfeb7f96feadfc5bf6b7e96fcadf85beeb7d96faadf45be4b7c56f82def5bdab7b16f5adea5bd2b7a16f3ade65bcab7916f1ade25bc2b7816efadde5bbab76d6ed2dd95bb0b75d6eb2dd55ba8b74d6e8add0 else 0x5caab951729ae525ca2b93d7272e4d5c98b92d7252e495c90b91d7232e455c88b90d7212e415c80b8fd71f2e3d5c78b8ed71d2e395c70b8dd71b2e355c68b8cd7192e315c60b8bd7172e2d5c58b8ad7152e295c50b89d7132e255c48b88d7112e215c40b87d70f2e1d5c36b86970cae185c2eb85970aae14))) else (if page < 108 then (if page < 106 then 0x5d2cba5574a2e935d24ba457482e8f5d1cba357462e8b5d14ba257442e875d0cba157422e835d04ba057402e7f5cfcb9f573e2e7b5cf4b9e573c2e775ceab9d1739ae725ce2b9c1737ae6e5cdab9b1735ae6a5cd2b9a1733ae665ccab991731ae625cc2b98172fae5e5cbab97172dae5a5cb2b96172bae56 else (if page < 107 then 0x5db2bb6176baed65daabb51769aed25da2bb41767aece5d9abb2d7652ec95d90bb1d7632ec55d88bb0d7612ec15d80bafd75f2ebd5d78baed75d2eb95d70badd75b2eb55d66bac9758aeb05d5ebab57562eab5d54baa57542ea75d4cba957522ea35d44ba857502e9f5d3cba7574e2e9b5d34ba6574c2e97 else 0x780aee5ddd4388e7784ef61debb9067096e659c81afa26d46ee11b84bab96d20e2b5b06ba045e12bc21783af055e08bc0d780af005dfebbf577e2efb5df4bbe577c2ef75decbbd577a2ef35de4bbc57782eef5ddcbbb57762eeb5dd2bba1773aee65dcabb91771aee25dc2bb8176faede5dbabb7176daeda)) else (if page < 110 then (if page < 109 then 0x65f2e50dcf8b9396e74d329dc13ac26e2ee95d811b617650ade81d803b136f94eda9a99b8777604d83dc86afcd72b0d205863b096704ad4c19bf3ad873d6ca59c73378b760ae2c97be39bb7512d419defb1ed6954dcc5aa93ba46958be11ab2affa5f56bef5c9138e76d32e8c5c1db62975dcebc5a453a3e else 0x6714d5c9da6b5c164d4db65ddcb37077e6e45d83634ae7568e9c9a70b719734ecdfdca3b034699ae8e5acc36c862a8d53dcca3ad66a2ac521c7cb16d6a1cc6319b7365d7762ca21d943b0b5fe0dbf5937b2b06356dd9d86db8ec76dadffda9fb86b6ce0cd3dcc4319d640cebfdc1e39fa74ace1f594bb839) else (if page < 111 then 0x6e22c65d97836c966a8d309b24b8d05f24c9f9806b7a46460d39d9133376603ae4a1c3d38be6fe8df19b4e322960c0cbfd828b4db5fe8c529dbfb9fd6022eecd975b6367716cc29a45b6df74ecefc589439cf65a8c3158c739ff6b3ceb257f531e56b38ebd9cc23083658aea89b0b39f56e26d515dc43293 else 0x6a0ad3959ca3b866194eded7f7b12e6918d66da3931686532d2c586734115ff8d979c5bb6e56998e5a1c2432636cf4d8a1c47b74d)))))))
  (v >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := outDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet) i)
noncomputable def outRhs (i : Nat) : Nat :=
  let r := outRef i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r)
  else if r<12145 then prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet) (r-5054)) else get4 s27 (r-12145)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg1 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg2 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg3 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg4 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg5 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg6 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg7 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg8 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg9 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg10 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg11 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg12 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg13 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg14 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg15 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg16 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg17 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg18 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg19 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg20 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg21 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg22 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg23 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg24 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg25 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg26 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg27 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg28 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg29 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg30 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg31 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg32 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg33 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg34 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg35 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg36 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg37 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg38 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg39 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg40 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg41 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg42 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg43 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg44 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg45 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg46 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg47 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg48 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg49 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg50 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg51 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg52 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg53 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg54 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg55 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg56 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg57 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg58 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg59 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg60 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg61 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg62 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg63 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg65 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg66 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg67 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg68 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg69 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg70 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg71 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg72 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg73 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg74 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg75 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg76 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg77 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg78 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg79 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg80 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg81 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg82 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg83 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg84 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg85 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg86 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg87 : ∀ i : Fin 64, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg88 : ∀ i : Fin 64, wantedMask (5632+i.val)=outRhs (5632+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg89 : ∀ i : Fin 64, wantedMask (5696+i.val)=outRhs (5696+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg90 : ∀ i : Fin 64, wantedMask (5760+i.val)=outRhs (5760+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg91 : ∀ i : Fin 64, wantedMask (5824+i.val)=outRhs (5824+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg92 : ∀ i : Fin 64, wantedMask (5888+i.val)=outRhs (5888+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg93 : ∀ i : Fin 64, wantedMask (5952+i.val)=outRhs (5952+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg94 : ∀ i : Fin 64, wantedMask (6016+i.val)=outRhs (6016+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg95 : ∀ i : Fin 64, wantedMask (6080+i.val)=outRhs (6080+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg96 : ∀ i : Fin 64, wantedMask (6144+i.val)=outRhs (6144+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg97 : ∀ i : Fin 64, wantedMask (6208+i.val)=outRhs (6208+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg98 : ∀ i : Fin 64, wantedMask (6272+i.val)=outRhs (6272+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg99 : ∀ i : Fin 64, wantedMask (6336+i.val)=outRhs (6336+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg100 : ∀ i : Fin 64, wantedMask (6400+i.val)=outRhs (6400+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg101 : ∀ i : Fin 64, wantedMask (6464+i.val)=outRhs (6464+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg102 : ∀ i : Fin 64, wantedMask (6528+i.val)=outRhs (6528+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg103 : ∀ i : Fin 64, wantedMask (6592+i.val)=outRhs (6592+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg104 : ∀ i : Fin 64, wantedMask (6656+i.val)=outRhs (6656+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg105 : ∀ i : Fin 64, wantedMask (6720+i.val)=outRhs (6720+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg106 : ∀ i : Fin 64, wantedMask (6784+i.val)=outRhs (6784+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg107 : ∀ i : Fin 64, wantedMask (6848+i.val)=outRhs (6848+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg108 : ∀ i : Fin 64, wantedMask (6912+i.val)=outRhs (6912+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg109 : ∀ i : Fin 64, wantedMask (6976+i.val)=outRhs (6976+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg110 : ∀ i : Fin 64, wantedMask (7040+i.val)=outRhs (7040+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg111 : ∀ i : Fin 28, wantedMask (7104+i.val)=outRhs (7104+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outEq (i : Nat) (hi : i<7132) : wantedMask i=outRhs i := by
  by_cases he0_56 : i<3584
  · by_cases he0_28 : i<1792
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
              · have h := outPg55 ⟨i-3520,by omega⟩
                rw [show 3520+(i-3520)=i by omega] at h
                exact h
  · by_cases he56_84 : i<5376
    · by_cases he56_70 : i<4480
      · by_cases he56_63 : i<4032
        · by_cases he56_59 : i<3776
          · by_cases he56_57 : i<3648
            · have h := outPg56 ⟨i-3584,by omega⟩
              rw [show 3584+(i-3584)=i by omega] at h
              exact h
            · by_cases he57_58 : i<3712
              · have h := outPg57 ⟨i-3648,by omega⟩
                rw [show 3648+(i-3648)=i by omega] at h
                exact h
              · have h := outPg58 ⟨i-3712,by omega⟩
                rw [show 3712+(i-3712)=i by omega] at h
                exact h
          · by_cases he59_61 : i<3904
            · by_cases he59_60 : i<3840
              · have h := outPg59 ⟨i-3776,by omega⟩
                rw [show 3776+(i-3776)=i by omega] at h
                exact h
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
        · by_cases he63_66 : i<4224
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
              · have h := outPg69 ⟨i-4416,by omega⟩
                rw [show 4416+(i-4416)=i by omega] at h
                exact h
      · by_cases he70_77 : i<4928
        · by_cases he70_73 : i<4672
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
              · have h := outPg76 ⟨i-4864,by omega⟩
                rw [show 4864+(i-4864)=i by omega] at h
                exact h
        · by_cases he77_80 : i<5120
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
          · by_cases he80_82 : i<5248
            · by_cases he80_81 : i<5184
              · have h := outPg80 ⟨i-5120,by omega⟩
                rw [show 5120+(i-5120)=i by omega] at h
                exact h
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
    · by_cases he84_98 : i<6272
      · by_cases he84_91 : i<5824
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
          · by_cases he87_89 : i<5696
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
              · have h := outPg90 ⟨i-5760,by omega⟩
                rw [show 5760+(i-5760)=i by omega] at h
                exact h
        · by_cases he91_94 : i<6016
          · by_cases he91_92 : i<5888
            · have h := outPg91 ⟨i-5824,by omega⟩
              rw [show 5824+(i-5824)=i by omega] at h
              exact h
            · by_cases he92_93 : i<5952
              · have h := outPg92 ⟨i-5888,by omega⟩
                rw [show 5888+(i-5888)=i by omega] at h
                exact h
              · have h := outPg93 ⟨i-5952,by omega⟩
                rw [show 5952+(i-5952)=i by omega] at h
                exact h
          · by_cases he94_96 : i<6144
            · by_cases he94_95 : i<6080
              · have h := outPg94 ⟨i-6016,by omega⟩
                rw [show 6016+(i-6016)=i by omega] at h
                exact h
              · have h := outPg95 ⟨i-6080,by omega⟩
                rw [show 6080+(i-6080)=i by omega] at h
                exact h
            · by_cases he96_97 : i<6208
              · have h := outPg96 ⟨i-6144,by omega⟩
                rw [show 6144+(i-6144)=i by omega] at h
                exact h
              · have h := outPg97 ⟨i-6208,by omega⟩
                rw [show 6208+(i-6208)=i by omega] at h
                exact h
      · by_cases he98_105 : i<6720
        · by_cases he98_101 : i<6464
          · by_cases he98_99 : i<6336
            · have h := outPg98 ⟨i-6272,by omega⟩
              rw [show 6272+(i-6272)=i by omega] at h
              exact h
            · by_cases he99_100 : i<6400
              · have h := outPg99 ⟨i-6336,by omega⟩
                rw [show 6336+(i-6336)=i by omega] at h
                exact h
              · have h := outPg100 ⟨i-6400,by omega⟩
                rw [show 6400+(i-6400)=i by omega] at h
                exact h
          · by_cases he101_103 : i<6592
            · by_cases he101_102 : i<6528
              · have h := outPg101 ⟨i-6464,by omega⟩
                rw [show 6464+(i-6464)=i by omega] at h
                exact h
              · have h := outPg102 ⟨i-6528,by omega⟩
                rw [show 6528+(i-6528)=i by omega] at h
                exact h
            · by_cases he103_104 : i<6656
              · have h := outPg103 ⟨i-6592,by omega⟩
                rw [show 6592+(i-6592)=i by omega] at h
                exact h
              · have h := outPg104 ⟨i-6656,by omega⟩
                rw [show 6656+(i-6656)=i by omega] at h
                exact h
        · by_cases he105_108 : i<6912
          · by_cases he105_106 : i<6784
            · have h := outPg105 ⟨i-6720,by omega⟩
              rw [show 6720+(i-6720)=i by omega] at h
              exact h
            · by_cases he106_107 : i<6848
              · have h := outPg106 ⟨i-6784,by omega⟩
                rw [show 6784+(i-6784)=i by omega] at h
                exact h
              · have h := outPg107 ⟨i-6848,by omega⟩
                rw [show 6848+(i-6848)=i by omega] at h
                exact h
          · by_cases he108_110 : i<7040
            · by_cases he108_109 : i<6976
              · have h := outPg108 ⟨i-6912,by omega⟩
                rw [show 6912+(i-6912)=i by omega] at h
                exact h
              · have h := outPg109 ⟨i-6976,by omega⟩
                rw [show 6976+(i-6976)=i by omega] at h
                exact h
            · by_cases he110_111 : i<7104
              · have h := outPg110 ⟨i-7040,by omega⟩
                rw [show 7040+(i-7040)=i by omega] at h
                exact h
              · have h := outPg111 ⟨i-7104,by omega⟩
                rw [show 7104+(i-7104)=i by omega] at h
                exact h

end CollectiveLeaf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  unfold OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1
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
