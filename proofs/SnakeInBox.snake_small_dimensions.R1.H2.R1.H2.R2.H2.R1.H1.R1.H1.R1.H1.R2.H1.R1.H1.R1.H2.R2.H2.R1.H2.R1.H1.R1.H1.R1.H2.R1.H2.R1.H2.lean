import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
def prevDec (w : Nat) : Nat := (List.range 43).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
def refAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 21 then (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x3140c402fc0b602d40b202bc0ae02b40ab029c0a2026809502500930248091024008a0224088021c06f01b00630184060017805d017005a015c056013004b01280490120047011804501100430108041010003f00f803d00f003b00b802c00ac028009001b006801900600160050013 else 0x57c15e055c151053c14e05341460514144050413c04ec13604cc13204c012f04b812d04b012704981250490123048812004741190454110043410c042c10a0424108041c103040810104000fd03ec0f903d40e803980e303700db03680d8035c0d603540d403480d1033c0ce03340c8) else (if page < 3 then 0x7f41fc07e41f707d81f307c41ef07b81ed07b01eb07a81e807941e307881e107801d807481ca07241c8071c1c607081c107001bf06f81af06981a5068c19e06681990660197065819506501930648191063818d062c1890618184060c182060417d05e017205b816c05ac1660590161 else (if page < 4 then 0xa9c2a60a942a40a882a10a8029f0a7829d0a602970a582950a502930a202820a0027109c026f09b826d09b0268099c26609902630988261098025f096c25a096425809542530948250093c24e0924248090424008e423808d423308c823008b8218084420e083420b082420208001ff else 0xd0033d0cd83350ccc3310cc032f0cb83280c9c3250c903160c503130c183050c103030c083010c002fe0bf42fc0bec2fa0be42e20b842df0b702d70b582d40b4c2d10b402cf0b342cc0b2c2ca0b242c70b182c50af82bb0ad82b50ad02b30ac82b10ac02ae0ab42ac0aac2aa0aa42a8))) else (if page < 7 then (if page < 6 then 0x105840c102c40a10244080ff03fb0fe83f90fe03f70fd83f50fd03f10fc03df0f783db0f683d80f5c3d60f483d00f3c3ce0f343cc0f2c3c40f0c3c20f043c00ef03b90ee03b50ed039e0e643960e2c38a0e243880e1c3860dd43720db436a0d983630d883600d7c35e0d443500d3c34d else 0x13184c313044c012f84bd12ec4b812dc4b512d04b312c84b012bc4ab1250492124048f1238488121c484120c47e11f047b11e847911e047511d047211a8464118045e116c4581158454113444c112c44a112444811144431108441110043e10e843910e043410cc43010bc42d10b042b) else (if page < 8 then 0x15dc57615b456c15ac56a159c5651590561158055f157855d153c54e1534546150053f14f853d14f053b14e853914e0537148851f14685191450511143c50e143450c142c50a1424508141c506141450313b84ed13b04eb13a84e913a04e713984e4138c4e213604d413444cc132c4c9 else (if page < 9 then 0x183460c180460017fc5fe17f45fc17ec5fa17e45f817d45f417cc5f217b45ec17a85e917905e317545d317445cf17245c817145c217045bb16d85b416cc5b216c45ae16b45ac16ac5aa16a45a8168459f167859816585951644590163c58b162458616145841608581160057f15f8578 else 0x1ad86b21ac46ac1aa86a81a9c6a41a746981a586951a506931a486911a386891a186841a0c67c19d467419c866f199c664198865e197065b1964658195c6561954654194c652194464d192c64a192464818ec63318c863118c062f18b862b18a4628189c62618946241884618185c60e)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x1d107431d087401cf873d1ce07341cc872e1ca47271c987241c8c7211c8071e1c7471b1c687181c587151c507131c487111c3070b1c247081c1c7061c0c7001bd46f11bc06ef1bb86ed1ba46e81b9c6e61b946e41b8c6d71b486cc1b146c31b006bf1af86bd1af06bb1ae86b91ae06b7 else 0x1f587d51f507d31f487d11f407cf1f307cb1f287c91f1c7c61f147c41f0c7be1ef47bc1eec7ba1ee47ad1eb07a81e9c7a61e787971e587951e507901e3c78e1e3078a1e247881e107821e0077f1de47781ddc7731da87691d9c7621d8475f1d7875a1d607561d5074f1d3874b1d1c746) else (if page < 13 then 0x22208862214884220c882220487421c887121c086f2180857214084f211883520d082b20a8828209c8262094824208c8222084820207c81e207481c206881720588142048811204080d20107fd1ff07f91fe07f71fd87f51fc87f11fc07ee1fb47eb1fa87e51f8c7e21f847dc1f607d7 else (if page < 14 then 0x25689592560957255895525509532548951254094f253894d24f893d24f093824bc92e24b492c24ac92a24748fb23e88f923d88f123c08ef23b88e423888e023788db235c8d623548d0233c8ce23348cc232c8bb22e48ad22b08ab22a88a922a089922608972254892224488f2230889 else 0x2834a0c2828a092820a0728189ed27909e327889e127809df27789dd27709db275c9d527509cf27389be26f09b926e09b726d89b226c09ad26a89a5268099e267099b2668998265899525f097b25dc97625d497325c897125c096f25b896d25b096b25a89692598965258895e257495c))) else (if page < 18 then (if page < 16 then 0x29fca7e29f4a7c29e4a7829dca7629d4a7429cca7229c4a7029bca6e29b4a6c29aca6a29a4a68299ca662990a632988a612980a5f2978a5c296ca5a2964a582948a51293ca4e2930a4128fca3b28e4a3828d8a3328c8a3128c0a2f28b8a2c28aca2928a0a272888a122844a10283ca0e else (if page < 17 then 0x34c4d2c3458d063404cff33e8cf833c0cc8330cc973254c8b3224c85320cc7b31dcc6f31acc5d30fcc3b30b0c28305cc133004be72f8cbcd2f24bb32e74b7b2ddcb592d54b392cdcb2d2c98b1c2c44b002be4aea2b3cac62ac4a8f2a38a8d2a30a8b2a28a892a20a872a18a852a10a80 else 0x3ea0fa63e78f863decf743da8f5f3d34f463d00f3e3ce4f373cbcf263c5cf103c24f043c08efd3becef33b38ecc3b28ebf3af4ebb3adceb03aacea43a7ce9139d0e6f3980e5b3928e4538cce193850dfd37e0de33760dd136f8dae36a4d9a35f0d7635c0d6e35a4d67357cd553514d40)) else (if page < 19 then 0x44cd126446510c43fd0f443a10de43450c843050bc42d90b042b50a942990a542850a0425908c4229088420507f41e507841dd07541d106d41ad06541910634185060416504a4125048411d046411503e40dd00d402d0074004fff3fe8ff83fc0fe53f80fdb3f64fd43f48fca3ebcfad else (if page < 20 then 0x4fed3f94fe13f74fd53f44fcd3f24fc53f04fbd3ed4fb13824dfd3734d993584d2933d4cc132e4c893204c6530e4c252ff4be12e74b5d2cb4b112b94ac92a74a892964a3528349c9261494124248e5221484520047c11e1474d1c746e91af469d199462d17e45d516c457d1584535140 else 0x5195464518d4625185460517d45c51654575159454514944e513544c512d44050fd43e50f543c50ed43950e143650cd42e50b542c50ad428509d4265095424508d421507d41c5069418505d4165055414504d40e503540c502d40a5025408501d4065015404500d40250054004ff53fc))))) else (if page < 31 then (if page < 26 then (if page < 23 then (if page < 22 then 0x53414cf532d4ca53214c352e14b452cd4ae52b54ac52ad4aa52a54a8529d4a652954a4528d4a252854a0527949c5269499525d49552514935249491524148f523948d523148b522948952214875215483520547e51ed47a51e547851dd47651d547451cd46c51ad46a51a5468519d466 else 0x54a55275495524548d521548151e547551c546d51a5461517545951554515135449511544150d543150b54295095421507541950254054fa53e14f653d14f353c94f153c14ef53b54ec53a54e753994e453894e153814df53794dd53714db53694d953614d753594d553514d353494d1) else (if page < 24 then 0x5991660597d65b5969659596164a58fd63b58d963458bd62a589561b584560557dd5ef57a15e557895d957515c957015bf56ed5b456c55ae56a959f5669598563d585560157f55f557255a9568559d566558d562558155e557555b555d54f5539546550153f54f153b54e953954dd532 else (if page < 25 then 0x5d2d7465d157445d0573e5cf573c5ce97365cc972e5cb57285c4d70a5c197045c0d7025bf96f75bd56f45bad6e85b956e45b716d95b4d6c15afd6bb5ae96b85ad96b45ac56b05aad6a95a916a05a7d69d5a696995a5168f5a3568c5a2d68a5a1167f59dd67559d167359bd66c59a9667 else 0x60118035ff97fd5fe97f05fb97ec5fad7ea5fa17e65f917e15f7d7de5f757dc5f657d15f157c25f017bf5ef17bb5edd7b25ea57a05e7d79a5e657965e517925e4578f5e3978c5e2d78a5e197855df97795de17745dc57705db976a5da57675d997635d8575e5d6d7575d557545d4d74f))) else (if page < 28 then (if page < 27 then 0x648d91e6465915644590f642990564118fb63e98f463cd8f163bd8e663858d763418cc63258c762ed8b662d18b362bd8aa629d8a662858a06265897624988c6221884620d88161fd87a61b9868618d8606171852613184a611d83f60f983960b1829609182060698186059815603d806 else 0x681da0268019fb67e59f767cd9f2679d9e567919e1674d9d267099bb66e99b766d19aa669d9a4667999a664598f6639989661d985660d97e65ed97965d597065b196b65a5968659d966658995f657995b656595665519496521945650d94064f593c64e993664d592f64ad92a64a5925) else (if page < 29 then 0x6c3db0d6c25b066c01afc6be5af66bd1aed6ba9ae96ba1ae76b91ae16b7dadd6b71ad66b55ad46b4dad26b45acf6b2dac56b05abf6af9aba6ac5aa26a7da9e6a71a9b6a61a976a55a8a69f1a7b697da5c6959a526945a496911a4268f9a3c68eda3a68b1a266895a1d6861a15683da09 else (if page < 30 then 0x6f15bb96ee1bb66ed5bb16ec1ba96e9dba16e6db9a6e65b926e29b896e1db806dfdb7e6df5b7a6dd9b756dd1b726dc1b6f6db5b6c6da5b686d9db666d8db616d7db5e6d75b5b6d69b576d59b526d39b4c6d2db4a6d25b436d09b3f6ce5b316cb9b296c99b246c8db216c75b186c5db15 else 0x724dc927245c8e7235c8c7221c7771d9c7271bdc6d71b1c6b719dc65718dc5e7175c5a715dc547139c487111c437109c4170f5c3a70e1c3570cdc3270bdc28709dc26708dc227081c1d702dc066ff1bfb6fe5bf86fd5bf46fcdbf26fb9be76f89be16f75bdc6f6dbd66f51bcb6f25bc8)))) else (if page < 36 then (if page < 33 then (if page < 32 then 0x7635d8275fdd7e75d5d7375c5d7075b1d6b758dd627561d4e7535d4c752dd44750dd4174f5d3a74e1d337495d177459d15744dd117421d077415ceb73a1ce47369cd87355cd0733dcc87315cc37309cbf72f5cbb72e9cb972ddcb472c9cab729dca67295c9d726dc9a7265c987259c94 else 0x79a5e687991e5c796de557951e537945e4d7931e4978f1e3978c9e2f78a5e24788de217879e147829e067811e0177f1df977e1df777d9df477c9ded77a1de27785dd97761dd5772ddc97721dc57701dbf76e9db876d9db576d1dae76b5da6767dd9e766dd9a7665d94764dd927645d8e) else (if page < 34 then 0x7c3df0c7c29f047c01efd7be9ef67bd1ef27bc5eef7bb9eed7ba5ee87b9dee67b95ee47b8dee27b71edb7b69ed97b61ed67b51ed37b41ece7b2deca7b25ec67b11ec37b05ebe7ad1ead7a9dea27a85e987a5de967a4de8d7a25e857a0de827a05e8079f5e7579cde7179c1e6d79b1e6b else (if page < 35 then 0x7e79f9a7e65f987e59f947e29f887e11f7c7de9f797de1f767dd5f747dcdf6f7db5f6c7dadf677d91f617d81f567d55f547d4df527d45f507d3df4e7d31f487d1df447cfdf3a7ce5f377cd9f357cd1f327cbdf2a7ca1f267c85f1f7c79f1d7c71f1a7c65f187c59f157c4df127c45f10 else 0x805a0148046010803e00e802e00a80260068015ffc7fedffa7fe5ff87fddff67fd5ff37fc1fee7fb5fec7fadfe67f95fe37f81fde7f75fdb7f61fd77f59fd47f4dfd27f45fcd7f31fca7f25fc67f11fc27ef5fbb7ee9fb87eddfb67ed5fb47ecdfb27ec1fac7eadfa87e9dfa47e85fa0))) else (if page < 39 then (if page < 37 then 0x8216082820607e81f207b81e607881de07581c606f81ba06d81ae06a81a6068819e0668192063818a061817e05e817605b816a0598162057815a052814204d813204a8126048811e043810a04080fa03d80f203a80de03280ae02a80a6028809e025808e022808201f807201a8066018 else (if page < 38 then 0x84020ff83fa0fc83ea0f983de0f583d20f083be0ee83a60e4838e0e283860df837a0d8835e0d5834e0d283420cf833a0cd832e0c9831e0c383060c082fe0be82f60bc82e60b882de0b682d60b482c20af82ba0ac82960a2828209e827609b826a098825a0958252093824a08c822e08a else 0x86a61a5868e19e865a194864a18a861a184860617f85fa17d85ee17985d617485c216c859a165858a160857e15d8566155854e14c852e14a8526146851614084fa13c84ee13984e213484ce12d84a61268492121847e11d8472119845a1158452113844a10e843610c842a107841a103)) else (if page < 40 then 0x89622568936247891a245890e23d88f223a88de23488ba22d88b222a88a6224888e220887a21c886e21a8866218885e2168856214884e20e8836208881620488021f787da1f587d21f187c21ef878e1e2877e1dc876e1d8875e1d687521cb87221c086f21b986e21b786da1b486c61b0 else (if page < 41 then 0x8c3e30e8c223048c062fd8bf22fb8bea2f78bda2f58bd22ed8b9a2e18b7a2dd8b5a2d58b4e2d28b262c88b1e2c08aee2ba8ae62b88ace2b28ab62a88a922a18a7e29d8a7229b8a6a2998a622958a522918a4228e8a1a28589fe27c89de27689d627489c226f89b626b89aa268899e263 else 0x23bc8eba3838dee3608d5e3568d563548d4e3528d463508d3e34e8d3634c8d2e34a8d263488d1e3468d163448d0e3428d063408cfe33e8cf633c8cee33a8ce63388cde3368cd63338cca3318cbe32e8cb632c8cae32a8ca63288c62310))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def rhs (i : Nat) : Nat :=
  let r := refAt i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r) else prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet) (r-5054))

noncomputable def seedValue (i : Nat) : Nat := rhs (if i<2677 then i else 0)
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
theorem inPg0 : ∀ i : Fin 64, refAt (0+i.val)<9149 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg1 : ∀ i : Fin 64, refAt (64+i.val)<9149 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg2 : ∀ i : Fin 64, refAt (128+i.val)<9149 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg3 : ∀ i : Fin 64, refAt (192+i.val)<9149 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg4 : ∀ i : Fin 64, refAt (256+i.val)<9149 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg5 : ∀ i : Fin 64, refAt (320+i.val)<9149 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg6 : ∀ i : Fin 64, refAt (384+i.val)<9149 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg7 : ∀ i : Fin 64, refAt (448+i.val)<9149 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg8 : ∀ i : Fin 64, refAt (512+i.val)<9149 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg9 : ∀ i : Fin 64, refAt (576+i.val)<9149 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg10 : ∀ i : Fin 64, refAt (640+i.val)<9149 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg11 : ∀ i : Fin 64, refAt (704+i.val)<9149 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg12 : ∀ i : Fin 64, refAt (768+i.val)<9149 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg13 : ∀ i : Fin 64, refAt (832+i.val)<9149 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg14 : ∀ i : Fin 64, refAt (896+i.val)<9149 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg15 : ∀ i : Fin 64, refAt (960+i.val)<9149 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg16 : ∀ i : Fin 64, refAt (1024+i.val)<9149 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg17 : ∀ i : Fin 64, refAt (1088+i.val)<9149 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg18 : ∀ i : Fin 64, refAt (1152+i.val)<9149 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg19 : ∀ i : Fin 64, refAt (1216+i.val)<9149 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg20 : ∀ i : Fin 64, refAt (1280+i.val)<9149 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg21 : ∀ i : Fin 64, refAt (1344+i.val)<9149 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg22 : ∀ i : Fin 64, refAt (1408+i.val)<9149 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg23 : ∀ i : Fin 64, refAt (1472+i.val)<9149 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg24 : ∀ i : Fin 64, refAt (1536+i.val)<9149 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg25 : ∀ i : Fin 64, refAt (1600+i.val)<9149 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg26 : ∀ i : Fin 64, refAt (1664+i.val)<9149 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg27 : ∀ i : Fin 64, refAt (1728+i.val)<9149 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg28 : ∀ i : Fin 64, refAt (1792+i.val)<9149 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg29 : ∀ i : Fin 64, refAt (1856+i.val)<9149 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg30 : ∀ i : Fin 64, refAt (1920+i.val)<9149 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg31 : ∀ i : Fin 64, refAt (1984+i.val)<9149 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg32 : ∀ i : Fin 64, refAt (2048+i.val)<9149 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg33 : ∀ i : Fin 64, refAt (2112+i.val)<9149 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg34 : ∀ i : Fin 64, refAt (2176+i.val)<9149 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg35 : ∀ i : Fin 64, refAt (2240+i.val)<9149 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg36 : ∀ i : Fin 64, refAt (2304+i.val)<9149 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg37 : ∀ i : Fin 64, refAt (2368+i.val)<9149 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg38 : ∀ i : Fin 64, refAt (2432+i.val)<9149 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg39 : ∀ i : Fin 64, refAt (2496+i.val)<9149 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg40 : ∀ i : Fin 64, refAt (2560+i.val)<9149 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg41 : ∀ i : Fin 53, refAt (2624+i.val)<9149 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inEq (i : Nat) (hi : i<2677) : refAt i<9149 := by
  by_cases he0_21 : i<1344
  · by_cases he0_10 : i<640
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
      · by_cases he5_7 : i<448
        · by_cases he5_6 : i<384
          · have h := inPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
          · have h := inPg6 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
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
    · by_cases he10_15 : i<960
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
          · by_cases he13_14 : i<896
            · have h := inPg13 ⟨i-832,by omega⟩
              rw [show 832+(i-832)=i by omega] at h
              exact h
            · have h := inPg14 ⟨i-896,by omega⟩
              rw [show 896+(i-896)=i by omega] at h
              exact h
      · by_cases he15_18 : i<1152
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
  · by_cases he21_31 : i<1984
    · by_cases he21_26 : i<1664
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
          · by_cases he29_30 : i<1920
            · have h := inPg29 ⟨i-1856,by omega⟩
              rw [show 1856+(i-1856)=i by omega] at h
              exact h
            · have h := inPg30 ⟨i-1920,by omega⟩
              rw [show 1920+(i-1920)=i by omega] at h
              exact h
    · by_cases he31_36 : i<2304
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
      · by_cases he36_39 : i<2496
        · by_cases he36_37 : i<2368
          · have h := inPg36 ⟨i-2304,by omega⟩
            rw [show 2304+(i-2304)=i by omega] at h
            exact h
          · by_cases he37_38 : i<2432
            · have h := inPg37 ⟨i-2368,by omega⟩
              rw [show 2368+(i-2368)=i by omega] at h
              exact h
            · have h := inPg38 ⟨i-2432,by omega⟩
              rw [show 2432+(i-2432)=i by omega] at h
              exact h
        · by_cases he39_40 : i<2560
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedOk (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 4095, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet) j))) (i : Nat) (iok : i<2677) : Sat f (rhs i) := by
  have e := inEq i iok
  unfold rhs
  split
  · exact hr _ (by assumption)
  · exact hi _ (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem seedInit (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 4095, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet) j))) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  split
  · exact seedOk f hr hi _ (by assumption)
  · exact seedOk f hr hi 0 (by decide)

def p0 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 202312237666478545 75791456304174750 193306729841791266 112241409318260234) (.w4 128144839798887694 126428949848723154 207387978593410550 55390954271353302)) (.seq (.w4 3307634122363354 154324740076012774 139543481355276938 124626918102338994) (.w4 69457191166873406 68752378397394854 280988569863130834 145737962233601034))) (.seq (.seq (.w4 203723727241156246 128144839796266034 62956334006077546 299007452175991734) (.w4 145452664526276358 333768069703204886 53552257149108318 298153728447677838)) (.seq (.w4 199219998938698922 147990075498239514 181907492459320654 27101854638380078) (.w4 215807223726262 298758210999495114 269869144180991333 44121505661658890)))) (.seq (.seq (.seq (.w4 160798664270618770 375144891434733858 95492638674323494 372183528619183934) (.w4 69174577977820462 371760173646686550 280988569867587574 145737962233595122)) (.seq (.w4 144332511463151254 109997825619201946 128152764114346338 32722343640410546) (.w4 342207972644292254 142500123710786546 151646956711253002 105458007584213398))) (.seq (.seq (.w4 148415388935596330 19916126509771051 8514873731908142 87609539725824326) (.w4 156574851839888222 12315735080763598 36662422838913006 370215939910995918)) (.seq (.w4 158120249692333566 90432321064610122 180923549707210654 46377669063283730) (.seq (.w4 121248814491045586 189507432785708950 69176141380126978 59180738860099910) (.w4 34973736199454738 29063736602329458 143772305848074246 157561693666877234)))))) (.seq (.seq (.seq (.seq (.w4 86347077106471978 75795351673311102 202312237666471862 109994054658232442) (.w4 193592649827847738 37933540000081254 55380324095558666 203440487091474766)) (.seq (.w4 180499739485869722 346390769344254994 20480064161646650 137293184430047910) (.w4 69455400153713970 69322174528685990 202314527166105506 152915810326486834))) (.seq (.seq (.w4 128152974505742718 369654720764120118 140532599437728370 314313488478573610) (.w4 223003654984765258 193165198658437326 106611415789276086 39759562531213846)) (.seq (.w4 15276698620989398 356493032227178 297882381267304454 144330741973590198) (.w4 316594527174725530 133493895249335346 242848504263247931 90713624310650238)))) (.seq (.seq (.seq (.w4 164174731963206614 55100215225557326 133493955378877098 99720272907702194) (.w4 361490232590276382 113368146596007714 125753148571721098 145740938752364586)) (.seq (.w4 352516297911112970 352765831063998901 109708271983992934 293368641277201446) (.w4 74103383783442006 181912865308612286 130678239107813366 371760186594889482))) (.seq (.seq (.w4 72130817009721138 68189398398339502 268740349350578642 73826500011298682) (.w4 139684270223462298 202312237666470006 140671567184200946 268779661356766878)) (.seq (.w4 268742943796695321 252554782472474614 203721961963985522 182897747650383878) (.seq (.w4 311663591030325602 7255546257936250 25685998238763102 220793676824622) (.w4 73827273035808782 155868217949095226 26256503091695942 68752580279993070))))))) (.seq (.seq (.seq (.seq (.seq (.w4 202312225008979958 46373167822479154 148412309524256282 180782816529682682) (.w4 86350650519262170 238207375369111658 189509270996324254 181907492358526622)) (.seq (.w4 369654720752981034 141942722974227927 350797782792868522 96901198980912566) (.w4 106616960666637682 160796890598542374 144054498042128170 293234028125028634))) (.seq (.seq (.w4 7389111313827414 166985032082851094 6553602550333450 189643879652458678) (.w4 4856867299071026 106190508874466038 137293553918348458 68189398395980386)) (.seq (.w4 68752365515249946 86908038447306358 44551990312896430 238204416142282758) (.w4 86944876382198794 86910108841611545 252554782472474614 203721961963985522)))) (.seq (.seq (.seq (.w4 57080477295808518 26672406358856062 288731158947759406 252562599401564622) (.w4 336972211218360586 376581691068714554 142500866817724137 346010719494017018)) (.seq (.w4 493051520287134 166282976855133882 266773473630819498 199354817658163894) (.w4 153760763361695262 184021251919777838 347027866747080694 91413076849658805))) (.seq (.seq (.w4 162204956970650578 7252333636682866 15420266189488554 492587795157226) (.w4 53552240149992962 181912092291048230 137160173856171654 95493622232976790)) (.seq (.w4 86350929629480870 372326641285009398 228918297629239614 300689932746298574) (.seq (.w4 140674389187566602 340912860676958642 495512871960766 279445667198863862) (.w4 121812370011660746 199219998631464950 280988569743201818 150242334887579874)))))) (.seq (.seq (.seq (.seq (.w4 145740938659303698 109990751828382986 87611810907393594 89720344565060014) (.w4 215755639557246 376413135250720662 121812370011529398 252561997944262646)) (.seq (.w4 203723770149932958 128144839798888126 149225124385982854 7252514082203622) (.w4 108157140223199150 151082091040155122 148831528222130190 186126803680960766))) (.seq (.seq (.w4 376403750493038026 150523251549607454 3738054196796886 181907608410070026) (.w4 85930825926251566 280955413574125958 154041697513574390 203724783861702102)) (.seq (.w4 85782121553268742 48774693614489502 44125654461256362 3733261013296898) (.seq (.w4 166989739626927650 346993829035577538 203721807435996170 268776040544013366) (.w4 340941313708722665 112663793255383234 293659492097787206 143767061773486582))))) (.seq (.seq (.seq (.w4 280988569686050710 199074592696631402 152915810287554774 252561624266903934) (.w4 204988599359183474 144332545823020298 268776036288498742 168539582670897333)) (.seq (.w4 46523006296729050 152071746136249890 371482216326828646 168539226270114231) (.w4 96344077340581858 95500515617738682 143771824878454694 371479385868014702))) (.seq (.seq (.w4 85931599227196622 141514901177567622 300697122453922222 140674389187566602) (.w4 280958690637588914 165870544252899318 166849109407371454 166885694004337674)) (.seq (.w4 375109673646366985 18335875840282170 1056753103998886 5981521784411126) (.seq (.w4 157845904369058550 18658143517348298 95492638583226558 297732259002646538) (.w4 143765442724176330 154502442 0 0))))))))
def a0 : List (Nat × Nat) := [(316,167635518890675600132462011642809759255381484819972127),(2122,11249829214858536880236053896353361687500488646404166438232078),(145,14081187075962924551256846661608417810223691589812534106636332331444756509),(2504,1286237877752803626549806522347766759468519725022893636748703252617884401904558228246755021111653443804014174616177319948),(2675,129968934506502255201624203),(2465,7040573314318323737541659968049161023257866798504434219007743612397289489),(2672,326710122495158625471341704802707050135616),(1185,594278926303858354386117673056),(2114,3033121874235261385229451528109661530129285126),(1121,129968934506502255201853582),(1178,975987394488065562005966229339039755732784540584165635091493339657026042886736939111470525079619664797681415070733615108)]
noncomputable def s1 := ReplayFast.carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s0,ReplayFast.get4 s0 0) p0).1 a0 = true := by
  simp only [s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : ReplayFast.Good4 f s0) : ReplayFast.Good4 f s1 := ReplayFast.splice4 h ok0

def p1 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 199219998592799337 280988569839932954 150242334887579874 144332511495393654) (.w4 165902022064415150 3027202481792777 199366139418579418 351669222978952202)) (.seq (.w4 297879975812726969 351637710783978242 276067009786483078 68894241191692338) (.w4 143774689575110574 238206774132025682 252562680790062750 46660024509207602))) (.seq (.seq (.w4 101825675306641163 149536710342813302 7815240741752762 14847859026100394) (.w4 15410821553137350 50033811348193294 5001861208539442 199219998938694878)) (.seq (.w4 188663209632927846 144332511601038570 181768017691353518 149572676419781934) (.w4 55380319804654221 341640981126517070 47501816523980818 143765442719975334)))) (.seq (.seq (.seq (.w4 148413756963624566 185990099325489534 203724783861698714 14004132923675690) (.w4 45814362460986158 80158879465013966 6408565799717926 3027202477467434)) (.seq (.w4 199366139198513298 46660028769442826 101863144531099786 211198580293801) (.w4 166994326664716434 371760186565921614 238205906621894646 46660028769441438))) (.seq (.seq (.w4 374400011904680074 46659083882399318 57078604704219894 185990107915293054) (.w4 288723771352353614 144331355970801818 165902022064415150 91273232704670345)) (.seq (.w4 159248821060177466 27383167591194514 15420038678643446 495495443325394) (.seq (.w4 53552716890314238 181912092244644534 184018653488029402 187398951855401354) (.w4 86210969766400618 166855770825492862 369654720764121094 376167583252945522)))))) (.seq (.seq (.seq (.seq (.w4 149816505960965817 151083220922081434 188518027024082198 199078720074487026) (.w4 148412275123888410 334787007883973682 360219077091856545 340378011624998302)) (.seq (.w4 85931598981307182 140670476439855534 45956547527249966 199082250397353382) (.w4 181907732927947034 150241862330031114 89302468853731522 111678596702085222))) (.seq (.seq (.w4 334744779758439470 244822123359961238 56515174693405394 46379013497488918) (.w4 181768541627684386 150945549866832946 300694450839425198 203723727241156290)) (.seq (.w4 123077036051994302 88597996342282742 238206383216594098 373132971101985802) (.w4 98312684357354234 104923008211816906 90997298450731234 163609643133374170)))) (.seq (.seq (.seq (.w4 252564845641541974 346288870207724146 199077869716050614 371482272149213798) (.w4 210871365570072566 72836291205599114 109997769897740678 346288870300916746)) (.seq (.w4 47076696428318994 199359795648340122 165724468115608738 133780699320127478) (.w4 219203631162133542 374300612646872686 47498921669494262 182195246716489618))) (.seq (.seq (.w4 165724467955307190 140674827210002706 371482263601355114 105177512057049078) (.w4 300829630767106586 142641527111094786 140254517288042702 324198603403764378)) (.seq (.w4 15412312183083242 492587731716502 278872778476431702 198234844903055514) (.seq (.w4 181908746511521314 143774681094236558 187398951777148650 145737962291792342) (.w4 123077036032068550 99012570480577014 238206383216594098 288550058428013578))))))) (.seq (.seq (.seq (.seq (.seq (.w4 150843110604089734 49048417221805421 298574588122300426 21895183056971458) (.w4 44402830232851498 102113858178613334 349103911959995954 344315938203701382)) (.seq (.w4 199354804910104858 181763890177971742 150945549866832946 203582564643180718) (.w4 268179040074140614 252564785320368754 81983854206028247 160515965543974886))) (.seq (.seq (.w4 141653108836341094 181631197134922990 165722779922011186 139271163157484170) (.w4 303371018568406222 86063583398791570 89724750976192406 68893085833824394)) (.seq (.w4 376129121804422562 369654720764122378 375562435245841010 218777450275842499) (.w4 47507863815792326 211125571748282 199078720209102522 5281944341251302)))) (.seq (.seq (.seq (.w4 144611696234168602 163476233089783542 333764002496979150 291402001347582578) (.w4 164739314214312734 150102705607479666 339672030659808854 288446505517912754)) (.seq (.w4 50569583962561546 334040443777910186 376411374106641730 218602049087804458) (.w4 286193992718156554 209352960499980574 12455639240871890 48353641614606710))) (.seq (.seq (.w4 160091824366485802 372327925313381834 141514162403872990 3316971313111466) (.w4 140674389123338510 291402005838630958 44126234196776474 164738025636569234)) (.seq (.w4 73819013902043746 114493015847536550 69457715105695638 181908342816049074) (.seq (.w4 376129740304880198 234785636341849098 265083906369590706 163466801342784986) (.w4 47509556135395346 293650442395788858 181626764793555402 93521476389249114)))))) (.seq (.seq (.seq (.seq (.w4 123366774511176346 5283829893367734 199363605461401686 164598044033618506) (.w4 150105334101643634 112664669750732347 144607835983904818 145735303718305806)) (.seq (.w4 265117600211210042 349240530480071805 46091546778207370 54818976469952194) (.w4 50040318467708074 141514901378892082 165019152666272098 199222807666037802))) (.seq (.seq (.w4 44129756254242086 68893253578460566 3035113806570934 164739314214316374) (.w4 157138428882391730 369651594016529418 57069865773082039 303371018802237926)) (.seq (.w4 85500543254466782 46373322518890894 165019736804102730 252562599401562118) (.seq (.w4 162457725657753866 247918377981247702 256501831392760226 18085495295508750) (.w4 633346615214126 199777266312348014 294639612137379914 36390796190221802))))) (.seq (.seq (.seq (.w4 160089200145924210 151930935637643182 72699320222288514 140671382436776342) (.w4 181768017609822578 109990665928642830 6237790518054466 27373486588369434)) (.seq (.w4 279161881608650762 160097377866155550 9932238759339466 46658753302954114) (.w4 86490086462791414 140671524410036306 164879003603767274 153619991673377842))) (.seq (.seq (.w4 86766862830733922 150102705410475942 140534089631733394 37938801336820979) (.w4 12745446647861798 293367300922212634 165019500654174390 202318023057151026)) (.seq (.w4 203862832700528298 153616456936004210 14680957542535750 211567979332734) (.seq (.w4 165300176860680134 263397642033762758 163470675412853902 296755136950244958) (.w4 309568614 0 0 0))))))))
def a1 : List (Nat × Nat) := [(2498,7040573314318323737541659968049159662294430919766072939599746634107584529),(725,2497963883819463424247994722786036507125997585),(2378,330766961714841504071427076786448971018556612590952477),(1071,594281949282499186467093217376),(2480,96272362517552147039125679669998954806155661511486258038421200907),(629,1563320571734692153434239799574611677686883394395190853663),(2099,2430993585768291905631009741479316328997429259),(2244,2843671721107461114966715045361441803835015199),(359,154166136243543096645024124150931947640025095342243851),(2672,72543150154258959930294336),(2364,190835578915125136770468007417233497447662943631638559),(2112,1434583461860706549723169679209289359256143711976556847129),(2361,64590674905241537400398080030846586555451357877957469528619014885881603950137552605193000145834998322986419195817511437258950073261446919699996006798755807059348984431553737228294)]
noncomputable def s2 := ReplayFast.carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s1,ReplayFast.get4 s1 0) p1).1 a1 = true := by
  simp only [s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : ReplayFast.Good4 f s1) : ReplayFast.Good4 f s2 := ReplayFast.splice4 h ok1

def p2 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 3307633812907237 165019500561109974 140530395912802886 143770201452122038) (.w4 165441554255778970 109994230675348982 128425064870120754 68752365575805554)) (.seq (.w4 123362634288402478 150102705411000246 252562599240603306 37936579892848906) (.w4 311668053494923378 221154325103258 199646265804001830 293373344122476030))) (.seq (.seq (.w4 94791334956048642 140669432531453970 181768017609822578 195277583771570446) (.w4 165438599175280882 109994230675348982 69033849125413218 68895186217406018)) (.seq (.w4 204005210766903202 202312254846864818 164600200140492970 160062783168517778) (.w4 310541590965855394 278881256971244546 269869182932291666 224695283705646462)))) (.seq (.seq (.seq (.w4 300689000507712754 375562435245841010 165019500617602722 153619991673508430) (.w4 123358506699132730 69176102691080118 203299882700310442 369654720834377386)) (.seq (.w4 163469846416106739 335874901618132074 25413362496512526 293367305223340466) (.w4 165019152761823506 68894236977075242 316593268768573346 252558218324415538))) (.seq (.seq (.w4 106616959541547014 39768198786945574 325144283418657378 201893426903583782) (.w4 178675606851752390 181912865397477970 144334001773547690 105316965015426154)) (.seq (.w4 361036985741675238 325179015728136306 318704395367030262 774526496998730) (.seq (.w4 144046453616869390 198234849373000874 297313555834806418 128006945622792546) (.w4 145740938604908550 165020930841579498 80997660949419054 114492044932747066)))))) (.seq (.seq (.seq (.seq (.w4 69457715105695638 69033849125406642 316593268770281078 157137986484638770) (.w4 165270070128613010 319548919107494946 133780768918799902 180215575909437962)) (.seq (.w4 335735366775809354 316594527159259182 252558218324415538 9922094027182070) (.w4 218917173888328571 185563042245320898 325496078785647658 319550555559765321))) (.seq (.seq (.w4 3307634074658118 181767502195790806 157137986500764454 158792524905520138) (.w4 141238906484365082 245244936993048646 324331854835159590 299561472825561542)) (.seq (.w4 198234793446547190 212899547783314 195418390003655670 258329610735130030) (.w4 161224454716856562 140674389123343602 204005210764683698 181908235407135090)))) (.seq (.seq (.seq (.w4 93524749122212910 68752365533597446 88455592406616566 150102705411000246) (.w4 252564901343860370 112248688196823306 285212403914052134 636258614977858)) (.seq (.w4 45116769618563490 248472046561984698 48774492683968678 3738053962565150) (.w4 151930604983489118 85782121472138742 109990266375441802 118862964648911274))) (.seq (.seq (.w4 118294044473232818 69175389729131758 69033840488417206 202312237665814450) (.w4 140674389078516066 204145948469301294 164879003603768998 164598035456266410)) (.seq (.w4 369658491654705422 64107994200188147 55107786935568162 269872038962728942) (.seq (.w4 122937814716189942 95773954686781366 238205906449009310 165020930841579566) (.w4 164598039750971562 53550629412214418 11788390295078570 105490880170363837))))))) (.seq (.seq (.seq (.seq (.seq (.w4 133633494427568990 40044804192930342 11763071612814442 318700263704302070) (.w4 216979614671514 185005078686138382 48344961534726142 283946771510136822)) (.seq (.w4 194151769794350282 287460900738243186 72274792866059778 181908347182321746) (.w4 151930914164249158 133774192414529170 95351742255929202 163469369520228998))) (.seq (.seq (.w4 161787636452229406 492802414413226 293648775939957402 165019500662825974) (.w4 198237524988334250 181908347108529662 324227345447325918 87609814734934433)) (.seq (.w4 36381042470617106 163473823608013922 141232846312505458 331939650673381830) (.w4 48349995250944666 109990266609274870 203862626542096310 150101567370106538)))) (.seq (.seq (.seq (.w4 199642172583121962 151928324314698422 375003976925419154 98167523015464218) (.w4 321093019954123274 15412311999844854 311663183147499726 212551638131714)) (.seq (.w4 323916291178038858 203862626528731014 181768009005995690 199642172583124970) (.w4 181908347182321746 303364451634582086 14466981150268426 162484679540411161))) (.seq (.seq (.w4 40044752595653158 139822915935470698 15420266290291554 195414017613960530) (.w4 53552240141342126 157141113338795486 287461867055813202 199782957315986946)) (.seq (.w4 143767980941578934 132928643191317147 126597118270181194 106615036537673122) (.seq (.w4 126635824445983246 126598256325370753 54818980740796966 68893854673871514) (.w4 14429979875022914 303370091074884070 147002619507050902 332778934624001782)))))) (.seq (.seq (.seq (.seq (.w4 238205906640245006 203869713138651038 164879003603768998 164598039751233706) (.w4 332820256670160530 39481854212644229 162481660116271958 141938058497694582)) (.seq (.w4 141655041812662922 297589601811370438 4574060742125018 293377299603325110) (.w4 294641356000264198 181627280121467250 95494871985886254 100559033585568710))) (.seq (.seq (.w4 69456967781386134 252558003624675250 30085994784690182 268324064102518409) (.w4 145738486331152098 137151596727572130 69457964214323110 133633601829537714)) (.seq (.w4 42715641599199774 27101048271339722 267444601719555622 67769260472866234) (.w4 269869182970040370 157839852796450530 201894084131230150 293374125626425430)))) (.seq (.seq (.seq (.w4 157139631493681198 46660024509469266 95493862712217682 87188972191813434) (.w4 118854924252155314 109990751702943662 194153564999455850 202312220486077622)) (.seq (.w4 85507282097082538 82545167668023518 204144758566888690 375569466109793938) (.w4 252562599273107358 195703592074979594 81990880620256426 87613340817628022))) (.seq (.seq (.w4 94931767667009090 90432570098647230 53555499992416270 186129651259736842) (.w4 198234797701014442 141514901086215626 157137780303927922 164598039735374418)) (.seq (.w4 86065610623356822 86206197790613934 82967603671278834 68752365546834586) (.seq (.w4 69315332673440554 192610714053709830 194153565150582082 202312220486077622) (.w4 376127167669014698 28023818 0 0))))))))
def a2 : List (Nat × Nat) := [(1280,103274274113065426084835301392308839969739246338686987),(2360,1489641966077926603747514378801593591579160279133172221602716608339979),(2361,8965444073171362418949749719908410),(2112,190835122073186232571753321128030450815497881929383967),(2312,103274274079630642006906453532894221457166960437592075),(1269,7710649007518916662185077731716772200978219625117847301373786330205288959802740023307),(2429,190835122073186232571753311224812367987359339023425565),(899,24709296253683516792166107109323026658559257529821796779516012),(2364,72543076173625132336087104),(2543,4315541324143848686435971297508710262420455482),(213,39881606794463133603400129866275291200)]
noncomputable def s3 := ReplayFast.carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s2,ReplayFast.get4 s2 0) p2).1 a2 = true := by
  simp only [s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : ReplayFast.Good4 f s2) : ReplayFast.Good4 f s3 := ReplayFast.splice4 h ok2

def p3 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 186091062371353429 279152814932690410 5986391995123230 293371746213109174) (.w4 316589794250793430 238202603558343142 181908239694761886 85507282054747182)) (.seq (.w4 332776422020547886 202315171218268514 376127167669014698 136129254005218314) (.w4 87612520424083082 158826578785536486 145737962329276586 109992310893383762))) (.seq (.seq (.w4 243550559490319835 303926688715048062 294644598595981862 15129338018071758) (.w4 6403755436343306 141514901177837018 203862699452342626 68895186039019174)) (.seq (.w4 68189398398338978 202312254846865050 143767719084494206 293367386822742610) (.w4 252558218354038442 203306582797783210 58478365639747035 294642906261423690)))) (.seq (.seq (.seq (.w4 919103725307398 105206321279860746 320670562644721866 5984682666823386) (.w4 350085316332429946 4574061030871526 195277652751753362 30054310944904618)) (.seq (.w4 106049827151749846 68752344037394326 375562280717850230 165019500617732074) (.w4 82548079745110186 85507282058023134 332776422020547886 164878990807736674))) (.seq (.seq (.w4 86107439583270546 117594076542346257 214417164948148114 95773954685994934) (.w4 71152930132789906 160091120047163938 304627107466645990 252557827461811402)) (.seq (.w4 150101567326459562 164878453745062958 181908347107086198 95465117672084038) (.seq (.w4 160095561250047910 252563574316666238 204005210764677166 147005849382228562) (.w4 181908347052299922 332672157359999002 6411430542901677 296051062945813634)))))) (.seq (.seq (.seq (.seq (.w4 68893914994381254 128433109413337154 203865521182805046 150101567326459558) (.w4 168537628634063278 332674442333459506 93522592961602793 214274928556576686)) (.seq (.w4 56646845708966042 304626489118363638 26679664717406834 324902643173630450) (.w4 198094068802459182 86069746756949506 86210969556550958 181772621791824254))) (.seq (.seq (.w4 164878548344181810 203301527630713426 375569466109793954 369654720764120990) (.w4 125753173516851826 113090897784541234 351780471402472406 204991859198338934)) (.seq (.w4 150243485961098934 91133727944676898 373309119525464515 372895359468507186) (.w4 162633646441440750 163607568857108438 300696946091426206 140530786767153586)))) (.seq (.seq (.seq (.w4 199078256124301686 143769548589569570 73819726999527218 69456649954330534) (.w4 203722099460343730 376167402876509194 105491163606883189 370637168582534102)) (.seq (.w4 370671945055280138 78749825377703557 235987830806222530 316170111259453733) (.w4 90431036911323286 152069804994009574 376121425123158358 375567164017017114))) (.seq (.seq (.w4 140532625047230146 98729721205687702 280993740721949642 252560692275515566) (.w4 203306582815211670 78464317451184579 7679150411290806 39899402232074122)) (.seq (.w4 204708893968902430 166423615483875226 165718553785341466 276068060980287122) (.seq (.w4 371760186565927266 238204416146480946 376167402922646538 277468281384014281) (.w4 40330965174388822 163618808782063650 13020255642396958 73816973717996246))))))) (.seq (.seq (.seq (.seq (.seq (.w4 138705747633963018 75930067621972398 68893846071609482 68335500500738318) (.w4 199362067650250658 280988569702307358 157278728269006414 238205906640245370)) (.seq (.w4 189509270996330930 203299706573624990 210449032874371338 113088149079003186) (.w4 163889477453938738 7539455580671926 138278922525282958 113086036038717490))) (.seq (.seq (.w4 69175956774265186 203302571423115590 68752365515246178 202312220486076846) (.w4 272866086515709598 162903872771789033 125753217444547626 210474131803668906)) (.seq (.w4 47498921649439358 218923324455198874 141382199537902918 355443202199850878) (.w4 204993328117254842 79307926313703094 76220695164947626 202312237666469890)))) (.seq (.seq (.seq (.w4 154037483803190374 181912156747934154 294633938369059586 181771556509516210) (.w4 203726089430438954 144337575275207282 298723803897823871 372327925635557714)) (.seq (.w4 181907492504142462 68752365515246178 143774831388464758 252560692275519282) (.w4 22489018189287430 102671461746547725 233276658365959210 152351279970720306))) (.seq (.seq (.w4 22448116886219094 300697130917105946 144332537232824002 77759813944807322) (.w4 371760186573261006 76215554246516530 203723688473855910 264200136480332810)) (.seq (.w4 113087397377150662 342629781371160442 139545534346635610 355443262437923302) (.seq (.w4 204568195074427578 114072139027518086 72130288853125038 202312237666471382) (.w4 47498921794670518 203300110330568858 203726089430438954 156828140109634162)))))) (.seq (.seq (.seq (.seq (.w4 140245214555219426 182898813757620994 253268511527862442 341640366803854946) (.w4 140535558668101974 371760186565921526 68752365516819098 158260841248790134)) (.seq (.w4 6827213442188582 293650219005445406 166844977639265818 181627933152579590) (.w4 203726089430444318 373352653201414770 102678453988953225 139965792385567786))) (.seq (.seq (.w4 349810228037095294 372325653361272694 644711113228738 152917356602787142) (.w4 300686329065836926 204568147890612658 181626017381814918 77759813944813854)) (.seq (.w4 371760186573261006 76215554246516530 202312237666469890 141522825508099742) (.w4 367398376750614691 145876466217980334 330811989897577210 247773929729762114)))) (.seq (.seq (.seq (.w4 335739940728537154 75088348577728038 139684906015332406 203301544855150946) (.w4 68893326444008490 10637167449278370 243270300057149586 58759119355845642)) (.seq (.w4 22491805278996270 120686457273392733 160516210357111806 297600098695451054) (.w4 46665835433630750 189503713464493390 68330788744402190 369792069431658386))) (.seq (.seq (.w4 371760186565926566 243270300140642658 6409760150983318 280986783084904454) (.w4 369654720705926814 103658259394564102 67486930792032458 279298650234753074)) (.seq (.w4 182893943428555962 349380834171624322 160515363980911774 96627021229787222) (.seq (.w4 204568195224375170 68893326443878034 293367618935130018 369654720653498014) (.w4 125757292347884654 266208255723900614 325423762 0))))))))
def a3 : List (Nat × Nat) := [(2308,190835578915125136770468007411792703993514321200283679),(2668,8855355978221697433664),(1676,8276223434596050216616964679417880),(2631,2832521350335843725334617707354905415994834975),(1938,525586741171174090145521133579425705481061778389712297401363927329384617201542766601106022412),(552,190087290076784490889484767372284419403106728819556383),(159,856074990320237723866736986703933386578231831814096574292912301670431),(2343,3738364395455782210993000095503413626873220245111645226399369060416958406037934554247426765742086),(2482,1375116494744513132359942757622467375782942641320177917695221790523416)]
noncomputable def s4 := ReplayFast.carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s3,ReplayFast.get4 s3 0) p3).1 a3 = true := by
  simp only [s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : ReplayFast.Good4 f s3) : ReplayFast.Good4 f s4 := ReplayFast.splice4 h ok3

def p4 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 349948414423011793 329829666311710462 64669341943661182 167407248841442950) (.w4 376411404397781138 181627280144405770 79312998727619630 106194859886841002)) (.seq (.w4 144335470852245422 238204416268242934 22494094685707274 155589745206438089) (.w4 35959246527336794 14567032404640702 155871026865177222 96627021229787222))) (.seq (.seq (.w4 204568195179548546 56793093604970394 39905282175731094 140115569881878930) (.w4 300695709473778070 69175956824199066 68752365519055174 47498921669498486)) (.seq (.w4 47358179926147510 203300110330568858 203726089430438954 329864769299618418) (.w4 155589745206438089 35959246527336794 14285557427930046 7674451627016838)))) (.seq (.seq (.seq (.w4 218073255820071246 252557685698668302 140389933349803714 50315385274700810) (.w4 158260523468132734 275357348042933183 171775342410017118 108018781989311258)) (.seq (.w4 203723727253871626 293650206120153094 22980642519455258 172197563450458882) (.w4 172901276677509922 173464243811455798 173887186421486406 174167866829509382))) (.seq (.seq (.w4 174449333216547582 174871537091941110 175293740967465710 170086522618319590) (.w4 175715940614476678 183175426857573774 345726817869170002 372331451481784778)) (.seq (.w4 176138337840464830 17383117818631062 176696644669997494 176836673446281222) (.seq (.w4 177119578690749754 175438240846910162 46378171571442578 169242239305455130) (.w4 185708628622774654 180501350162830354 77765887239062142 204573400724738970)))))) (.seq (.seq (.seq (.seq (.w4 177686497340495514 207100649561723838 181627073964741578 189649312673895690) (.w4 106189447957520522 68893253331258538 69315332663740322 69176214642169462)) (.seq (.w4 203301510435383622 243269900592812742 252560692347473910 168680096893446410) (.w4 197149339189581282 277473765875198293 40326188833252318 167417062984844882))) (.seq (.seq (.w4 204995638952796966 143770768375355062 288725283307593522 73823016853513022) (.w4 203723688473855910 46382551356251146 180782816530338174 26679561624129939)) (.seq (.w4 160511880913955158 321796277914895482 293376956162708118 288727787402240274) (.w4 243266851079656930 280988569650792354 375565257143558498 203299706573624990)))) (.seq (.seq (.seq (.w4 181768009035622666 5286753811409182 150523273024708722 370356252035846346) (.w4 203299706573626378 275360606852196618 252564892664008930 375879232092313242)) (.seq (.w4 223002856011792941 152071930697418434 145878609655698034 267757411757399698) (.w4 186412488065881914 203584763571541174 141513415018354334 351776300769284370))) (.seq (.seq (.w4 199363828802719918 369654720673419878 252664674449035186 152075259466288114) (.w4 90426733397606850 375560936502270438 166850505305953986 68752365537005574)) (.seq (.w4 202312254846863826 300689000519893142 293371986737696314 165724476506052254) (.seq (.w4 369651598278071954 15978522081531067 153761403649074670 203299706573627746) (.w4 238206774077493146 68752365516819098 252559639958722166 137719802631137546))))))) (.seq (.seq (.seq (.seq (.seq (.w4 373174635316579334 200912168494895630 218077628046449538 252557685698668302) (.w4 165718553785340078 200938273400100498 166289578271907453 157845470673445710)) (.seq (.w4 10631811783402990 128147180678752526 203447500817894454 145737957872178842) (.w4 75930222273177886 89722556222605614 216889632294806 137293047089406178))) (.seq (.seq (.w4 73819727123908526 69457715106219942 2181901556844466 23714797228459662) (.w4 199082465145848598 244118126416565790 144333563802226678 252559506821289630)) (.seq (.w4 203306582815215790 349842474760045335 153766381493758293 203300359399742474) (.w4 166285025680987323 272965300227998766 162625425601930470 158967346083992106)))) (.seq (.seq (.seq (.w4 139401115930531898 75510552454826706 238202461999532118 189649548922787522) (.w4 5289001033862090 286863128263201382 39763333434509842 80158754022592470)) (.seq (.w4 24704422237375526 199362359761248086 199082465145848534 144332373981073398) (.w4 97745443652277839 141094325117325838 213435060452656242 2885752296120202))) (.seq (.seq (.w4 46514553984848330 57074748953012566 5278504338268990 73817592185160354) (.w4 97891876010658762 496049466050554 244118212375414694 133491606079997846)) (.seq (.w4 199362067650259270 280988569702307358 300690443637035622 189514489412525066) (.seq (.w4 203299706573624990 27842140659591434 125752246781936037 218928645919679398) (.w4 327852267928626502 9922094135181318 293373498907496730 50877068270965810)))))) (.seq (.seq (.seq (.seq (.w4 181627275950227466 238204416268242934 50916191245769738 275359280536296461) (.w4 94928988541096170 349810146345421322 204568195034326902 109990665875035802)) (.seq (.w4 79307926302171490 76220695164947626 68752365515246234 202312254846863826) (.w4 280986783161061658 144334001849046686 298681688555858186 341651611038454150))) (.seq (.seq (.w4 376407113495423318 140530786801099106 238206774077494322 68752365516819098) (.w4 369654720673814134 48769905591354791 92258249128347166 343718947495021570)) (.seq (.w4 158123389319316842 267757523457871698 346431364490791486 59180738855373482) (.w4 634046720574734 199074592743818566 123357961320861946 137291745682591190)))) (.seq (.seq (.seq (.w4 69457191162416434 69320636930394022 143774689635403682 203302571423110774) (.w4 181626017381815966 252562599153700790 342028834899306762 78746672815345266)) (.seq (.w4 333770316108206278 199363751158415810 150523272880525422 300687196677149930) (.w4 203301557893405706 181907651272316602 102533738198699578 279294363968278958))) (.seq (.seq (.w4 2322222415161402 39478315186847762 335735959606075546 140537663089615202) (.w4 58758226008939266 352309999239174 55385744492405010 130966829985530454)) (.seq (.w4 370916324274146418 254246569976990190 203442295170204294 203300200530253466) (.seq (.w4 243833842734762479 167126882204853086 145878609434317458 335870533586853306) (.w4 160515363980902998 96627021229792738 181626176351833986 250713134))))))))
def a4 : List (Nat × Nat) := [(2631,345766766398418423502760950604846584037407),(2485,8113944351634415302882051788750986),(197,326710122454586359581486728563504735322143),(361,1563321318196597628850341338745320568161956567952145252383),(1912,69402859327632507794337999920282647087193395075767372328564257567658633283178799689491827817677519297553981262141597741241301233233835373812175356224443363957774320209097805357062)]
noncomputable def s5 := ReplayFast.carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s4,ReplayFast.get4 s4 0) p4).1 a4 = true := by
  simp only [s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : ReplayFast.Good4 f s4) : ReplayFast.Good4 f s5 := ReplayFast.splice4 h ok4

def p5 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 128144839796268513 131381926575017878 68752365519048510 202312220486076918) (.w4 69175716336576782 370352253517769030 293373498906710662 243276235817554994)) (.seq (.w4 48062567401980390 27804645464409806 238204416268242934 269200035684883466) (.w4 266205661467709953 55381028468629390 157837585113747690 341650984304967766))) (.seq (.seq (.w4 211821595273558 140537869286056118 95492806289724466 202312237666469938) (.w4 69175716336576782 27797206860900678 144337755584014622 238204416268242934)) (.seq (.w4 269206911772597258 155593430288372057 22729922693366782 218077494934438542) (.w4 180782812323194638 3871107732374527 341645069933544998 634046728055126)))) (.seq (.seq (.seq (.w4 157561693718512966 369795964946682898 76212264148475558 69174578012032170) (.w4 143774689575115522 203724783888176758 300689000557252506 370351548910476298)) (.seq (.w4 369653217379947142 113794429687540146 343191623215417246 247777408622596294) (.w4 290416349200711778 199078934857849458 199359181576013094 252558974288203958))) (.seq (.seq (.w4 290448625828823102 82658564439482613 143907309587859350 247776141607242682) (.w4 137722101477082662 141240542983031814 290423169560018994 53550629353620746)) (.seq (.w4 186126666242261142 199356067797606682 150523273024443934 269166191173899506) (.seq (.w4 300689000435486614 203728975736413194 369653217379947142 181768017801056154) (.w4 18226416396239638 105346981590664306 163892144601507046 324646525835969363)))))) (.seq (.seq (.seq (.seq (.w4 142497246129226578 20766538675198414 139405342023033358 75509985477988818) (.w4 139692632403812046 252562234169562818 203306647149808586 275749286149039206)) (.seq (.w4 105350323173526234 154045305034967270 15978010734956778 5987856725639198) (.w4 3026670221990434 43426876385592622 6404270855881582 297880555633180682))) (.seq (.seq (.w4 166855779608502454 288728504480371762 144330681844043474 114070974956767438) (.w4 238206774289827758 317436396497340534 202312237666469938 203299590689330846)) (.seq (.w4 26672045755113999 46374744313892794 306742872924164478 68893326343480126) (.w4 204568195132753826 140530786767148702 306780247750680590 376408092741411513)))) (.seq (.seq (.seq (.w4 360645893479925334 288732318382362746 181908746523837862 252562599396180758) (.w4 203299706573629874 67353760158951690 284650055250940534 280986782944925330)) (.seq (.w4 252560692275515566 241727156925013915 27096607508078282 373029602829992402) (.w4 153762606158260546 98729755477346906 65102433584876490 199082465145848178))) (.seq (.seq (.w4 296182050726155806 207528788920304938 189510443395123310 244118126602163906) (.w4 203724783888175094 150244976323793270 166849349924226638 273496812080926726)) (.seq (.w4 133071133110380990 278172716078796134 268882435529837454 355155941785537194) (.seq (.w4 166423813264576406 113651695964722446 296182050815412726 199082465145849486) (.w4 4719797586957854 68330367924644182 204993328163658490 375569290165297582))))))) (.seq (.seq (.seq (.seq (.seq (.w4 143770794248967862 203721919105146674 203300359438930294 284688035442269194) (.w4 203299994196321925 94902841980817782 160232725100694186 140388078064175446)) (.seq (.w4 277612738365433478 145737580004314834 372322444935110554 118856998745609994) (.w4 78892315082688874 296184155284375662 371760173645765402 202316223558258678))) (.seq (.seq (.w4 157278728269012786 204568195294108274 144331386181850378 303363008503682706) (.w4 252562599396188594 69174804619176202 84242749195622162 151231349867348102)) (.seq (.w4 143772159950918890 238204283213127962 109851813932111554 292282130422374830) (.w4 145878626706592397 152353281190602218 298721832367367094 212899403206838)))) (.seq (.seq (.seq (.w4 298152461466017974 154044888493136642 203300200364705318 163891264372252971) (.w4 298720814466139146 55381028765110930 154044081218064850 106188855249931314)) (.seq (.w4 72139308002643114 207526418094162586 202312237666470006 3027279971817154) (.w4 280986783037071642 238204416195891382 373912029676244998 352198401527848541))) (.seq (.seq (.w4 145596992707562998 268882435529842402 141374103524543146 109851397306260082) (.w4 68893326467992162 79734030079166370 221459622870425315 55381028468629118)) (.seq (.w4 369796239805980282 3037265654521510 72128678087436630 106189916164524150) (.seq (.w4 68900099438348602 68757687186950062 280988569650800966 300694562510934678) (.w4 204568195294108274 203299706573624990 252564725342609842 157279690356762890)))))) (.seq (.seq (.seq (.seq (.w4 203302202142269555 238204416268242934 27092668009913354 278172402462163054) (.w4 644681055807870 71850720539907850 68337012151617646 280988569743200246)) (.seq (.w4 185707924238964250 300694562538853394 204568195294108274 144331386181850378) (.w4 370359958691714706 157279686236642314 210193549914054771 204990493376186490))) (.seq (.seq (.w4 76391020794156726 341789466653297833 297168896870517418 341826648261464174) (.w4 115338170806639957 148838099576752030 132655513233729390 4725179278364490)) (.seq (.w4 213436599042134 143764682286899218 46384489476464922 238204274458170914) (.seq (.w4 303363008506304146 128147030267208034 43886192961593778 96337939744492009) (.w4 372322449446605230 167271605377238558 137995433140749958 68328057174822730))))) (.seq (.seq (.seq (.w4 294644654516275110 133493225063253906 150527318886649846 204568195166176478) (.w4 144332545823020690 145742845672098866 369654720766742074 102529933967131871)) (.seq (.w4 55105966003391154 158123389614753426 137715843764387858 75930613053591602) (.w4 68337012373003986 242987661078891910 199074592732026486 128142821176578170))) (.seq (.seq (.w4 157279686164549678 370359962986548274 252562599185683078 204995613131614474) (.w4 203723718651090614 108300006779492030 334467032818323654 188523610482746650)) (.seq (.w4 199363751186732366 150242820202762422 144048544453598218 334471898980747606) (.seq (.w4 203301510539710666 151122734484886766 54118136400782581 633389615359650) (.w4 9463 0 0 0))))))))
def a5 : List (Nat × Nat) := [(2438,58988630234034255177428523407408447500),(2306,8738571638512067886786905392191243115946843359639266977210374),(1976,1725620902643525089772883208534630634923432802435534110975458213445696),(542,5172512159164096558472075968389150),(1185,4868360198357498043499689229746240),(2376,308315464705307075749345562144965581136378355471941663),(1073,24006175157052546374441279486013264251485301983021436267921480),(2365,8029505215733520125494213027347454661891574078020398062597580993173138251089958764555)]
noncomputable def s6 := ReplayFast.carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s5,ReplayFast.get4 s5 0) p5).1 a5 = true := by
  simp only [s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : ReplayFast.Good4 f s5) : ReplayFast.Good4 f s6 := ReplayFast.splice4 h ok5

def p6 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 50041138869634373 310396541347899106 321941258916528734 188524108577843062) (.w4 54823327114794226 298152530194662626 148413885691139618 321979896473133066)) (.seq (.w4 204708932506030181 88563573364954342 147995294090068426 54820488043242794) (.w4 122795543870115942 181768477158345782 150524823460450478 84659386903762578))) (.seq (.seq (.w4 123077036030496150 252562229905923526 352199956487120171 334041831056015370) (.w4 372325421345875682 210197771866279806 151085050578149806 188523610361239234)) (.seq (.w4 76210765305287914 68893584086731062 199363751393299882 196963457181619250) (.w4 203582856570410030 150523328895456526 151123082437009418 141661780642697377)))) (.seq (.seq (.seq (.w4 349809682578874010 106048023376237806 298152530227562498 181907732882462242) (.w4 140536069690298542 123077036021978770 311283847410556358 151231929653078357)) (.seq (.w4 288723118733730486 43982189681123762 46375534479745306 181627275858351650) (.w4 150523272903201842 150809025717801134 252562599206657478 189655226900883722))) (.seq (.seq (.w4 367365121926567570 164175260280621930 66927085988807798 168112336598663186) (.w4 306042346545940350 306607993930712470 46378712746229910 185990674960418022)) (.seq (.w4 69175956752241714 203722121008458054 208926534718003826 352310475574809226) (.seq (.w4 80582491342078246 278031815574229562 154325556174983850 185990674960418022) (.w4 352658027595502642 197667599899363121 168112985016305278 274510161131937406)))))) (.seq (.seq (.seq (.seq (.w4 276065072756232666 3026000209447130 303509651633547606 300692019803005450) (.w4 184020508950473138 167830870324221090 185989687025934618 106188971296887858)) (.seq (.w4 371760186596461738 93526265314221874 68752365515245686 203722606218647158) (.w4 252663218668117002 152638209419709426 352479799117154954 44127415413316070))) (.seq (.seq (.w4 166005418933559578 114070974938679438 69176665393401474 93527330505959750) (.w4 68330711395928730 69315332663740306 288586130542759862 166991114082388666)) (.seq (.w4 76215593010402962 150947130340607910 355473967068550814 168115132566805945) (.w4 218084023382910742 184025001626377894 106187781705110690 280993740721949866)))) (.seq (.seq (.seq (.w4 68752365519051378 5283872919066230 203300398093639962 252558488936977574) (.w4 164176188207703823 203444790741638646 118856049509996186 280993740721950526)) (.seq (.w4 69315332696250994 109990794778056310 3030462620831290 203300398093639962) (.w4 252558488936977574 269870041904619479 276067868763427498 160800958046736674))) (.seq (.seq (.w4 372331451479953798 203440327947396878 46378674088777370 185990674960418022) (.w4 83110552943268914 69176665377934282 203302571423115590 68893253327456922)) (.seq (.w4 69315332696246178 109990794778056310 150949763210879330 209181828756872202) (.seq (.w4 274510960064924330 79735039533582678 299986348078862626 3034319368557226) (.w4 274237718697545498 303365989323843926 300689000507451150 189509270994884290))))))) (.seq (.seq (.seq (.seq (.seq (.w4 298153715742610702 166990581352044066 83107907159659118 131382072585816426) (.w4 203306647149809470 68752365515245686 202312254846864818 203726089420869678)) (.seq (.w4 252558029474830962 144046212048726282 143904088479958294 46381319896761990) (.w4 103379232782124630 100983143567822470 145878570756546898 105348003844136514))) (.seq (.seq (.w4 109426655003615310 160796834939605562 236095604314410938 203442295167592150) (.w4 186975369139394230 114070974956766438 69176665389600086 68893201791658310)) (.seq (.w4 133493955332081570 288589489294483250 199363751148458178 252558488936977574) (.w4 167835659099506262 55100215135080087 137715470034050139 272403303792186026)))) (.seq (.seq (.seq (.w4 160792591282668806 15973887760859322 133490854220464410 199363751146356886) (.w4 26677461531563174 272504343886629926 196826284809195570 106751831172390462)) (.seq (.w4 164173619545706786 372321117810663926 5279397718199958 79314837054099354) (.w4 135462085343645550 44124443258457430 68759362014218150 202315690941688134))) (.seq (.seq (.w4 166004963755499530 184019941980180674 369654720764121734 203723718824368754) (.w4 162625498811896455 308286024592986742 213574028547530878 97182210011758746)) (.seq (.w4 220896862008709050 204568195179554566 118714173912975478 238209535741468378) (.seq (.w4 25548932988212430 182331096308449294 144333280258364086 307200956942194206) (.w4 373168609566197941 141653117542404518 374160313241108938 168542516418387934)))))) (.seq (.seq (.seq (.seq (.w4 204991859262690850 228915772029605526 68330788711632794 119137773626264870) (.w4 144337631008464602 307200471678391954 71145731933020225 154042079489493978)) (.seq (.w4 109294022351463294 240599414477498118 167407712703816646 168534776726224910) (.w4 106055071411282006 277889793626671714 252557827688566774 228915243748235890))) (.seq (.seq (.w4 288729646921720347 139688698461752010 123077036024207722 23866341015231942) (.w4 293650219005445622 143769428333106234 252560692260314858 219240026720114202)) (.seq (.w4 241438320309766633 152071746136250234 27092802012776674 153756198066786234) (.w4 374159170783094370 372331915338253610 47498921690208342 199359795648340122)))) (.seq (.seq (.seq (.w4 204989209268524570 143767594415888018 70583327360753386 68330788752787366) (.w4 238207573057277346 310968290615729162 220897905548790474 278453508209446786)) (.seq (.w4 123077036024206542 252560692371856838 213014998967092510 371059492837984122) (.w4 80011433336577662 330250272587452882 59189603930408238 293650219005444290))) (.seq (.seq (.w4 168539226312610454 46097078850749974 68902337203210550 268183781768499190) (.w4 187399235212485146 307200957136181610 219203025556941117 203302571396638470)) (.seq (.w4 29625848005891278 211605297143415618 277334261169064626 36388610066944226) (.seq (.w4 153764190885315330 212167491380381430 280140532671647634 122373829621255566) (.w4 93663717012999334 66780554616571798 122127066529333438 0))))))))
def a6 : List (Nat × Nat) := [(1049,123318698647348693596635160),(2503,2799257273880270737317212025094155),(1814,822029969186675447056792952843),(1185,72543076353759221826256960),(1557,21376959407130502784301863022375946460741514133576),(2182,2832521348508155231146982809426002316848857119),(327,20463297872261985158062725301582076362549474459720),(867,3453070840467761725646600814366616313892677584801360638951178930481579050881735704154270166490374600192159496589740112683014696119642026651978702856)]
noncomputable def s7 := ReplayFast.carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s6,ReplayFast.get4 s6 0) p6).1 a6 = true := by
  simp only [s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : ReplayFast.Good4 f s6) : ReplayFast.Good4 f s7 := ReplayFast.splice4 h ok6

def p7 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 214729151155493 53277620092207118 186129715705480690 238202603615365438) (.w4 203723727241025174 109854382345229518 199221622368307222 182330894550107726)) (.seq (.w4 165719812210758326 344460076293527186 360369465109320234 53693157866538522) (.w4 331929385762620070 293651683687466310 123079320950736806 268183781999583126))) (.seq (.seq (.w4 46102889815674254 199356385431589946 238203256520381978 203306716018054350) (.w4 307168826205342770 144334477449862154 143765438497492390 252559764700203122)) (.seq (.w4 203301544855149170 361770362239292622 278739106180698770 212874086312645170) (.w4 96064784220624326 319688681673920978 68893919046076878 118714182464766142)))) (.seq (.seq (.seq (.w4 53559095068917774 91279597937954806 203301085324578822 228915243748628122) (.w4 199360199273417778 207804452958836270 160478080627188142 68901087369569498)) (.seq (.w4 278460448801886198 207810263958494662 181908347108266646 303363008439718522) (.w4 252562599337337266 374015594403011186 307206033628533382 68613930176683461))) (.seq (.seq (.w4 341363165385795902 203302571396638470 153731249540764878 308013276992315786) (.w4 15411006516957738 53552257144651798 168538706643063978 158969072809215574)) (.seq (.w4 371483586432537034 167240708361752582 163898205004956726 48343449855140790) (.seq (.w4 199359550836637986 493305080648374 20628007640466930 213151627239166514) (.w4 199359550813832742 181771354802692902 97182210260669490 76212586407989178)))))) (.seq (.seq (.seq (.seq (.w4 143771824878454694 204991421156108606 228915243748628150 252559627261255694) (.w4 97181561618339511 143772524911724514 268183781858020778 252564149803357878)) (.seq (.w4 204602842634852978 27378331530236325 258891302223020802 374155756030853578) (.w4 199219998592795946 121077326236947046 187963400687915002 319690103356327910))) (.seq (.seq (.w4 330240531601621182 291261375424566818 95494090499494962 68893854661806390) (.w4 371480988081786158 203301085324578822 258925150931850446 152071746213056933)) (.seq (.w4 16115269223387410 374155756307808710 199356376689345834 236767059243242086) (.w4 71146097006815538 330526692393683170 181908347108271274 93523537865419146)))) (.seq (.seq (.seq (.w4 123079320939997502 109994247991795434 228915243780742154 19464859620551046) (.w4 159249568397984670 159282949058403278 28079523503604577 159247816152784138)) (.seq (.w4 266209857671336450 304208730679874098 16114646446441334 113930233154963622) (.w4 304626308577689618 68331540442060294 53270778015975334 118434232297784818))) (.seq (.seq (.w4 181912092395900206 287038494964129498 204991421156108606 204708893967324822) (.w4 140535154806691022 136275282553537270 221034116189196246 199638569194431082)) (.seq (.w4 310120198957764658 181908746634731318 137154341176025818 371485162608463446) (.seq (.w4 278452876793808806 288723771446730182 252559665935359166 374016861243120242) (.w4 131912454905468562 166144816340732778 179516230700702926 158969072809218742))))))) (.seq (.seq (.seq (.seq (.seq (.w4 165762349594382950 216004646345681 168534768136295934 181904627752181730) (.w4 87754147197817446 132227687447857798 69174560822331854 143771825104686374)) (.seq (.w4 144329079714031934 203582981162736242 187398217260668574 72835006872623466) (.w4 228952416783507886 121810398636869969 268183781768497390 351494100159764842))) (.seq (.seq (.w4 204571201703971894 238205906640249370 166855706495363506 371452831435396754) (.w4 166855706492212386 310367551693854354 357446654820958 153616371158687318)) (.seq (.w4 5287854498193518 93525608131531346 114492044932745526 150102705409951638) (.w4 46379077801156382 157139489847575782 164597520125989938 303222271206401331)))) (.seq (.seq (.seq (.w4 68752365526918450 181908342767425142 164739314176299590 310397181404292403) (.w4 45955778552866102 334190505824298690 68893253349216154 291402108756494242)) (.seq (.w4 44122617976524970 292102329974064718 199363751490289798 157138433243157546) (.w4 164597528649995314 90149888403219739 348965502394243322 93525097083113366))) (.seq (.seq (.w4 68752365515246234 202312254846864818 4719286713914034 164739314218772822) (.w4 252558445987303794 269593029295384255 49332885701592430 633333957862790)) (.seq (.w4 238207160534893890 82966838950957226 69176102690555814 44122617976522666) (.seq (.w4 4723620115578966 252558965694603546 181768017602482762 244711995987923538) (.w4 356832345792805 350232839759666670 238202887226066314 82966838950957226)))))) (.seq (.seq (.seq (.seq (.w4 118854907071761814 44127277894928302 4723620115580494 252558965694603546) (.w4 181768017602482762 244712330995765858 349637755981342397 348963487927566942)) (.seq (.w4 293650219005453702 109853076786709898 4723620375765418 232719661511934038) (.w4 181768009019888226 202312237666471510 168400958384316506 44126234196776474))) (.seq (.seq (.w4 181907999215919386 335065798519626762 165441120287923641 165023043918701838) (.w4 114492478766385762 157142504700446614 164739314263990702 68893584112553014)) (.seq (.w4 252558445987301282 361488677739733103 778258831312402 165442597790094934) (.seq (.w4 333768022769213730 199219990167491154 55380362770187558 164739314218762338) (.w4 164600200119783794 144615854715086095 50041722994761118 181626764922262698))))) (.seq (.seq (.seq (.w4 199077362838213678 5279002328765982 164739314218770862 252558445987303794) (.w4 141793893782694347 63826394572065542 48908787709972426 143908520791450698)) (.seq (.w4 45108016585052050 49329376903364658 18085495293019662 633333730181186) (.w4 293650219048961338 353246070244750 376404137055560310 55380307205361934))) (.seq (.seq (.w4 303359817483227590 181768009019893374 84656835580857510 291399067795394362) (.w4 68613028365672222 168396985588189082 298153715596203546 252558974245213730)) (.seq (.w4 346745343605674570 315924761230385937 195417299052726865 96059767697511850) (.seq (.w4 68893914772344754 69315332696246178 222299906309197750 194997749710390922) (.w4 310402730488823818 310432365822419182 0 0))))))))
def a7 : List (Nat × Nat) := [(1444,8855356000211929989184),(2380,2832521348508195803395947186310721204803862600),(2674,3359421061704883954391820867835337786113671572797379903500),(2463,23295180308850070402368706752348481763063873929288),(2244,2843671721107461114966715045091212629301764113),(660,526797317887046984686990570661225124044942),(2205,85301423771780031027987963440781655782232902895925225161248362402521439344022166403084467669149986832128063808341687150183546891)]
noncomputable def s8 := ReplayFast.carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s7,ReplayFast.get4 s7 0) p7).1 a7 = true := by
  simp only [s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : ReplayFast.Good4 f s7) : ReplayFast.Good4 f s8 := ReplayFast.splice4 h ok7

def p8 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 160097270363136629 349104328556481498 54818976437965070 165018993939655114) (.w4 73819013890380842 132226364329756582 264806477133842326 199075266844101822)) (.seq (.w4 118861362592285990 168398578896930734 3029212738425002 335036172028543110) (.w4 164739314218766926 252558445987303794 204427500676359663 90152736014801178))) (.seq (.seq (.w4 186127053099831846 277750482054619382 181767502281902762 95492917838416482) (.w4 68752365566232578 118854898481564862 291403143719487406 199078316468015274)) (.seq (.w4 109987693665130014 346718164903723094 199363751297099058 164598044023132746) (.w4 300697105309573546 280320096856251402 774706924422657 298439524339094670)))) (.seq (.seq (.seq (.w4 181764010528417046 44122617976657434 185291590648956454 53278100965103650) (.w4 355151058349786426 341648806559031550 346718164902150278 375567164185841710)) (.seq (.w4 291402516759122514 46379082124693674 199363751184634446 164740937608139122) (.w4 335072056322888262 293648848950068557 139400785291575346 97187574458421518))) (.seq (.seq (.w4 93525603821097330 68752365525338230 202312220486077622 164598044033618090) (.w4 310652011458665482 142641896308543486 312649131599667438 312684178330814038)) (.seq (.w4 301119218697054609 54817915578028486 317438458305778858 140526543474853462) (.seq (.w4 335034853276984026 46382101411071206 264803659757327906 375567164027248730) (.w4 181626760430424434 129130255554778158 114773519909457722 150102705410213790)))))) (.seq (.seq (.seq (.seq (.w4 203300325062939314 31006325958056970 60166343599521806 28082173590438786) (.w4 286193902511391746 108160597603061478 329541130545074782 192462868377305374)) (.seq (.w4 163477478623876442 275496393161255334 165022412596252222 95495408982758066) (.w4 100559033585569542 88455592406617270 204003363859793846 343297757251964854))) (.seq (.seq (.w4 249467198996808130 60024927487465062 275357531498579662 144608218197328322) (.w4 305198127854851678 252560821067257446 153615275760881590 165301228961596526)) (.seq (.w4 297870904881906098 27480320826216818 181628285178020754 214872753521103918) (.w4 34982961993159157 214841456118530062 109567538597533650 243264755369968850)))) (.seq (.seq (.seq (.w4 181626309527019702 141517095943345198 138279626884056174 337423177301172578) (.w4 153619991650439778 43463980414997030 182757483665359629 27938055793477122)) (.seq (.w4 213296624004072982 27936410810124142 165297505123239666 139404934078336942) (.w4 108166928439909822 163476889945969246 195138487053783030 125755803026531470))) (.seq (.seq (.w4 238202513590522126 164879003603773874 82968226248594474 114492044932745882) (.w4 88456528709355414 150102705411000246 143346155023569586 72695231455237798)) (.seq (.w4 252562599141253210 125790334642098786 195982954852981553 135322009277245850) (.seq (.w4 128286539289528230 151926602183256475 21048013515458490 243264755342312090) (.w4 165019500662825142 4015302817289266 34104139529388318 252835540116120826))))))) (.seq (.seq (.seq (.seq (.seq (.w4 334611962334616358 343475451750975222 75657835443458570 329537939450303070) (.w4 238202483275006238 181768009019887986 55384464556361846 194153565105885638)) (.seq (.w4 39901158924029110 95492604456276518 150102705410475942 252558445987304114) (.w4 165581570044529338 336575234784143771 165438972761416690 374718250956295174))) (.seq (.seq (.w4 163472436064888150 144330209427658382 165019500649452942 68893472392546614) (.w4 68189398421407650 181908342767425142 72695231560356422 374753035797203642)) (.seq (.w4 22731056458432853 67344045717134458 55385748764430942 28398673804726166) (.w4 242423036220349549 94789586904351526 23434765357878306 298157357697139194)))) (.seq (.seq (.seq (.w4 294641356042731526 168397440812653578 55383150294668338 275360709906371014) (.w4 371902460562737630 113512182537194402 94789587024284126 333023280631582646)) (.seq (.w4 62567857386759270 163467239126664202 56368561822305314 205131157973837346) (.w4 140392763745044582 76212826889589330 121388886284372634 68330178816837542))) (.seq (.seq (.w4 69315332663740306 164598044033619574 72695175680561130 190070863829207738) (.w4 238206907221481714 343516305670082730 145596614762237669 334325079852257122)) (.seq (.w4 135322572134091738 119524510752640874 242422816996402590 217230604724276378) (.seq (.w4 95074459259967190 141515807486315142 205727411002476562 62142561313038577) (.w4 225118667565270906 266913098534951250 165440600597011886 297870904903534866)))))) (.seq (.seq (.seq (.seq (.w4 181626764718054146 68895130314282030 195279220219381666 331235996641890294) (.w4 227367015393598586 211649567721262 165438973008610318 55385748771770738)) (.seq (.w4 185564287529190510 298124124456289858 60167293066749310 267335310993330778) (.w4 62559533920095238 205691183014680914 104784048936518766 195277652721996046))) (.seq (.seq (.w4 374720419927102890 238207375356137926 164879003603773874 95492711679988778) (.w4 68895091591810386 68189398379726754 202312254846863826 164598044033618090)) (.seq (.w4 165586547913333770 375104429655402762 108160854327660094 83960209168732766) (.seq (.w4 143770347560571430 285355305898153390 273246521947658482 93525097007618674) (.w4 84657728945719606 68331544616437670 168396985588189074 72698620207633458))))) (.seq (.seq (.seq (.w4 83925210655689778 233279458814924490 68893584048195702 109847828200359842) (.w4 39620276740463035 66648385599902114 298152379840004194 294641356000264198)) (.seq (.w4 181908239694765066 81738349560665130 183456893258767233 279300948294965510) (.w4 66359531966633518 633376684836330 221170936548622342 67344784440101138))) (.seq (.seq (.w4 165019500662821470 165581973808944178 108304971611473446 196687711645405226) (.w4 163472436159256002 275501173459847814 95496310890892862 114492044932747014)) (.seq (.w4 150102705409951638 252558445987304114 72695231455236074 160098146613529274) (.seq (.w4 94751684914390562 233280627046029006 5567839093202754 125758199454836258) (.w4 164885428950340194 125786713729337462 0 0))))))))
def a8 : List (Nat × Nat) := [(2070,72543150154246315546574912),(201,19084228488750833840471584522714159154581664554786572592193562),(631,70124728051731815234014137867668889734),(744,410085487455265669771493360995516666902894768003620928),(1461,515429041616277407356071821972570147780828714605944557220153131033264003341312468981136801856),(1620,19435464159605290826821337014356519000437489223212654467203131),(1615,23204148691449332438232049778023128994183385554975),(2662,1064699465815150741586447802510),(1646,10948534485490762661750319184282621049133641527242738933743646),(580,12756443991984105847656562799882599649132920886000772190674986),(893,1015361388082519816112472582957223502021753990996311616267091830771950558305058862)]
noncomputable def s9 := ReplayFast.carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s8,ReplayFast.get4 s8 0) p8).1 a8 = true := by
  simp only [s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : ReplayFast.Good4 f s8) : ReplayFast.Good4 f s9 := ReplayFast.splice4 h ok8

def p9 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 68752365533597173 181908342767425142 72695231514481222 252562599141253210) (.w4 343615621302036746 151934191206469458 298152757778388966 157142397489315846)) (.seq (.w4 165438405937271378 69033849125412342 150098646667038130 145735767347629882) (.w4 13730608112049162 34692196975576010 65372569784221750 62277457445586734))) (.seq (.seq (.w4 92115398470828411 96620548760341642 87613932383865910 39485852854067110) (.w4 61432955228332186 352704894141754 165298153671163910 92117137990682402)) (.seq (.w4 48766658873984746 10070966171272734 153619957278248318 157845432178253742) (.w4 181626764718054002 82967075216362082 68331544617357114 69456650005186450)))) (.seq (.seq (.seq (.w4 69033849125406642 94650408547587746 109990266395627438 202312237666470554) (.w4 164598044033618090 300688592498001938 165271478986939402 243551272468817318)) (.seq (.w4 143488133839392546 153622087457511454 76214385939913330 69315332696248122) (.w4 143343238635785522 55384649296451234 94792700758528454 72699320286252086))) (.seq (.seq (.w4 202312237666470554 164598044033618090 128427276803841034 31457227528119719) (.w4 39477722357895114 158824929377459466 352558861721962 243273838920672358)) (.seq (.w4 150101567326462134 181908342796915754 162455337437040550 300968323734112698) (.seq (.w4 634377429255114 163468566322937862 130818658993342271 145879451442812818) (.w4 62419067008918726 165441854904009014 142500012037443450 339111262675474458)))))) (.seq (.seq (.seq (.seq (.w4 191479217864385878 196686839914108258 113932921865445014 78887547744225590) (.w4 88455592406617270 68611894312241078 204005210764674970 128425850916244098)) (.seq (.w4 68752365537004598 181908342767425142 300688592498001938 160090583204699146) (.w4 339153443449153058 371902461744715805 209216251599198694 243550653979626298))) (.seq (.seq (.w4 121530903806550938 190071933177892854 339113835373207034 76212826942285346) (.w4 121388886284373766 69315332703850298 94791146035943074 109988565619903106)) (.seq (.w4 95494704718744250 150102705410475942 252558445987304114 138003408057641226) (.w4 113934266336741946 68189398379726966 204001104707127762 128425846578024322)))) (.seq (.seq (.seq (.w4 300688592468641810 68752365537005494 181908342767425142 303222640485929542) (.w4 101405510686583050 145739594282507890 285353849973941671 121956973221324198)) (.seq (.w4 94789587092709802 96620123411648066 238207375370815506 84656513534601650) (.w4 68752365575801394 69315332703849906 181908342767425142 369654720673419846))) (.seq (.seq (.w4 125793023137355426 98454607052741493 26395406662832546 67353159896338470) (.w4 141237128442614366 9932689845981734 192323651483015522 144332494393775426)) (.seq (.w4 181626764793550222 80998554258314286 114493015595222950 69456967781386134) (.seq (.w4 143346271006689202 164598044171636634 40328997878960298 350546587232044626) (.w4 301539833510171229 165019500579854450 202312237666470450 252558974255698090))))))) (.seq (.seq (.seq (.seq (.seq (.w4 141375860232097770 202180841938919803 181630857698285062 181912865385026606) (.w4 326164177112106106 141236239420950394 143772546421695458 224696108387210670)) (.seq (.w4 97187574531434218 165019500649451442 68752365525338722 202312220486077622) (.w4 164598044033618090 165579392497818634 321805365219791334 326133766577267654))) (.seq (.seq (.w4 163471044612393946 316457371826983182 195277652679797150 285355099580994986) (.w4 321800671632890098 56937516156257002 165021974482977914 316593354636334122)) (.seq (.w4 150101554464625126 272371427616035186 272436937545157590 298152470303544321) (.w4 221133880620815410 165441369346606098 150104238901108062 123358506699132730)))) (.seq (.seq (.seq (.w4 69176102691080118 221141852178810794 36664072228112038 78606936077174302) (.w4 109708263293263694 53550629412216158 186126803805344910 3313427908993558)) (.seq (.w4 228636362894673002 192182909601255646 15833304774284610 144330200858039950) (.w4 181767502281905550 68893472429640646 68331544625874850 68470881953712018))) (.seq (.seq (.w4 203862626463716982 181912865359074982 252558218324415046 103235883946184974) (.w4 343611061038551262 298154162238854102 157142397489315846 68752365574099538)) (.seq (.w4 181908342767425142 165438599175281674 15841383569855447 9923215150354954) (.seq (.w4 113932032950479262 168398578896668582 157137986500764454 325038187171781642) (.w4 24425339463209378 47498921671198354 374860354176753818 141235114170058314)))))) (.seq (.seq (.seq (.seq (.w4 323213492651364178 165018044727626710 316593354585609258 141375602666574310) (.w4 143769303803827622 245239327890017662 91840387439991026 202312237666470498)) (.seq (.w4 252558974255698090 323250107265779230 198376913740571297 39758647553623058) (.w4 287602106489180710 195421486695780218 224696108387210670 97187574531431774))) (.seq (.seq (.w4 82967603544922738 68893803083271942 68189398421407650 316593354636334710) (.w4 150101554464625126 300694906248958322 23405681248115722 168401576994211682)) (.seq (.w4 69601239158461490 221600127502093182 287607071479758854 165019500462933354) (.seq (.w4 68752365546837038 181908342767425142 160089694067170314 137721576588152838) (.w4 323208487807980126 228628533158552802 68893472446685442 140530756620453794))))) (.seq (.seq (.seq (.w4 114495871873652034 150102705409951638 252558445987304114 161780738697241827) (.w4 40044112568324618 324470994855860374 294643030760292942 100562482533835074)) (.seq (.w4 168398578896144278 157137986500764454 160089694067170314 306887191475491302) (.w4 53973420849337394 141238183924699554 103100129653496694 104080417170984874))) (.seq (.seq (.w4 157139790322929610 68894236913897642 69315332673439650 106752724387172806) (.w4 20207110545809762 33290968110113815 137996537017731866 130820453182837154)) (.seq (.w4 307021882458706522 136307712907481034 74664212127878950 221591181876732950) (.seq (.w4 324479644763756038 217095880237191058 3317469377399770 157140675105328166) (.w4 82968226330776146 68895186070998790 332250400132499362 0))))))))
def a9 : List (Nat × Nat) := [(94,285115039093593847929540168365664671985457927150469131),(654,12369351755205524795961296548375064710274826416027421582535590518136553536),(2409,209827042853865321835776150118456028581557044000602174409843925143),(893,594272880530796401656546787392),(2490,1557191337860078061795533643604360153098928862726432612383),(2286,14799243002276476846760501464258222018860377456671),(2142,190085828262936727041349468175775806262519048721465375),(1935,133595711965346143531278490),(1879,2308404831693556443204681143851213602744238144),(2043,14799332220231522822568313486007078988126735319069),(2296,1010223454477969192081350074392),(23,5664736408987258427543233248964101952676560968),(710,3300815215617401024862504994791907927152443400),(2360,50243488079780006390320403740798878446588916104111288145269720753245598984764233562415924209255722494607858795435558760510383709012879581215)]
noncomputable def s10 := ReplayFast.carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s9,ReplayFast.get4 s9 0) p9).1 a9 = true := by
  simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : ReplayFast.Good4 f s9) : ReplayFast.Good4 f s10 := ReplayFast.splice4 h ok9

def p10 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 55384649237341409 161222865451156202 303509595724910598 192323621319942498) (.w4 114495871873652062 150102705409951638 252558445987304114 3457974042470666)) (.seq (.w4 163467222241583386 181767502194484450 303510055300698802 157137986484638770) (.w4 264520994913590282 2437861362438630 44403410153308182 168401181592068446))) (.seq (.seq (.w4 181912345814836006 80153257449005039 320675416219521294 324616005597990618) (.w4 143772486470533218 285353669515613614 160089694324988146 161224454720789854)) (.seq (.w4 238207375356142002 164879003603773874 68893803142122438 168396985588189090) (.w4 252559627087189042 125793023080868106 226105476212789853 93525097007616270)))) (.seq (.seq (.seq (.w4 202312237666469890 164598044033618090 350686925271145482 113509236189106017) (.w4 336295563682587934 165588356061669146 135322571983235506 68752365523505002)) (.seq (.w4 140530219947462634 192464384577049954 68331544733226638 168396985588189074) (.w4 96059540036064306 350693917576208738 136168564517053785 145738120988658826))) (.seq (.seq (.w4 252562599153699466 325282607100799242 145178760794046918 336296572908939198) (.w4 325319392390752026 206118287450245946 350651899778371974 238207375328479754)) (.seq (.w4 164879003603773874 137151154244881574 88457276034189222 69176102691080118) (.seq (.w4 147006532332095402 291400884633275894 203160433692054882 68189398421411214) (.w4 181908342767425142 369654720673419846 15983783382001391 150103156461053263)))))) (.seq (.seq (.seq (.seq (.w4 340379704016145211 338554106383761690 160097270432072134 192605096296392430) (.w4 375563912717997710 82970296489415026 68752365523503106 202312220486077622)) (.seq (.w4 252558974255698090 147001730640187370 203300333636750838 165412435305244938) (.w4 153621868711716094 68893201807774290 168396985588189090 165585362522149938))) (.seq (.seq (.w4 87610922751009943 338126662705817626 293367300944635054 67353567919285226) (.w4 69740968289046898 202312220486076918 252558974255698090 165578872810177838)) (.seq (.w4 181913509750941403 162484104259741055 66077086210003362 337705696027418902) (.w4 267335310993330778 62562068064965214 262129235028674070 39909134715263314)))) (.seq (.seq (.seq (.w4 181626764718051938 68752365525338722 68331544635967422 168396985588189074) (.w4 147008014059246642 195419962030232998 298127242537799670 329999777373955234)) (.seq (.w4 158822747607601373 10631768707900742 298162679409737858 165019500662823682) (.w4 55100150642054194 87620108673454662 237214241509151242 352309779693974))) (.seq (.seq (.w4 10634684957529694 157142504913305730 89722277151969874 150102705409951638) (.w4 46662184878019250 158796128380063826 16115277929323214 296751086957961494)) (.seq (.w4 141235114216068250 319971131637960570 153618265177660698 269869182706721954) (.seq (.w4 145737025828490622 96063384030749846 93525097007615922 68895186072833190) (.w4 68189398421407650 118854924252155314 168398578896930734 203862626460177458))))))) (.seq (.seq (.seq (.seq (.seq (.w4 195419953395472038 238206907221481714 313608366402637994 15983959451964570) (.w4 27092084663456814 336051489343340674 221450624776078969 211306003376282)) (.seq (.w4 67353022153691054 165445892170386350 275220540241548654 336015441479797722) (.w4 181632446965681186 46657713724920878 68893201976332214 168396985588189090))) (.seq (.seq (.w4 4574795156358694 164878853441397018 181907999164142162 351250072891363910) (.w4 100987052869752633 105208705108481386 80153257607367602 203862596366703934)) (.seq (.w4 121530740454921894 247768371874145615 342907588480271018 163467234832221198) (.w4 165447275018397006 109990266420534774 327848119037268578 3871108018807066)))) (.seq (.seq (.seq (.w4 329541714764957222 300696345047928822 165019500777380466 72131199117233318) (.w4 131522947534621934 69176102691080118 204005210764674986 147001730478317658)) (.seq (.w4 68752365558239822 181908342767425142 203306582896087622 231307110098898422) (.w4 352204663810629498 157138459104191430 80998554313101906 140530868280166310))) (.seq (.seq (.w4 192323621319938054 114495871873652062 150102705409951638 252558445987304114) (.w4 153615456295495403 322648335102812419 362338909430288606 157141113345220350)) (.seq (.w4 46660024509469266 279193015642687006 186125523832866281 3315850230044574) (.seq (.w4 139404762464062502 297311240804312858 181767502206412522 80998554236816550) (.w4 46658851878012838 147001120487968666 191479230704587342 194153565150713178)))))) (.seq (.seq (.seq (.seq (.w4 202312220486077622 164598044033618090 140394717005585418 274518291573969506) (.w4 191479222306673094 194151769864344930 82969781093339506 68752365523503106)) (.seq (.w4 202312220486077622 164598044033618090 140530868349639690 165305713052526315) (.w4 267335310993334086 56938186176138242 181626764718048378 141375194512167494))) (.seq (.seq (.w4 323909358827774955 181908342642516986 322648335102813179 235383631811514590) (.w4 165023696610853046 298152461447398702 164600200119783794 19071717726720082)) (.seq (.w4 25404914311168706 158831229943480506 245244296991674362 93525603821097330) (.seq (.w4 68752365533595958 181908342767425142 161215606850788362 245275280798323278) (.w4 358619044454593 5983136458801158 113087023955904126 185564107349232182))))) (.seq (.seq (.seq (.w4 165441227612692662 133780768839371694 3036539883031590 113932543943057690) (.w4 68752365574097862 195138487173059170 202314513978431730 153618265096655538)) (.seq (.w4 350515422929036282 26677023546878386 147011007648301194 164878548344180214) (.w4 300691848097763922 165261089461050378 142645087397550254 47505647707553810))) (.seq (.seq (.w4 293650498228781514 3031948637317550 181631600859089918 68752365554177070) (.w4 143346683291965046 224693359608137006 285349645251318030 291406146187110122)) (.seq (.w4 161214941112244850 164596330321749742 157138441751433386 323531582277753866) (.seq (.w4 259030686789733965 193027347416681390 163469038808014478 275643513059485406) (.w4 153624840671272570 324091959490323450 0 0))))))))
def a10 : List (Nat × Nat) := [(893,72543076101557642693509184),(2491,594272880530764853367800332319),(2490,179610789498484898160091090094208101930825703913545759),(2302,376542934585613736738674658448006383778352545377247494302254984952907006900446325620574903061754660586723164088016496723385883704969811174998020)]
noncomputable def s11 := ReplayFast.carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s10,ReplayFast.get4 s10 0) p10).1 a10 = true := by
  simp only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : ReplayFast.Good4 f s10) : ReplayFast.Good4 f s11 := ReplayFast.splice4 h ok10

def p11 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 4856257571005433 140537083183965234 157144867090800994 72131199117234770) (.w4 143345072607923438 46658066106357414 68894610623500370 168396985588189090)) (.seq (.w4 369654720637375538 165553172779832978 335314648925414774 83954599971329414) (.w4 143770347556114982 238209634657576078 95493240008544626 68893584081225730))) (.seq (.seq (.w4 69315332696246178 181908342767425142 73116477657780806 142085100149383594) (.w4 94508163471582610 275503578576394758 157140675113454110 88457641131315794)) (.seq (.w4 141517770160932790 55389455242955826 117596219745960706 68752365558236462) (.w4 147005338421373362 303504308635373046 192464384670115566 68331544733226638)))) (.seq (.seq (.seq (.w4 168396985588189074 165444625033794610 22844603745511690 325882642910872586) (.w4 362334764943091118 59040100125967578 53552257144651798 55384576226436562)) (.seq (.w4 338549081292996718 303510441863357838 118291282853832430 150102705410475942) (.w4 375566880575394482 164878763174469986 165019728177991762 265476411782141586))) (.seq (.seq (.w4 165442838422686742 229481041391716690 338269410443071478 165019500649457046) (.w4 73116477501411078 160089719789003178 117596872714560654 68752365558236462)) (.seq (.w4 181908342767425142 300697105262776902 125753432092384266 356674304081471754) (.seq (.w4 183876022080181722 67351987380879958 108302546141258734 209495609193991742) (.w4 229058970496734490 338267241475809018 165019500649452130 84656071088343350)))))) (.seq (.seq (.seq (.seq (.w4 69033849125408278 274517724612202474 160089011167365122 117596872714560654) (.w4 68752365558236462 181908342767425142 300697105144946778 125753432092122122)) (.seq (.w4 135997647462410506 196542786814151490 229058970521507290 236657669512304006) (.w4 329259801565531530 303223237353474078 46658066161541554 203864477554905170))) (.seq (.seq (.w4 137152447063597146 95493940013370658 68752378397132726 238205906640246390) (.w4 168396985553332658 369653217398821938 322787827025743139 113649754730859094)) (.seq (.w4 68332502417082802 95352554216687518 163469928023395286 53550629365947062) (.w4 144330209435525206 165019500777379214 165582678183711414 288443709456584626)))) (.seq (.seq (.seq (.w4 300688575270426258 118292026117921802 333618699471594759 327005862869141434) (.w4 87893467094124490 93381408794281934 168397440901515866 70337822690317362)) (.seq (.w4 81004653230491593 191475455382849494 257766656501812650 164597073357244366) (.w4 90285325851365238 205412624235563690 252559648630580358 120687443990519814))) (.seq (.seq (.w4 194853494625084786 320531732230379586 143484014845168638 375565257218925702) (.w4 150101563038830962 204005210760876614 203304104532709986 252562599140724002)) (.seq (.w4 143769964283930890 115197549345971394 216984249802231814 330954496869077597) (.seq (.w4 123081601684932834 117592792511481766 68613075473730962 153618264993505938) (.w4 333481964794750122 252562599119227562 165019500777380466 168537392315437646))))))) (.seq (.seq (.seq (.seq (.seq (.w4 204005210784470066 165581943685062662 211292332581529866 204006258781530530) (.w4 151926602200557987 320811910160254906 181626764718056094 318845467042485294)) (.seq (.w4 205127030449709726 76211503940569190 97190679853205414 252557685675984866) (.w4 287460569975691890 106617450154628770 40331029404387854 181627275857298966))) (.seq (.seq (.w4 168537937936584710 56933350042178610 68895388062484427 153621714083061914) (.w4 70162124346032886 144327967495361062 161224626276206162 252562599182935302)) (.seq (.w4 165019500777380466 181768009005994574 198096817585591970 181906813776238122) (.w4 203306582815085126 151929252083967239 40181036135682570 153624475763540258)))) (.seq (.seq (.seq (.w4 68330578290615178 275496543384569758 240595725160614946 13018898447270394) (.w4 492587666048826 143764978639640950 144330209435525206 165019500649452942)) (.seq (.w4 181908347052298410 141520347266617926 157143479748559355 55391482553635410) (.w4 205409076596352167 88320172112415374 113647650073938590 105767463115491246))) (.seq (.seq (.w4 90989249692902974 181908342760213538 141513750137083558 369654720764119738) (.w4 334608366403031030 334644655501676914 88883122283024989 94789599849023574)) (.seq (.w4 76212264144800198 211178703727561894 109285436711704642 150101567326463270) (.seq (.w4 203863803284886194 72272963179714214 252562599141248950 109574126163962122) (.w4 338123652020113930 281831272226692054 364723320809393934 53693016162502974)))))) (.seq (.seq (.seq (.seq (.w4 219487973608454 330390236857958418 47500339023649086 195138487053780546) (.w4 283946844358383014 143765786351310710 181626764718052674 199642352920630318)) (.seq (.w4 55385753070016046 17813503704762334 300690696967490234 288451659458354186) (.w4 238209660315177542 80048056766371474 224023147034122461 134619799351793921))) (.seq (.seq (.w4 266909997479821622 211326278921688494 227365855682565954 39908061178824258) (.w4 205131724870590070 70583980146100314 218497053129115958 334608066587592930)) (.seq (.w4 252562599141245434 165019500777380466 181768009005994574 199642352976990186) (.w4 164598044033750574 139692134266770018 203298912117917702 322087574371674378)))) (.seq (.seq (.seq (.w4 367369859255308982 218498088209419430 144330746195939850 252846006970287222) (.w4 53270953979486294 108297503732728238 153620017279860938 319689592154952838)) (.seq (.w4 46664555555791854 17807778678120670 160090583373779430 252562599205479686) (.w4 165019500777380466 203863798972748366 198094064590198438 164598043986956982))) (.seq (.seq (.w4 333516951899149970 105487177875132041 106618498063342346 233419388779695830) (.w4 238206537940015658 145739894936899446 128426314708488066 82826861692914890)) (.seq (.w4 114633916303607762 75931343242594206 68895005695608726 95633234441734810) (.seq (.w4 145596789780228558 115197712293370406 143770343183422810 203863287866269574) (.w4 194151945990643718 164878990721615398 114666687134341671 0))))))))
def a11 : List (Nat × Nat) := [(840,8855355965577313714240),(2664,318540687253346941818891385955072552870027),(1591,975559320321371588807082737803),(2288,2819569406136115845499094995058719),(2369,76775644901471438552694815),(932,1563321319475478503229878437391536476468531998836923654208),(1673,25513157770520720825833109298167158093480265677696473164939336),(814,5753826394266878544682450465594776918169985048)]
noncomputable def s12 := ReplayFast.carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s11,ReplayFast.get4 s11 0) p11).1 a11 = true := by
  simp only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : ReplayFast.Good4 f s11) : ReplayFast.Good4 f s12 := ReplayFast.splice4 h ok11

def p12 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 151935982178734497 4012493773281870 256043907490711078 112946878940777350) (.w4 165447176226932614 70867718516182022 235529175587819790 13022222878967334)) (.seq (.w4 69737742688388922 124486176194104478 229331752307591474 53552240028223382) (.w4 291259142080368630 194151770025828230 165019500777380466 181908342767424078))) (.seq (.seq (.w4 139686245907370566 203298912117917702 300688592676785206 194819874730875914) (.w4 68612375398522014 71004818405919382 106471119575812794 68612534296454462)) (.seq (.w4 133773446159338134 80751490593393178 89582317011012085 102529933948816002) (.w4 15837926127636702 21188239791561786 314902593511031818 140532427473879154)))) (.seq (.seq (.seq (.w4 300688592468643766 634046959000586 493824616629574 165019092679198018) (.w4 168539234885773578 80722631795119154 80752521382662094 23187319414260369)) (.seq (.w4 162482287181497177 87612005019583359 212305982284302254 137993814002436994) (.w4 62286451251682382 108300785240969718 141515992133603282 21188699596327990))) (.seq (.seq (.w4 244358753372410310 183599563369547654 181768009146499730 62277453160973862) (.w4 183176444835832171 181769581063115874 62277453160973862 94648071984421347)) (.seq (.w4 31462999904292010 331371461009149778 62285523532716514 145738705187443294) (.seq (.w4 55383150265307062 327257626261131718 163469880759619402 314904818460723446) (.w4 51018282330694566 15412741407835270 352395646404110 47217446671024134)))))) (.seq (.seq (.seq (.seq (.w4 195415452176942394 121533270352666778 150101567358439414 198094064455062570) (.w4 168539239197513222 96620548646704178 128430188850775590 288447708006648886)) (.seq (.w4 164600200230410866 4020885210114314 53977102478550226 158830070326961366) (.w4 165300610454063546 142501158821891866 209209723305532914 88880102806723306))) (.seq (.seq (.w4 187819166885152858 131107254790326810 134056643169159622 68613002420226714) (.w4 191480021040826278 131244938617882150 141514901177830074 375565257143558498)) (.seq (.w4 150101563038830962 181908347079431210 204005210764677702 72272963336081454) (.w4 369653217355702278 105485743519731347 93381988649601622 256039341923962802)))) (.seq (.seq (.seq (.w4 76072085007572638 162484095397332930 141090137405850738 97184155724487690) (.w4 15843401070644182 113902248416973022 323213492589235894 158832690362518398)) (.seq (.w4 109430696636254642 300689988355039774 198092264887098378 72274251672655366) (.w4 203866917113108854 194151945990643718 53550629372363478 164597528615133270))) (.seq (.seq (.w4 71006377514176882 136871378933352982 130818942264347806 162485882193775462) (.w4 28078810686366922 107594855826264566 252562599183977474 494567664193582)) (.seq (.w4 157138441869133298 214380062034956838 99961269712132586 158826595827385070) (.seq (.w4 113796122922523598 55101194213722310 168397093092393410 140532436146917238) (.w4 229335643655047174 238207001766727670 211722741158058 300688609612203498))))))) (.seq (.seq (.seq (.seq (.seq (.w4 318700375325219850 53550629365941354 144050868977606742 157138394638390414) (.w4 283943434159068206 369652049167716358 69176854484125215 83109895699763086)) (.seq (.w4 320257477200518186 198233002375450518 140531933524989438 97181402652020610) (.w4 103800561457734123 261570485573980578 109707240921043466 55109161328904094))) (.seq (.seq (.w4 184727275835951354 306174739073799306 90846729637921898 181770173809756130) (.w4 198094064451261106 72272988964721334 192182918119231974 203866917113108854)) (.seq (.w4 194151945990643718 17382464942834102 211722610212878 165019109856839146) (.w4 20242294829027910 75648816033499253 140108432477594594 135744797285976267)))) (.seq (.seq (.seq (.w4 37931903473358650 321665543503024082 160089015645970786 126417980547868938) (.w4 127018815319253774 187676930446659042 323206058225502406 140526912699172794)) (.seq (.w4 215012612573190 229337610821895658 238207001766727670 493305092051114) (.w4 55384997270062578 375558604153094890 91413343168434662 144334959449935574))) (.seq (.seq (.w4 341926003752899142 203300333593634054 91455464025694562 135750737225911469) (.w4 37933801848901450 158832072062341622 341926003684346578 53269145788679518)) (.seq (.w4 143770343183422810 238207001766731654 493305092051114 165019109856839154) (.seq (.w4 26252564594102642 375561597615018438 203299307136422478 252562599361842214) (.w4 70870702553540874 252562599230509326 118296063392688394 20628007621207302)))))) (.seq (.seq (.seq (.seq (.w4 160089694194831910 375565695129420350 150101563038830962 288445856965268526) (.w4 181906813776238078 131242628086960710 126558804149343890 93523933269790730)) (.seq (.w4 90576017900504998 238200365942901718 208049065338017442 17667191353706426) (.w4 37936087047673830 195279228953760350 291262243139687850 181626764718054410))) (.seq (.seq (.w4 168539239168414766 160089015560901682 142500909690557875 20909011067277918) (.w4 252562599153178034 48343449681069606 168538178303762754 195460467835212850)) (.seq (.w4 195274422885356125 291262243237336490 181626764718054410 181908347108660270) (.seq (.w4 308993791306858610 319830991036288842 321660466980266634 10209431558623650) (.w4 109429442366473566 26249231883116898 168538178303762754 48389792503895090))))) (.seq (.seq (.seq (.w4 245381770513288561 320117044630196218 89862361779210206 82968879109573062) (.w4 23434894261554342 217774365933930 26256683622535158 252562599169429958)) (.seq (.w4 165019500777380466 168538689395561038 203862626460177458 333481088846599846) (.w4 369653217367757286 54826989597196862 198093561979536970 142497747468387434))) (.seq (.seq (.w4 97187102136930222 20628007682017250 93527927393813226 218494965768192994) (.w4 143763677264811150 283946771375137242 126879834393871946 300689649078305342)) (.seq (.w4 165019500649454602 168397951907205710 288447708129202154 118295002372052478) (.seq (.w4 369653217398821938 209214718285090451 78745757985445691 209209233738635222) (.w4 79027572279806390 68611636614727838 71152573801892154 90886118715362302))))))))
def a12 : List (Nat × Nat) := [(1683,2698714156720098442362953807978709767469252747),(164,6085148766625154469077053853745193),(2138,34714812233596585479119192723120396245326321000489),(1656,3163355179175573758003539108902732494408198172366002782242),(574,49510799020790036663503301825845854093839233499146),(562,4320631143631941740287535852142732),(402,318523239229115564508431965558056457330695),(932,72543076101534551338647583),(1486,22499756566296433575842985438848051462234346555641747374342188),(645,142800270358442789285950318177708249836102123773995450523541245717673021098304560859136008475497604513814)]
noncomputable def s13 := ReplayFast.carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s12,ReplayFast.get4 s12 0) p12).1 a12 = true := by
  simp only [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : ReplayFast.Good4 f s12) : ReplayFast.Good4 f s13 := ReplayFast.splice4 h ok12

def p13 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 192177244657879573 151933117329249634 291256724058998258 194151769977724806) (.w4 375565257143558498 288447703801204906 153625145595729410 164877972802184362)) (.seq (.w4 181906813776236914 369653217399214662 93242762989577235 194855135294595930) (.w4 318983619858470978 238201538452851214 71147114848261794 311385818391021791))) (.seq (.seq (.w4 128425713435216518 108020340970294326 132507198508599270 141234457173891138) (.w4 56656805799073246 163476095489999606 252557737214544094 168397951907207794)) (.seq (.w4 288447708129202154 330245204568643070 164598044033749362 250447403968074322) (.w4 142219868637301530 161226004938166230 20340044083691926 494683609831578)))) (.seq (.seq (.seq (.w4 218499153398005766 184863739694743742 323635610625184898 160098980010590978) (.w4 330245204685162718 140536559170031698 375565257143558498 150101563038830962)) (.seq (.w4 203862626574603310 198094064590198438 181906813776238086 198415955129864774) (.w4 165582704043692581 301679291213746446 65094603861202850 144335182793080846))) (.seq (.seq (.w4 139686752676942418 95351742222895710 303222270968538474 252562685070090594) (.w4 165403884238741510 301258994230961602 181908347076284786 68612757666205622)) (.seq (.w4 109848395261479574 303504308780999082 301285468610567178 340268184911553989) (.seq (.w4 165550295100628085 340237866922877298 70443998685892878 82827810913718014) (.w4 139692241580656542 303222271037090226 303504308585963874 143770343239390726)))))) (.seq (.seq (.seq (.seq (.w4 165019728195297158 238201809230042786 194158646107115690 163475099061491087) (.w4 103517475995065066 117591018532969366 118011946686808530 69462714643844254)) (.seq (.w4 95211833740691350 160091824628506430 194151851322975102 53550629412208830) (.w4 128290886003658742 157144867003370698 168537723041682002 288443709478081586))) (.seq (.seq (.w4 203304555538615586 252562599236018610 205413593865627914 327181703184589906) (.w4 165019500744348253 303509647247609782 153616658844688738 135181588771219722)) (.seq (.w4 72980980115114338 280111379429789646 95492969585776350 90995378507286438) (.w4 109847836791871138 39618459850022723 113790384765830247 102533211169822114)))) (.seq (.seq (.seq (.w4 140809066284131418 254250100312969634 493133134758882 21182441593045010) (.w4 294362840012497050 340100732844975538 165019500570673266 204004536490463402)) (.seq (.w4 181908347108660778 160090583163801474 303509647247615058 4057483757035874) (.w4 90996804424115565 79448474794919962 84659863533692019 218502907162728466))) (.seq (.seq (.w4 283943893697500442 199783090465346606 79448474862031542 165442499167426095) (.w4 54537763415861374 633333807121910 84514311352944542 157137793314791578)) (.seq (.w4 21182682236260946 216812365099343523 218497053129116006 328275180379381410) (.seq (.w4 157133528221288658 203863390950855250 181908347108529830 327149177297242138) (.w4 300694906250529842 95596062789934090 280148254949445234 246052864325650970))))))) (.seq (.seq (.seq (.seq (.seq (.w4 338971289573721450 118574802253454838 23856990813096986 494675069437878) (.w4 84515436669370386 293656524061082946 150101567314004206 199642352976991274)) (.seq (.w4 109847836771291830 121953919420408162 153619957298564674 188104016641108234) (.w4 109848523875493226 212306712553366891 300974233519203530 75649288510573022))) (.seq (.seq (.w4 113647839070854782 54537763215968562 68330161589781158 633333730183070) (.w4 84515436669241310 84936523818009914 80440139965078582 70019591457279990)) (.seq (.w4 280142959489648550 4016071560728130 96626269556508198 150101567326457730) (.w4 204005210788009002 141517095943476778 303509647247607834 181668194061459810)))) (.seq (.seq (.seq (.w4 194853146511484497 114358407076187298 158826892349475710 141653117416049622) (.w4 338552792379232710 168397440812653170 164598044033748854 109854412264773286)) (.seq (.w4 90998067188539746 337140366557880695 96063066117179302 72978613457197682) (.w4 91024747364944946 252845895229974101 113929911057713606 68615811307472538))) (.seq (.seq (.w4 282108301851559846 250583315116005234 3871108008710134 153617745385301170) (.w4 165019500502393206 204005210800459946 72977939114431998 300694906250529842)) (.seq (.w4 181626214859349002 118298661682875594 164878990794369458 285597096613320338) (.seq (.w4 113792205781404254 103515912572046774 158826892126922378 27373942002878982) (.w4 278881686343847866 252562599366565858 168397440812653170 164598044033748854)))))) (.seq (.seq (.seq (.seq (.w4 369655815768708774 68894713752625123 96055507207005550 204005210853018118) (.w4 79483921160013850 54263190215534717 182896013307217386 55389236135133954)) (.seq (.w4 287179533019845062 165019500596892198 181908347107086506 300694906250529842) (.w4 181626214859349002 118298661682875594 164878990794369458 83916152631531154))) (.seq (.seq (.w4 69178920204044526 95669217638942622 218502898572790117 330532323080212750) (.w4 128425876863652294 147001730523008394 72975740041499690 204005043410117034)) (.seq (.w4 139268547420034722 150101554464623906 203300097413943886 252562599273114034) (.seq (.w4 353607991669926154 112243195896865366 362900257498139738 276340242460778562) (.w4 157137776009612794 242985358933297754 355575366805164038 189789539049741126))))) (.seq (.seq (.seq (.w4 75791718297178710 276379021716558094 247350982736682633 104920615864437714) (.w4 98871206083496878 69459437564923942 48494963550922642 69319516157187190)) (.seq (.w4 365285836836243322 202317280136602210 91137803913728606 194433635627241422) (.w4 199360731966935046 75791430388095490 80997055428890894 165161234679531430))) (.seq (.seq (.w4 252558450341646234 276342944050778706 361351104615912710 202455135781333202) (.w4 202487171629651486 165019500756931165 298127977041957134 12878521946145366)) (.seq (.w4 60414984630633438 210052709274551994 15271870827004322 345864291145416714) (.seq (.w4 202458417002913006 104924786182784110 144330582979579878 95496469855802906) (.w4 165022202293192614 150104238803588370 153617281511526302 97749394))))))))
def a13 : List (Nat × Nat) := [(1821,124527218453945567354691723),(2324,329432215297281831663322562226147764084875),(281,6369137167629134723148577732206634),(1990,323985703300584544608479113361276212961310),(564,21376769850794985680958193766898776698150924148766),(679,322534597134849923568549330237107041197405544542986270),(1692,1080976067197993024),(1963,175868340323832690819826812145952833435092562490228767),(2512,2832537682061686195116030031195467623506075679),(795,47318189698414691662353099902807142888118956539910),(745,3855419011930690205247109037240817230831397346409532348226942597322165004421856223257)]
noncomputable def s14 := ReplayFast.carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s13,ReplayFast.get4 s13 0) p13).1 a13 = true := by
  simp only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : ReplayFast.Good4 f s13) : ReplayFast.Good4 f s14 := ReplayFast.splice4 h ok13

def p14 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 160091528064340189 165579190553747118 111924690762797642 15270028501255926) (.w4 162481737403400610 142640779592274470 252558475929521062 144330582986920306)) (.seq (.w4 153619261513078306 160091528108116370 249143741909245614 36386720493414430) (.w4 298152530484439071 354733828013500446 153623401857223590 157137776113158546))) (.seq (.seq (.w4 144331334592303698 140672898643072546 6270547244392111 153617608057491342) (.w4 6412637577619554 150101326897152038 1377969526869918 40466913770148445)) (.seq (.w4 165577893770108266 306034121680556046 50032506000579226 40604163678216382) (.w4 206391567475474862 168399859010574842 363315245680633474 300689962718138450)))) (.seq (.seq (.seq (.w4 194433128841286002 68330694235723298 73819726912101114 245668137223262010) (.w4 165161234502062666 238203978059684874 298119829465803018 53418786913850430)) (.seq (.w4 207940105180479498 163466900144202282 160092734919090242 199360731927875558) (.w4 242985358938938182 189792210500391510 164733395629838506 189367343648674062))) (.seq (.seq (.w4 298152672161334767 199214685921017862 774534273013282 186125639785194026) (.w4 222163224426912538 40322920378343530 157137776113160802 199360731915948626)) (.seq (.w4 189366978692318806 14988772580034031 21462937296896530 297739255504371722) (.seq (.w4 199077466030809546 39758506002290206 263541506349899883 12745274831605754) (.w4 215308981573398 348122318779781726 10063944017577358 160091077248750118)))))) (.seq (.seq (.seq (.seq (.w4 165019500560981002 199218319386808490 189366978689045066 3176151135916078) (.w4 136278632809177370 109427475561780686 315783942258495438 266777545273184805)) (.seq (.w4 244118624674452062 53418786764956358 86347137275728094 157137775948532114) (.w4 134899728222588826 122375650840217494 355575366843959550 165161234502064966))) (.seq (.seq (.w4 57073344487693322 75828100883354086 160093147351425089 297589601768382146) (.w4 163466797023694550 39764639030383202 233985362390353018 168399859020800602)) (.seq (.w4 147001726396859126 161214958320420970 143209570730183070 199079110929486194) (.w4 68330896198014494 68895186129984250 165019732584638330 150104238803588370)))) (.seq (.seq (.seq (.w4 86670389408240902 278037824234656293 278066462923622386 247350982787407313) (.w4 207387939783379922 298157856036952638 357132288398007478 67348512482862894)) (.seq (.w4 165448065200751670 142358750564525414 150101567326460938 199219990132626006) (.w4 365324221066712610 199363751148464337 107886539054874910 165299347953879226))) (.seq (.seq (.w4 15837419236430046 353614160431359822 278031794111451686 157137776021018978) (.w4 113648367480934298 242985358925564042 355575366791663622 233982377447333102)) (.seq (.w4 98875582611789206 202312254846864218 86633100370321538 252558003589943894) (.seq (.w4 164878995021694542 98914550895154438 217095923149507509 145596619049995978) (.w4 106753836748050274 366694307002917962 68893472480497614 202313088182593402))))))) (.seq (.seq (.seq (.seq (.seq (.w4 82096331760799638 326902285419744262 165438972761417793 366696514827527242) (.w4 165580672395315182 234261838045843826 68332283363789982 68893472438033146)) (.seq (.w4 139687749184857978 86633100370321538 165019745394167978 369654720705926406) (.w4 347421298567973627 252558110844594066 165443001536549234 39479539252110995))) (.seq (.seq (.w4 17241160801784226 21040265462481330 298159943594482870 165019500560981002) (.w4 369652061933343310 237607640186295558 64251600633143870 53550629412218054)) (.seq (.w4 10914729692173482 36532255404000654 71435375832401442 94931694679297942) (.w4 145458196585974406 263535995815268178 270858734682711382 145744494759448122)))) (.seq (.seq (.seq (.w4 233984026714901242 300689906716188802 140531413823328230 93244670042117526) (.w4 242985358929102986 137151154244882438 164740727316481958 252558463174513234)) (.seq (.w4 369654282573779114 112773865882192286 141657129000962946 347701042631092170) (.w4 336855184973168822 298157413673936698 15978156724782970 353187704534408966))) (.seq (.seq (.w4 157137776157987086 113652671005659034 80998829263751062 165022202293192614) (.w4 150104238803588370 147000459101800862 164738283201830126 369654282573779534)) (.seq (.w4 165297406493756575 78464283033408010 363455055580958942 206532468234592522) (.seq (.w4 233976162438026982 309135032378532298 363740924204884810 165579388116208798) (.w4 194433635627245922 245663369930937882 242985358925564506 189792210500391510)))))) (.seq (.seq (.seq (.seq (.w4 46516383607492778 260579945787888206 238203978264154698 367966429123611807) (.w4 317860756656560634 157842081944109826 363317294705740854 157142582189035602)) (.seq (.w4 199360585883521614 68895186064312986 165019732584638330 150104238803588370) (.w4 260621925015426310 125891867415224385 25376800486134214 3173373365520182))) (.seq (.seq (.w4 271526701988512334 105205063031529886 298159165889515438 125611470508859490) (.w4 290553346063929950 165019500662820814 57075135534796806 368279085585207782)) (.seq (.w4 151929166051745029 202310622819589726 92395791223035350 216105714333849398) (.seq (.w4 189930126127467210 68332167409507586 144331334605937402 165019285856001034) (.w4 145598710725152642 292674826757967346 368244627215554358 157137776021018978))))) (.seq (.seq (.seq (.w4 93245735251809822 144333709633064698 73826500016541142 165022202293192614) (.w4 150104238803588370 50315393701318554 161219845977608778 10775820959323398)) (.seq (.w4 783142203884018 222154900634533898 17558232227315866 502556401412033) (.w4 186134972748862046 298157929085737138 252562599075709426 199219990151893362))) (.seq (.seq (.w4 164875709222557218 369652066231846294 17561286124049670 216112676371630365) (.w4 17526703096138750 139693195105339374 82686120067932514 80998829263751062)) (.seq (.w4 140528635128777118 68894941363506758 189789539125110650 57073632345920086) (.seq (.w4 164878995110171110 129173110891549958 305620890154508569 129131131702674166) (.w4 143208101874566266 199359056897970546 120291482 0))))))))
def a14 : List (Nat × Nat) := [(2567,18943791114687430617993645228009168901),(9,212291583241025991774078124582848633684831229274178096583091011590),(2225,993173856146595746091302626763067352511140635569392164868),(2243,10345123313935436303777987078611098),(615,4868360198960485213771209837641759),(2612,1806548215890622270978613446759908544432283652),(2605,63664174420550318793735358258935739309012131259923564481373270230169982840712057620316224),(2322,1020139064493278324732644769932),(1851,4868360198961001722605273705087007),(2064,71118464695408959512294383532303253548),(917,104501592865941970036744520531844971169183166750377386072831549471)]
noncomputable def s15 := ReplayFast.carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s14,ReplayFast.get4 s14 0) p14).1 a14 = true := by
  simp only [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : ReplayFast.Good4 f s14) : ReplayFast.Good4 f s15 := ReplayFast.splice4 h ok14

def p15 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 260580379628080725 238203978073444938 301816591558617354 298159509473140242) (.w4 194433635627242162 68895186181230598 189789539125110650 5422974119514710)) (.seq (.w4 301851042621100618 50037226092831501 228637260617949578 144330582979580174) (.w4 137151154269919746 164740727316481958 252558463174513234 122409770010480810))) (.seq (.seq (.w4 241999333276451337 59039945655124674 297730171648410326 199360731966939594) (.w4 20759580596961434 140106650074519723 264101862023171194 290981537068421102)) (.seq (.w4 195560733879371298 138001149812740698 206397829789847602 298159509751928550) (.w4 157137776034781982 234265523159897494 317437590538750146 245668137223260210)))) (.seq (.seq (.seq (.w4 145735410806230938 26251619751628674 93247453109356526 165160470070495126) (.w4 150102323329568774 309311594061566546 358109534897115657 37651558396793334)) (.seq (.w4 365714290117119918 157141113347573282 164874768751333326 140396925587887366) (.w4 23750175029138406 165440604919375813 50033811345834658 309276195018314922))) (.seq (.seq (.w4 109427475538316694 199218946467504482 68330896241138178 252557827496418042) (.w4 86628960071652626 164741182402003098 129133914974529802 286053881291575170)) (.seq (.w4 242148334176768418 34974045410231254 304353904572170250 165019754160522258) (.seq (.w4 57069217069864474 298153024072647786 161222500415508850 108160858603491878) (.w4 132684710418910906 165447726171101977 190778889050984122 125891867415222270)))))) (.seq (.seq (.seq (.seq (.w4 144331330303889382 189367279316701670 260013624434529583 153614979343787082) (.w4 20626698831856338 190774551015399550 234262538285155434 199218710231327074)) (.seq (.w4 134899405968710914 80998829263751062 68893253555915166 189789539125110650) (.w4 140530962940629590 260580379628077210 238203978073444938 370036686004627722))) (.seq (.seq (.w4 160093739941563074 210618696034354686 137998156248585678 308575209010303026) (.w4 164877307069795290 308608426296415494 308571931860606845 233976089446909582)) (.seq (.w4 309135032328331722 46514554082365710 129129289255298730 260580379579975254) (.w4 68330153069842234 199221411858687866 252562599204689434 165019500560979218)))) (.seq (.seq (.seq (.w4 189367330866008654 144332228149975666 26820522575698759 140667603133206750) (.w4 252555478339094050 153619549276148082 17663264870208098 247067334572835578)) (.seq (.w4 162490417547643946 369370174612766742 157137698648949154 96620604476428882) (.w4 112917923397570830 162485882141870946 14714160678639966 140536413160407490))) (.seq (.seq (.w4 165585362648894138 64952224861628682 228489174446188758 145876053856289682) (.w4 100420177333785178 109569093566665206 256072678596614890 369367829859733922)) (.seq (.w4 53271164694889430 15130141171451086 189931032640159750 165160023321284978) (.seq (.w4 36385693806035230 160099976321372430 300688592612168230 164878372227324938) (.w4 238203978264154086 345591697009381402 633325152306558 28225204702092418))))))) (.seq (.seq (.seq (.seq (.seq (.w4 124205087840079790 363178137551969814 264658064624518154 192744678411670114) (.w4 275498029467768186 96618504332975442 252562599181356290 164879003603767270)) (.seq (.w4 143345536723129606 143770613694273194 341049539406270390 201612600592368046) (.w4 283385840210477062 27095799920797258 276061469049950478 143207234221838046))) (.seq (.seq (.w4 144330582986920306 189791493240327366 68894803842241110 150102761369438114) (.w4 224163549675853062 125611857123023369 165444831282793822 153625944343652598)) (.seq (.w4 115057271285551078 165161234561699830 68752365523504466 252558003626382966) (.w4 368984289126322258 4585085956325413 143208101938929946 140530962859102578)))) (.seq (.seq (.seq (.w4 189366776700669958 184164745573797790 344602262315802466 6404270872135374) (.w4 4582989118145282 139408751441062002 140667160654843886 147011424110187098)) (.seq (.w4 150100935966265334 252559201885818854 234679850156982311 143486505810468042) (.w4 143208101827912254 27096250891964786 238031690851881562 198231112522730538))) (.seq (.seq (.w4 282673644230481538 76641305653872818 182470790241396958 139408395892228554) (.w4 203862540408791614 119418166279473462 27094056073889950 145034433660657246)) (.seq (.w4 124205143574122214 363599521125305918 364444774947167506 42855280428519318) (.seq (.w4 163477710247757518 363740924286799850 93525092775045366 130541440142483810) (.w4 116462352589326270 95494515576212702 68752365554174070 229054649797514870)))))) (.seq (.seq (.seq (.seq (.w4 157138446069603142 165019075365638150 369654720705926406 143622888231567399) (.w4 291121583011472242 182336542615602798 178390232003187770 23434258599575590)) (.seq (.w4 165307297596375222 134197647009189914 261845402179414110 160089720124805726) (.w4 368947610292129122 165584494937703534 165019500560982370 115057271289090638))) (.seq (.seq (.w4 243128497314271222 68189398379728510 135322898355129582 68894477396937370) (.w4 229056492336777122 165160023344356362 238203978264156998 9929571659585763)) (.seq (.w4 364308010460579578 344878372708615938 364591318361801158 364300103151977114) (.seq (.w4 153618647436431910 165297865873237578 243550675486577094 121535641161506146) (.w4 224128897746931410 300689558960279634 164879003603767270 203862626441303446))))) (.seq (.seq (.seq (.w4 189791493240327366 95492711679988310 115901124980181958 68752365575802094) (.w4 68189398436349886 118854924252155314 204145900939184046 238203978059684678)) (.seq (.w4 358919695958875146 368529653801096746 62137656588052618 165019500662821474) (.w4 165438036437700778 240707343774847526 25263700066114038 140533397952070062))) (.seq (.seq (.w4 151897951244452126 140667602864768954 25122447125715334 229934920477642626) (.w4 46800903787061089 346602681873409658 25263700062446453 229905263585591726)) (.seq (.w4 161216006369382994 298157057191642130 319375562588361074 43558731741337126) (.seq (.w4 34832547696017418 161787395836150762 25122447125716930 10063943899353458) (.w4 253543431092408870 43598374106898370 0 0))))))))
def a15 : List (Nat × Nat) := [(942,1257824158270062271923872080045),(1745,594282250849564999313896505375),(911,594282249705866866743904305183),(2573,104502195400277266234047081176966863458818133769734485163538505759),(1633,3337736438012698595461503904716703562952753209168194911119350955639008620208202827431068819308548),(178,53217168506661296338775050239731663932657172453563138853103141093030865344324945760600070),(309,14522716767890057442393578955573980768036688796651871546438425861303910414)]
noncomputable def s16 := ReplayFast.carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s15,ReplayFast.get4 s15 0) p15).1 a15 = true := by
  simp only [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : ReplayFast.Good4 f s15) : ReplayFast.Good4 f s16 := ReplayFast.splice4 h ok15

def p16 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 15551713654670549 7529844335515982 86353450806214662 140531418118295454) (.w4 10067650339474122 103375126751842574 214986182514674674 34832547695624922)) (.seq (.w4 7252918009791462 109709830736124238 229899139231194802 113933218264850714) (.w4 165438036491176054 10063943881402362 165019500570677798 141233623918514046))) (.seq (.seq (.w4 192751043520171466 117166143299063802 161223969195761730 164878342166351422) (.w4 193024976549514710 68752365556013386 229054632617645686 150102323329571654)) (.seq (.w4 369651898807816790 285456702599927046 179234755824650082 10067779185612142) (.w4 227788613759995898 300690529667057650 144331330303889382 189791493240327366)))) (.seq (.seq (.seq (.w4 68894537542603350 150102761369438114 153622465514380298 290599010035111174) (.w4 157141113370907233 325777021195326034 2331267616154421 354869596401239294)) (.seq (.w4 143211228657157898 189791493240328170 139542377249440490 242279592667948907) (.w4 145879451450024106 288304084527946506 325741364356255102 143205443187049526))) (.seq (.seq (.w4 143345536532550002 137152236621597894 204145900938921894 164874768728788866) (.w4 229054349092262374 165160023344356362 224555546032051462 58759329799412426)) (.seq (.w4 56937357093569846 145878609460003962 316734160804323086 144331330303889382) (.seq (.w4 189791493240328170 68752365574099542 252558003626382966 164874768728788866) (.w4 119530979059765734 133493216524965178 143766855625150006 139409104640447803)))))) (.seq (.seq (.seq (.seq (.w4 231873282319785958 56937563405885482 91696308530783274 359655864839504906) (.w4 141371608359309862 143209570742247490 140531413830668658 189791493239934982)) (.seq (.w4 124626707505418838 68893803124033790 150102761369438114 189366205594934282) (.w4 238201774731766026 362337289409502022 58766648305190194 360076870421382454))) (.seq (.seq (.w4 191196136521410434 20618843168645122 36531319269426282 195982001421095366) (.w4 270999742813900810 86203891425812066 139685533023539094 165019500560982370)) (.seq (.w4 115057271289090638 165161234561699830 115901124965894454 202312237666471150) (.w4 252558003665049258 238203978039366118 145882941963217162 165588918930969182)))) (.seq (.seq (.seq (.w4 133919771277594166 165019500560981002 143345536518656590 15978624920524458) (.w4 369123089608544526 282504122928668673 56937593616015110 297453060626649698)) (.seq (.w4 39769342019305654 144331330303889382 189791493240328170 68752365556535894) (.w4 204144307745658486 26669902454919066 189366776690315750 306457910607128583))) (.seq (.seq (.w4 246370072263459406 160089002809960002 15984706639309050 165019500560978190) (.w4 143766855624232966 135324135374526830 202312237666471382 4863150806865578)) (.seq (.w4 164878887630209782 66509597212644614 56929999877120230 365008296276559395) (.seq (.w4 124205259591323566 125612303744307034 56929999968477018 263817475100181626) (.w4 208508874874228094 143208101845076954 150101563038830962 143766855624232966))))))) (.seq (.seq (.seq (.seq (.seq (.w4 206008177395962342 299138186651314153 67353868526100762 304065080942986982) (.w4 141235629662045927 279578811208634418 62140650086799478 108019546467014350)) (.seq (.w4 143206190577158134 120545195789062122 124629331775521898 68752365574098258) (.w4 304065081096083062 252560413046805090 161219833194943762 189367086066766414))) (.seq (.seq (.w4 182193274096553990 134197294975225906 165444908449205746 125894568878352502) (.w4 189930293617566146 164879003603767270 140390032077033478 205974302849568098)) (.seq (.w4 68895130272730582 229056492336777122 165160023344356362 14251409260351974) (.w4 305198690466862686 15100623033538494 254664921172871010 186412487903614558)))) (.seq (.seq (.seq (.w4 213856774949773794 362337289338064794 25966094574231538 28078182535627454) (.w4 96906490404340742 634102765261218 201466777598362042 316879768668935778)) (.seq (.w4 109709830980703850 213855065341501462 68893854686581326 128006975697651618) (.w4 229054649942740350 39763380744297482 157137853337506342 360117084311851014))) (.seq (.seq (.w4 179097432623227961 132650131844305874 140249217231163314 119560875254943178) (.w4 133493216677797410 120547944513998390 4856257580306326 161218368608216114)) (.seq (.w4 124626600109608510 68752365574098258 229053773622480886 300690048588912298) (.seq (.w4 157137776054705162 165160023321154130 140537663076242694 266629441662521351) (.w4 113789001819818866 266668663413476026 15840365617287389 26819062382661534)))))) (.seq (.seq (.seq (.seq (.w4 165443040188243354 356980693033092138 153615271337994414 296182050792214502) (.w4 5283447803021206 304344833602822426 206819818810709530 202312237666470450)) (.seq (.w4 160093924712580686 191618409215368874 109290186769634850 165022154874231258) (.w4 96623142824644598 210334270232404322 165160023302018946 189936521502332166))) (.seq (.seq (.w4 120550056852429426 300696825898797038 242985358929106818 189929645233738314) (.w4 150102323329569366 369654282573779538 138277749952522415 222581223459983962)) (.seq (.w4 293519252848840926 140667555883843802 163466917316854894 165579388116215982) (.seq (.w4 113790548013682662 96620548706863006 304344833757618530 298152530327574042) (.w4 15270264632843034 143772430358611814 224692427572189058 165161238878556166))))) (.seq (.seq (.seq (.w4 238203978066235562 71432673416423690 241858531375384978 136449446822351454) (.w4 133772900564144582 143204739091865258 150103981179212374 213079809924106)) (.seq (.w4 304344833659707618 199218710251640346 206818126623609418 263506606394380334) (.w4 193342572246799746 61151454583915857 61046756077143750 39477301450572757))) (.seq (.seq (.w4 241155629826377394 356422733833510962 192744442164743378 143211207108792318) (.w4 5283503542178390 296182050746468046 297730167409672626 199082465145848802)) (.seq (.w4 163466917130475038 193309024223568154 143768380431473438 189367318076526762) (.seq (.w4 145878561046761514 145738108220807898 11611286424883242 201045342510711906) (.w4 186414021078746822 173774006 0 0))))))))
def a16 : List (Nat × Nat) := [(51,9087153402998815994100536128569408),(1358,9939554350024253004784142483013786),(2048,1143933673991647923941664202894),(1025,72544219768141923939254303),(1894,407090230970346413112763559065298737296352770165112872),(2603,42207857077798797768220546712214175775),(2524,209823426814166986934378414115512619524444682548038911052460326984),(1373,154147450948359176561713345),(452,4255755223106396023864403465952401835023003794289675245171510546448678033447169235531141331886111),(1374,381662021816799830831392257035060058154777990299877380),(1325,48010560185753264543073124353023890340736674535250093503664691304866395668334927656970210325479564643749416614187504199594988829418675355659)]
noncomputable def s17 := ReplayFast.carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s16,ReplayFast.get4 s16 0) p16).1 a16 = true := by
  simp only [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : ReplayFast.Good4 f s16) : ReplayFast.Good4 f s17 := ReplayFast.splice4 h ok16

def p17 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 165305030027189429 144049271193800686 193454490451642130 140530752387613714) (.w4 210334270271198534 58759209210813214 296182050746468046 297730167409672626)) (.seq (.w4 189791918371835094 199082465145847870 168399511033157150 298157357695176750) (.w4 211743938693372698 224692427604169074 189366871318533398 137715795254811658))) (.seq (.seq (.w4 2150300208533182 27659948041634362 165441713168515078 168399511033155262) (.w4 143768380431473438 68613706933146186 144332756263573338 252562599205081258)) (.seq (.w4 27697370242427146 186272875695900281 199221274365074614 45635924882032262) (.w4 143487360764020330 186410327615542338 165297024089133066 144050701425250130)))) (.seq (.seq (.seq (.w4 36668019479088934 199079025030139878 61292484001207838 45959828706887470) (.w4 115624932687546046 145739461181638550 157142504789180718 132790869177341474)) (.seq (.w4 244255050185905910 164737617582693146 210334270271199474 150100936017122582) (.w4 369654720764121686 263497166175671558 120550882398901642 71566415278573970))) (.seq (.seq (.w4 141240912543551410 366414498474171234 82685372692891558 244251996435716570) (.w4 189791952894235314 224692427552395858 210334270271195798 165160023302018946)) (.seq (.w4 139689226601698566 252562599141248950 103235583393376522 161782035699014378) (.seq (.w4 9922089600752766 298163521117422838 165019500662826902 153616645897262626) (.w4 26818628497876887 212584678520587306 293650219005444774 356563896556262458)))))) (.seq (.seq (.seq (.seq (.w4 113792334720209166 210758647501885358 54962307882355350 120550056843252166) (.w4 82975630765393902 232852272832645030 143203729777825398 224692427552395854)) (.seq (.w4 211745970123115158 189932948008145066 358851189966703290 112806141452554461) (.w4 145876466248122818 5278324010330062 165019500707644662 210334270249570202))) (.seq (.seq (.w4 50318683693848450 252557827551859274 62562394310382870 238203978264154722) (.w4 103798533010456862 140667602900030042 354035715565750142 143209570604097818)) (.seq (.w4 199077564741390706 210334270249571874 224692427471132546 165161238878556166) (.w4 153620021722419370 56552566900200710 108161645663430865 300690332157281862)))) (.seq (.seq (.seq (.w4 164879003603767270 252557827551859274 369651593901708566 202989434981389574) (.w4 103797052391755654 68339262685907082 68752344074094502 67349062347461214)) (.seq (.w4 362619753167652734 140388275368430946 358815215224694594 165019500604363362) (.w4 113793116403995214 144332756282574750 189931019567829162 300688592496302706))) (.seq (.seq (.w4 358856593225620490 276200072023316957 137716680273267386 252564575066457142) (.w4 150101567326457830 233029453037638230 357266424445606361 7534413426304954)) (.seq (.w4 161782379565222750 113365191610010006 106894325360827834 48072772381778154) (.seq (.w4 211834241614090 47359601498718222 179375489017513286 143205082575344610) (.w4 164739305485046354 54962071659154594 358813583336083910 191620509288303254))))))) (.seq (.seq (.seq (.seq (.seq (.w4 144330875100272514 252562599228150358 369654282573779534 130113913849489582) (.w4 315050576645392698 211747980184194402 189367330866008070 252562599141251698)) (.seq (.w4 36672983314835722 232856486062002782 157141113224370974 101654762510160042) (.w4 39481192814545766 62277457467999174 246646500775891550 264798651832669942))) (.seq (.seq (.w4 315045504101063130 293653062287951170 10069840905447022 143768380337492238) (.w4 95356505429448218 68613706830777170 165160023364802394 109989295821626378)) (.seq (.w4 263496070913528358 358678712696116618 68756574580181302 315047041915755878) (.w4 10065361151397218 358814674102984362 164883143895885998 68613706830780658)))) (.seq (.seq (.seq (.w4 150100936017123162 369654720660443734 158790021027534102 97180041086175162) (.w4 67347773990045682 139686327475972326 316167001807458206 307724053777285274)) (.seq (.w4 199362102153773338 297730167367343114 161219846086398546 141661551929562374) (.w4 138282586322700106 165299347898437674 293512324926347446 9931641859670234))) (.seq (.seq (.w4 317436877709844834 140532801015318574 142361001078751386 161219845977605526) (.w4 199362102153775802 66639975992066278 494512074326026 157138441783288266)) (.seq (.w4 189932097604228638 150100936017121270 252560692262146646 120551366483749130) (.seq (.w4 82683521512442258 189793679471085462 224692427615703634 165161238878556166) (.w4 238203978264154282 143486162268094695 295348629528971978 368382431243473350)))))) (.seq (.seq (.seq (.seq (.w4 199077972742967902 165019745484084766 5422656196516874 40326317719881302) (.w4 368421339163726434 25974912087557785 138275387840991834 286057477182656562)) (.seq (.w4 273525411092172550 298158543116502946 189931032534127282 165160023321284978) (.w4 189367343664272930 119521976749592618 307724620806032722 194855345624911274))) (.seq (.seq (.w4 202316373928516246 353744838901964382 492969939370422 326731126609608710) (.w4 126312559541035162 143206186296608754 5423429394175514 191617820921369162)) (.seq (.w4 145597619814597754 73685762795834718 161219081631762334 189932097584695994) (.seq (.w4 144332756366725710 252559201885950122 253363328279718154 25404480300580922) (.w4 313212034379219258 199214715797840610 314233368739649058 314201328369074793))))) (.seq (.seq (.seq (.w4 153626210716290766 165019500560982370 317438432378557006 211745970123114542) (.w4 252557827551858586 142360550207853846 96621205795177594 8103686533879046)) (.seq (.w4 194857286961375463 245487599397308330 161780399397734330 316312352098291934) (.w4 310826132548420034 206960783916999222 25404183967504546 10626202223575570))) (.seq (.seq (.w4 497570030626406 168401503705563146 296191130530545894 165019500707650330) (.w4 199360731966935030 211745970123115002 164875709222555522 144333151377098134)) (.seq (.w4 150101571651968010 96621205795177594 89907351640413446 368383006549812049) (.seq (.w4 69175011902038370 150101571609499310 252560692262671622 97184120504035594) (.w4 292659938 0 0 0))))))))
def a17 : List (Nat × Nat) := [(943,1262775918427248830668942614718),(417,25913420898782425611355124210035133651786392384232014316060676),(2512,345766765201637395601815560944600979300383),(686,594264114711768002883710615583),(1451,166236229475110854948176010),(638,5152326294375034010043546717388831),(2617,5152326307069013514529373061382175),(2232,415044084440144311166826018199500974450891520607671792494099641670780669919485981)]
noncomputable def s18 := ReplayFast.carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s17,ReplayFast.get4 s17 0) p17).1 a17 = true := by
  simp only [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : ReplayFast.Good4 f s17) : ReplayFast.Good4 f s18 := ReplayFast.splice4 h ok17

def p18 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 300690332120590145 164879003603767270 252557827551859274 40325871150241046) (.w4 89863834960073314 189373571656782374 78183700532140658 75516896236214002)) (.seq (.w4 190916598667223794 139833790854274394 108307472427193738 67485680962179678) (.w4 71427954317529138 62567402219178386 165580397729747494 164878763116011874))) (.seq (.seq (.w4 165019732599182662 83107838491692222 204282575450345090 73679023944699778) (.w4 140532844096980894 189932947988748530 238203978059682390 58195704249690378)) (.seq (.w4 184445328307062570 224275330500334090 157134558959178230 141235118448775762) (.w4 37827544487627694 37792703660493085 142499917704529906 145878618227675738)))) (.seq (.seq (.seq (.w4 136450902867513950 133779020913643198 137012315175717926 106188971338172318) (.w4 57069217074579374 61298630230217190 25412155407009582 63270587019364030)) (.seq (.w4 157139481263407118 68752365533599262 165022154874230390 224692427615703030) (.w4 189366871318533398 107601181144226826 36240760129620979 302661017542398454))) (.seq (.seq (.w4 26252388597958642 21471952634974138 220185014123036974 68893803075015206) (.w4 25405962096543650 68328065817313810 304349957774442506 189791952945224442)) (.seq (.w4 211743938693370226 5424477308392986 224692427568645718 150101571651968010) (.seq (.w4 216534226387703046 256040110670941310 112521930788249246 112558059840409474) (.w4 7530441330728445 151926125293933682 140669754795959006 40045594469273574)))))) (.seq (.seq (.seq (.seq (.w4 103234094010631283 247347358003300454 105347054577848842 144050727251939154) (.w4 354313733085004058 157138544904577306 199218302254518170 69881199060915746)) (.seq (.w4 137011417489934494 106189448079542174 5422656246974382 145739465459569226) (.w4 211743633698918350 71570791860998314 252562599150553802 141239554054662410))) (.seq (.seq (.w4 140245330207378350 86353017014526414 161219588375383966 179375394397818830) (.w4 47498921671197206 47076696342069514 189367326600929434 247349161674966359)) (.seq (.w4 68894434474396258 354449462707164542 190916577186356582 322788024759165690) (.w4 97182489275598166 143769192084604914 261285231138379290 101966679052980818)))) (.seq (.seq (.seq (.w4 98731529338817698 139688191402118090 210334270212219710 164738150009999258) (.w4 109427741732575474 150102993233846626 189366978774110806 37933800864065802)) (.seq (.w4 252560877109710526 150101567326457830 47052658572989702 23019540817184610) (.w4 365430358322648122 160090570213360210 143768380347190006 161216534647871002))) (.seq (.seq (.w4 313922417570026058 211745970123116114 150101571651967218 189367322270698170) (.w4 300689631850207858 318104922392697866 300688656871001442 204282575401588610)) (.seq (.w4 189366871318532102 369654720705926422 165438036732316407 93522863683346842) (.seq (.w4 168398578896668582 224692427564847078 150101571651968010 158793791963337254) (.w4 635442582854370 15834417061892318 182195242421522334 160091077085567090))))))) (.seq (.seq (.seq (.seq (.seq (.w4 157137776021022386 165022678888812534 68611774284238722 5422682023728986) (.w4 252560279922345558 39762921196819734 189367210619372134 194014708924194051)) (.seq (.w4 97188459445032318 71426906143528198 145460235558292834 924197784326142) (.w4 25971557884559846 312092834621358086 292670408408508078 97184121285837546))) (.seq (.seq (.w4 21611178200074642 185424653979944042 57073039540951834 96621205933326490) (.w4 165019500707647362 199219990132101710 114778278822483490 210334270271196754)) (.seq (.w4 204282575401588610 189366871318532102 369654720705926422 17673715415160351) (.w4 76635211134865102 106757783927199018 153619605069301990 253261403130102218)))) (.seq (.seq (.seq (.w4 158826565614633626 2888058613727238 298159904817750214 160089720081420978) (.w4 252557741545039158 191618671132086642 4997600508973046 298120521000882762)) (.seq (.w4 161224415822816050 232711170061700130 165019500581824846 199359039742874190) (.w4 128989638345560650 204282575436056890 68611774326968402 224691688881330010))) (.seq (.seq (.w4 150101571651968010 44693460934563078 9926316125528326 168401503935338970) (.w4 153625858444304134 150101567326460938 46519823856506182 141516571937407118)) (.seq (.w4 158833334631180191 2888058552258378 317864716568700766 105206158202438402) (.seq (.w4 356842347808236738 165019500662820790 191619130679693902 147005334032027638) (.w4 133774322151396614 91551924568499395 295904106258173962 68754714926712742)))))) (.seq (.seq (.seq (.seq (.w4 136450894232226734 120544104859637366 168399859010578262 348255729125232910) (.w4 331089861533304406 122234956177149658 165019500560977870 128988818103670086)) (.seq (.w4 204282575423082294 5000469430085718 164878453744930066 210334270253634122) (.w4 189932948063590274 191655053786157654 143205082373236381 140532161154978162))) (.seq (.seq (.w4 302377906343281095 126315420000130434 115900124378236918 68756578875156378) (.w4 189368464814450798 210334270232399846 367370915759985942 145879043245411198)) (.seq (.w4 354029444792648458 356704303487984458 69176609510067362 140528630876542638) (.w4 128993009916120338 108299230504617886 143774414787248582 165582025183926146)))) (.seq (.seq (.seq (.w4 46522916277522982 164878995053023314 165161238777764082 157141113221222570) (.w4 362793330016463114 161224467618537753 157138458814916678 211743938693239378)) (.seq (.w4 189932097604228642 163471078957847126 300690048545658182 238203978264157194) (.w4 160096261168467959 16115269223387358 356845040976339786 157141113169979502))) (.seq (.seq (.w4 147005333986153042 144471470917717047 115901717667192130 54396450210252050) (.w4 351867407241082 25831503308726774 298156047761867474 282257689560029982)) (.seq (.w4 26679376954593550 161224372888741546 163470980169534518 46513892482422086) (.seq (.w4 137014024577034326 95353120951832146 164735324102133806 144332756295948122) (.w4 189932948134367130 164879003603767270 165196405989380266 0))))))))
def a18 : List (Nat × Nat) := [(764,8681349209928355774951863390142508),(690,381668782243105272832497438193600913396920292597801105),(1173,594278926266667570936246960159)]
noncomputable def s19 := ReplayFast.carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s18,ReplayFast.get4 s18 0) p18).1 a18 = true := by
  simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : ReplayFast.Good4 f s18) : ReplayFast.Good4 f s19 := ReplayFast.splice4 h ok18

def p19 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 369693478422780529 114777853710243505 68893094435424614 292810518602778522) (.w4 72413756524793834 99439382980367623 369231335671142402 189931032388380598)) (.seq (.w4 133211294872963614 106330915628420811 120544105007877446 273386094176735182) (.w4 137010038777515226 48629640624807006 22029731436761082 12878792491073586))) (.seq (.seq (.w4 353211669742198 238339131956854790 106894793185362202 73117594258047454) (.w4 110557790530897938 197388774970167002 185993728577573998 189227323567576102)) (.seq (.w4 181063582797073662 157700257811730382 52989276119340554 49752714570958706) (.w4 144191666597332062 158683582026683586 121670928344188755 65908823425746974)))) (.seq (.seq (.seq (.w4 71995718735561166 198515039945035314 41977154020118906 197673307910768438) (.w4 158545189440522122 107174876844986706 259030553774460882 115618103797812174)) (.seq (.w4 120262269070673846 80153648304557398 181486130346397026 114917934001755246) (.w4 198515040004673914 156149435314540494 282819886738276814 168398428577664242))) (.seq (.seq (.w4 145876370623009830 250868732801913242 189086525938404278 105522379465626882) (.w4 145882092865261977 41729921708000294 105486112775144262 69175716205629246)) (.seq (.w4 156011356331771958 14990292945011386 42997014276413218 1900727092971314) (.seq (.w4 351863089988014 6403755442503686 197388796356533270 200064406507296322) (.w4 117028893206581210 142361495093447874 157700064525226030 39058941668038154)))))) (.seq (.seq (.seq (.seq (.w4 299419309416579218 57391781982180518 105767764006341841 93241448694745014) (.w4 329435126372571402 239079292318063241 115479054192155841 69176008258030834)) (.seq (.w4 136730659741697942 120408718929235766 3173888637603326 329400852501431014) (.w4 189227323558137874 145738473219886334 136766325199408682 52848793041438429))) (.seq (.seq (.w4 137856761659462038 116042004183978034 93803629850070634 97322157398624862) (.w4 144754620845854210 189086577478145214 127584058816138494 366096242553721218)) (.seq (.w4 137575016119470998 116041802339224471 366977018935971574 255794338856241214) (.seq (.w4 129834514399694426 104358941520367046 158544626887626566 37085124901018250) (.w4 57354699152494930 16257626031456538 184018683531560022 198937978323804478))))) (.seq (.seq (.seq (.w4 114915730688644498 71991990728593786 157700064525226030 64780368006157834) (.w4 37375258534938422 158545232601482598 226665522636329026 153055568504488406)) (.seq (.w4 110697729124927390 121530903742452010 200064458013740586 299424716808983662) (.w4 189086886710678694 117029443004339458 157701881324178626 71991990692550154))) (.seq (.seq (.w4 65971193796662683 105064205221039053 158545129501691598 230465958900994042) (.w4 914813051143346 26536736765313218 185993728590812738 189227323567576102)) (.seq (.w4 157701881324178626 39197454371329546 55633539255437554 52847625063567370) (.seq (.w4 351867365164602 3173690960577718 156008139384095462 185848210786423834) (.w4 198937978323804478 52815413644035970 207242984674624994 259033719036645370))))))) (.seq (.seq (.seq (.seq (.seq (.w4 68330170271075554 126178041082481258 230884318627958106 117028992031854610) (.w4 39200916128992450 121669755704381854 157702293555843370 249602695710742026)) (.seq (.w4 236236122821821474 49189373569735198 6825778923503634 16825850068271306) (.w4 200063869654205170 181486667312338030 157701881324181014 249637790783706634))) (.seq (.seq (.w4 119845721700376605 116323092569982894 203864043857189618 120544117758430402) (.w4 119875760670836750 51728124438715905 200205182650225690 104534833340682242)) (.seq (.w4 64390929372744913 133350855556010394 184017528287337402 189227323556566206) (.w4 121671903149626642 157417060488908130 252452587895327098 263113486994054077)))) (.seq (.seq (.seq (.w4 252416046323139078 104498094198825262 52848204659104794 49187926150283498) (.w4 774062628865842 66359763721846802 207237985332561778 156008302669926414)) (.seq (.w4 146439570768861458 154607176994724790 158683581888923474 198653161834747290) (.w4 187256934292198934 157699927143552246 72027935287875082 25264133860033213))) (.seq (.seq (.w4 26536736764657670 156148898348474682 200064406525122058 181486667312338082) (.w4 59321058755188246 4575014418056166 10349920022365254 185993728407045110)) (.seq (.w4 251680860704281638 122656261462919198 71708582955518570 122692219857997314) (.seq (.w4 6545326148486109 122657482317824598 4581014407941474 251713715980927278) (.w4 144752975702594970 185993728578884806 189086577489286182 181063582797073662)))))) (.seq (.seq (.seq (.seq (.w4 127582980699787630 55628535788016002 56231921621209098 634115416982182) (.w4 248897097899905362 140386149302731766 187116162407535650 157701881324178626)) (.seq (.w4 299419661520803338 38357036682122406 51969356677976430 215119323319836162) (.w4 51159354976049998 25686350463174018 34691810207662086 35537265961927658))) (.seq (.seq (.w4 181202366113579750 200205182666610190 185849469177761794 157418387740628166) (.w4 157700064542135322 299419661520803338 38357036682122406 93416545924878702)) (.seq (.w4 253963312512044045 35538743499496330 116605770137536430 226660158305537258) (.seq (.w4 140667615823857678 153055697292429918 188804956431386474 117029443004339454) (.w4 156998193882401986 157700064525223934 66817164983735818 66784703580937193))))) (.seq (.seq (.seq (.w4 157701881324177262 35683667468064266 21463276807979302 185993728578883546) (.w4 38634504470598694 71992016392098206 66499520945816030 35542243828368550)) (.seq (.w4 270431844871111254 187111004079198550 181486667312338122 157701881324181014) (.w4 158682697152140810 65940231383093614 143910452415793006 69455563371649430))) (.seq (.seq (.w4 225532901066080278 144752177054813698 114917929706525894 198515040004673914) (.w4 146439399038452810 185993728424478570 71992016515044390 155726999526214883)) (.seq (.w4 209773858748565658 144608278371179250 41875727341651102 34691818797074294) (.seq (.w4 26107888601203694 79730392261267794 142778837027066110 185993728578884806) (.w4 108106790 0 0 0))))))))
def a19 : List (Nat × Nat) := [(2626,8855058704910552399903),(1345,22107498349656601452346062461995606738532719018063),(946,209000674633584602681836583904648232243681957360188586182044631164),(759,340319257440176814552435012392628878811226),(1977,4827755766278085052807824155107487),(525,91389252473406884582888306920974843977),(2340,22016310627044959151807004701126458650469199913036),(1698,212356968113654423011543037087334105563148),(741,405595845869604434706995605621640657763717730706358362),(468,76772803702064270268702751),(854,28581708256612617218019027422468759581),(1773,40046299720257516068303950315788664849),(851,2654086800542693752744452385305629210488455196),(742,3925404881167839556855297257558277424308027420),(511,596753294523993626983755489345),(1382,28914015253082966107566127848234418193),(1640,3772884747769835719695123507027985),(1788,5172603771261656294458775718584398),(871,328068759700917577998063460532895870066764),(475,631422265896583775858803155009),(474,596753293638333728766367899665),(824,142240265712835928444976186528666591756455324627580592289519841793364788364815451621275533399352856936454)]
noncomputable def s20 := ReplayFast.carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s19,ReplayFast.get4 s19 0) p19).1 a19 = true := by
  simp only [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : ReplayFast.Good4 f s19) : ReplayFast.Good4 f s20 := ReplayFast.splice4 h ok19

def p20 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 189086577489284321 181063582797073662 156997510871975810 146439570802673662) (.w4 66922688049121130 156115257092542850 66784407205124478 114914201560486186)) (.seq (.w4 157699927143552250 66961385707083274 142499982094963097 144052724396526150) (.w4 39062313102024550 188804479740874650 157701881324180734 15130089878263306))) (.seq (.seq (.w4 156155963539914758 140386158069749302 181486667312332878 282851481653155350) (.w4 50459227901330885 154603509063687130 200205139649306470 93242157472092162)) (.seq (.w4 197389466544179094 68894554704120774 189786545482960174 144895465690567034) (.w4 6403562209875154 252975852215404006 185993728590811478 127584651560293414)))) (.seq (.seq (.seq (.w4 194574368872141186 144752975702593582 55666128632061799 37085026248366018) (.w4 2753011905004110 185848270880052258 68332008500038910 203863390873393034)) (.seq (.w4 157420672663492074 56084608541332506 916415030558730 200063105198915786) (.w4 198937978323804478 127583002123245122 251113852006371714 141374657557892070))) (.seq (.seq (.w4 215121531159747555 156008139352253270 156995655552670690 198796149921749138) (.w4 203863923558387730 157420938923674878 25262720634396986 212474373670498)) (.seq (.w4 6544303985983670 299425111917403158 16824248224650406 11229353225293890) (.seq (.w4 24280178139664713 36950263134362302 120260267562176466 207243130861067378) (.w4 158683581888928694 42292236067602750 66358273407911398 914813002122490)))))) (.seq (.seq (.seq (.seq (.w4 6825972196376586 252975830745809098 197389092963287794 200345920138712642) (.w4 299423428279603162 187538774338770086 198515040004673914 299317922288830318)) (.seq (.w4 232012778313027993 185848197835588210 141517319300912294 230884639619649430) (.w4 43001661393273150 44824948043874670 6403755436343306 2744684031056502))) (.seq (.seq (.w4 80997660990181270 251572978460983774 192039925729921690 203863777504728338) (.w4 157700674466418710 181486667312338442 1724119194342934 41313146551861890)) (.seq (.w4 42292236067608050 1900520941356230 351863048701178 6825972391673862) (.w4 67906974156259514 158540868924019018 255513671212272310 110556961664207498)))) (.seq (.seq (.seq (.w4 198797820666649594 144191670892434998 117028992031985626 145737571185397562) (.w4 95498063247114370 189790363640596390 144895465690567034 198515039967843538)) (.seq (.w4 198937978323804478 299278352882012226 71708582008948590 92855872326667778) (.w4 33847561432400857 92821134561189170 251995263972081966 154600270547325182))) (.seq (.seq (.w4 299424721104215022 189086577489286310 168398875249019482 68893914869077030) (.w4 189786545482960174 157702577130901882 16823853037327882 251612578186989634)) (.seq (.w4 6972533660910773 141655651634057582 270434065432121682 65937577170241566) (.seq (.w4 141515446753366430 200485021091307834 181486667312338486 189086581780321814) (.w4 192039925729921690 181063582866802542 144895302460053154 66499233302156498))))))) (.seq (.seq (.seq (.seq (.seq (.w4 18232155522138778 107035612421493086 232008955984940094 158544626899291974) (.w4 5137221333097098 189086538780181590 156149040066008322 3167725342625742)) (.seq (.w4 64952327847645522 67912764054767058 110697832252245350 37091305499987338) (.w4 185993728578753726 80997660927137302 95496152168992570 144895104855246758))) (.seq (.seq (.w4 188805282925973842 212023111500764414 203863790399850350 157420672663492074) (.w4 157700249225729050 221310453207242250 198797760376800866 132930245321982655)) (.seq (.w4 145876479149673454 245939897171482979 41870899630507454 39054809807912966) (.w4 200205182650225690 20764451208105986 198937978323804478 85365641570517734)))) (.seq (.seq (.seq (.w4 105065253192402958 144750978669680994 225536586139504378 212023111500764406) (.w4 156154267190891186 189086581780326118 192039925729921690 181063582866802542)) (.seq (.w4 157702078881011362 55630610208069130 224407997525594122 57633279440394346) (.w4 211834253411902 34411387529527314 134901673660318706 144752864202920994))) (.seq (.seq (.w4 20764494160663714 26112875199406398 93244347944079698 181486130360027030) (.w4 194721007606109674 68893914861343994 189786545482960174 144895465690567034)) (.seq (.w4 145739727390184658 31744079808335611 34691797527629770 156993838672053202) (.seq (.w4 121951247860571750 153056736749361274 140667624284946906 187256938548760314) (.w4 69457070875936878 299419640113728822 156008302743590054 68330896188184842)))))) (.seq (.seq (.seq (.seq (.w4 197389865935509386 188946020530590038 118714173903148286 157420672551163218) (.w4 187537125092168730 30719589487022466 18226430513055586 156434500787307386)) (.seq (.w4 79594636979801146 187256934253793230 154604973570458342 158513184524144894) (.w4 158401617370882662 33009527497365602 66645228855296922 353121533892738))) (.seq (.seq (.w4 34411374644758370 140111756863669234 220467880608076106 154604801802831854) (.w4 65937577062763866 20759576359670174 225542517555794262 106049788613431170)) (.seq (.w4 82686343227050650 118714916908501102 66927146260039574 157702147655404798) (.w4 188805111093465466 198516251192792274 168397930479292382 187116192472305626)))) (.seq (.seq (.seq (.w4 185993728539432138 116430854494557222 326026296726458038 191899072326473334) (.w4 132545068175791594 200481812782979113 51479020728817206 200485090070561317)) (.seq (.w4 255761844140971534 240876409853382142 51440692342100178 223561957800615934) (.w4 7952215739793986 351863048700334 6544501520662534 146015954005590198))) (.seq (.seq (.w4 5137221243574566 200486575984673878 299423428331115554 188946149222323366) (.w4 127582104649274642 52426696600093183 160940243603890790 124631320459808762)) (.seq (.w4 68895452411661650 224690778215096346 191899072336696950 186834554308859370) (.seq (.w4 189931006664053958 136979687369149694 314344977880518402 145876479136043218) (.w4 53129941648213446 7107249605248418 314376086305964214 0))))))))
def a20 : List (Nat × Nat) := [(1784,596751784141671550564957446301),(659,1059749518972870591996298035357),(175,699649459654218743469071972954210660859918),(746,15895257725187698047808582634875769351908257685532),(1342,8892064793495694024769),(941,347127563234594582805394642721939899154505),(365,239461289673356222900013969800992951455366933530132491),(1546,49187074769903987928657264017850794007),(127,1563325808203703666510258663518959738354287530107226808349),(1612,1563325809299852237455793678247123964928277165887025578013),(2233,4143820982934545546364072765657842469678730921178173859757316668428910446758232064030)]
noncomputable def s21 := ReplayFast.carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s20,ReplayFast.get4 s20 0) p20).1 a20 = true := by
  simp only [s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : ReplayFast.Good4 f s20) : ReplayFast.Good4 f s21 := ReplayFast.splice4 h ok20

def p21 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 148274664303567589 226946112858820746 198516448704135678 200205182666479170) (.w4 299423428316172290 188946149222323366 211711293743763502 137578503529106974)) (.seq (.w4 142497847429762754 9929653051133950 283801592842093654 6403562176709362) (.w4 252975843625206962 198938115868399158 68895186121594434 68613028365666210))) (.seq (.seq (.w4 198514825276098458 168396766540272890 133636706190726182 110697054969071858) (.w4 264807177294650666 86768847123582258 68893094410914150 126173256465844138)) (.seq (.w4 150664384177970926 197390119393103962 181486130295674378 188944499918835714) (.w4 276872750806274094 37370890670903110 314377890222247890 39054955861711837)))) (.seq (.seq (.seq (.w4 6403562176709362 252975843625206962 166669941655803446 50462689647986570) (.w4 51444287308893258 137150230787465958 7109345548632090 283804865536262326)) (.seq (.w4 150387169757435510 142924977660041522 200064402212066882 184018666375419450) (.w4 198937978323804478 18337984702518522 198797764923687750 73931392837424662))) (.seq (.seq (.w4 257341033875310510 295761088119902418 24559136261083134 24700720050148358) (.w4 7952232903804514 6825774628274606 148971441261052086 132511258174361654)) (.seq (.w4 198516448694308394 142784287417636418 188944499958943762 39058941720203310) (.seq (.w4 181486667312332946 19356267836577302 14991504020938966 180366385030038202) (.w4 20339421279227822 18507750718898878 494683609825506 6403759795142662)))))) (.seq (.seq (.seq (.seq (.w4 202313990015749094 150664384014261270 5143831212003614 198516251147699286) (.w4 200345920154965570 299424678115087026 188946149222323366 270253987240415278)) (.seq (.w4 181060361513011082 144191666597336094 53128601570444662 50423503398436890) (.w4 212654699384830 19392651552161974 133774661405713997 121952411725794498))) (.seq (.seq (.w4 146162871925541862 147286237728935998 189928064494541846 200486610397369618) (.w4 299423428316173878 188946149222323366 276868649193115694 145876479157276354)) (.seq (.w4 24559149407470738 42292369223652358 7952232903804514 637607258816942) (.w4 6403764044103686 107180258208848918 160374858512537206 197391253139296434)))) (.seq (.seq (.seq (.w4 181064897083151882 142783321051174418 299424678151655442 188946149222323366) (.w4 124631783187255342 229057119277747394 202315931451066274 146019634693475882)) (.seq (.w4 181064837004333146 92574504803570354 114920897417776605 202317129779316658) (.w4 159811311592084758 226944128598216846 198516251103003102 144894782778971162))) (.seq (.seq (.w4 132511334358291706 147286237701410346 24699435654781974 197388615979565202) (.w4 144754612256183818 185993728539432098 189788950671070246 48626874837014835)) (.seq (.w4 56090913663157806 352975505130142 181345779227361830 187116192510579822) (.seq (.w4 198937978323804478 272678907359957439 289287773613786846 137856031441096798) (.w4 289147272348372806 110692132790013658 202317129779318154 147286237728673022))))))) (.seq (.seq (.seq (.seq (.seq (.w4 189932166319119382 200486610397369618 168398518889551414 144894950299865106) (.w4 299419640119366906 26112875195208870 39055405769263686 252975830888546310)) (.seq (.w4 26108691865083778 200063865359237710 185993728577572882 145739435370812454) (.w4 145875988359645766 50737486171538842 211134280698954 6403772729200310))) (.seq (.seq (.w4 26957867105327346 117027115132065046 161501192204390542 200486610397365982) (.w4 200205182666478618 299423428316172290 188946149222323366 289253548043210798)) (.seq (.w4 68894507515317586 189788224700356974 147145508830123638 16537151087644726) (.w4 198516251103003102 144894782778971162 17950941527643386 26529671748813311)))) (.seq (.seq (.seq (.w4 198510775070691894 198937978323804478 124166197869745402 142641247664672686) (.w4 125330807426189222 229057119277616322 181486130346399350 189931032434642962)) (.seq (.w4 248867888987180286 209881693353477186 289148891551040922 226521563948323126) (.w4 219633922409890 26536736764658214 198657083179343746 184018666405041718))) (.seq (.seq (.w4 299423428319057058 188946149222323366 143911968534663214 50454443310911354) (.w4 43137652988778274 633342361796674 10351801076483050 289293962661662590)) (.seq (.w4 68894662117493998 38353063775375058 229057119327158882 146019608923936374) (.seq (.w4 198516251074433114 200205182666478618 187116106572436146 181486667312336918) (.w4 92539346208232982 226905904489633042 61854673759830758 198937978323804478)))))) (.seq (.seq (.seq (.seq (.w4 66499520941233402 35684226856845494 141234328284889382 289289697868845318) (.w4 68894662125620462 121530865023258322 229057119277616322 161077626806802038)) (.seq (.w4 61859054743785614 198516251193578774 187256938588869298 181486667312336918) (.w4 61892134621222422 252976389147394229 21463637617083122 61859123463655914))) (.seq (.seq (.w4 144754612238095938 181486667312338082 92539346208232982 133493169275963975) (.w4 68894507464985954 121951131964741874 146162055849252118 147286237729460286)) (.seq (.w4 197384840682340814 181486130331194890 21992666863178862 43001661393276846) (.seq (.w4 353211669742198 238339131956854790 181064802721005850 185993728408753314) (.w4 202283484055278630 181486130346399958 105768399441533143 126181657424894626))))) (.seq (.seq (.seq (.w4 142360490063235758 96196824540030515 223704335981938598 110557825081087606) (.w4 168398463052353486 141515966383199270 279409672024034862 59321058834225570)) (.seq (.w4 120542691962979302 153197066110304558 124630096243134914 121530645987526566) (.w4 229057119277616322 168397930476410486 144894958890063010 198937978323804478))) (.seq (.seq (.w4 279440079364623918 83212851524347510 151506769049880502 34273927102277910) (.w4 238339131950957530 187256938547319798 198937978323804478 197636105984217254)) (.seq (.w4 259140175098348538 120825670170644082 55528212824398994 633346667251526) (.seq (.w4 179793174346269678 126173346632237358 148130752856525486 144754041007441558) (.w4 144894958890063010 181486667312332930 141522116863530518 59361801781709382))))))))
def a21 : List (Nat × Nat) := [(2101,727992766137784218444399656983),(1000,675944581369336534812804251676),(137,5537409812006577809953408459980828),(2054,25813011802179639640792624250644206715088932565933677770825742),(1609,94905178138068789871484939),(657,5172611188623697844895936267427872),(566,631398386844418593196840853537),(1589,40214035445777325820185520986884227145),(2444,4888568327327035880273205984067612),(2461,23295369863820303328353611261307292799361538580497),(1985,253197000777044592563347680420176085622801),(1693,114852565067381536270590011),(421,2843673079412298876689521087207735757088481297)]
noncomputable def s22 := ReplayFast.carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s21,ReplayFast.get4 s21 0) p21).1 a21 = true := by
  simp only [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : ReplayFast.Good4 f s21) : ReplayFast.Good4 f s22 := ReplayFast.splice4 h ok21

def p22 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 108446526453127041 238343332584951146 15694229310603678 633342320772670) (.w4 181059850396304366 144894915900937250 79730611213242414 38496605887860634)) (.seq (.w4 198938115868393774 68752365575802630 68470881988320614 188946136308717174) (.w4 181486130295674346 141234418563580319 93520505572754382 38492027399243686))) (.seq (.seq (.w4 202313075238438902 150664384142315806 197394899740591766 187256938572617226) (.w4 188942511302184886 181486667312332930 10633240909682198 145876272996588419)) (.seq (.w4 93945145003940618 116464457175342414 125330807221063126 117025319766003070) (.w4 164035716906948850 200205135420657830 185849391890372158 127723692525425854)))) (.seq (.seq (.seq (.w4 124736032746444050 265927274654928498 110552078218890438 26953301586255239) (.w4 137012070328605991 107457129209203634 95498496074420270 367120432145567874)) (.seq (.w4 1767334076678786 30610831201079454 37233077969688050 144053119497078666) (.w4 198797820613955698 141517160344000062 18507802381848110 6825787551975218))) (.seq (.seq (.w4 110549501114516034 243553050625119470 42996670833695618 1905481574318090) (.w4 197384415471140870 262968213888632546 185993728408757878 79730611279565862)) (.seq (.w4 41065833866925306 124774987088469477 106047808516328878 151510986585476042) (.seq (.w4 230316953425874862 188659855254028570 144894915974468846 110549690269503022) (.w4 44831248971012874 181058978485437638 2885313932492854 7107271136974314)))))) (.seq (.seq (.seq (.seq (.w4 299419146385038642 92540969698923686 211704761097717978 51827833268145878) (.w4 272260835328331826 137152185194710158 68752352627328926 110549690232936054)) (.seq (.w4 62001222550362890 44824948063274470 7107249604722714 2893143663640762) (.w4 198516251021092470 200205182650093534 299423428279079602 145739740297237670))) (.seq (.seq (.w4 188942511302184494 116608849796572791 84796430595067302 73116511860230498) (.w4 188523614603775370 231028170044115299 133491610207587566 224689498357829098)) (.seq (.w4 117025800883738990 144894782778971626 64355969455035666 353821605561898) (.w4 35822804001949394 136168637573173070 118860890141694878 68611636677381310)))) (.seq (.seq (.seq (.w4 68752352627460006 164035716811131986 122938793990492478 181063140493301226) (.w4 168398518889550882 186834687430824998 145738091035038914 243514792131235374)) (.seq (.w4 915852441491214 6403772634038278 200484303841204262 185993728575870518) (.w4 92539346217538598 122979952688433370 118860890141695545 68611636677381310))) (.seq (.seq (.w4 68752352627460006 150664220969206926 168396766541321706 189788950620738598) (.w4 117025800903629579 346429079343536906 79730611229234338 916684856333562)) (.seq (.w4 34414814914086602 366270488344465458 93946738183308274 248480834068352942) (.seq (.w4 116464457274822090 125330807221063126 68754744966974846 202316966574627058) (.w4 346429822405905662 198516251193578774 181486130349151802 187116196806464674))))))) (.seq (.seq (.seq (.seq (.seq (.w4 127723718256039114 346466278026578502 65515265911490089 35395497649571390) (.w4 67906931232539622 186834687464903298 181063776137974982 108446341786409383)) (.seq (.w4 160377418305310534 204005210766118930 123360770267619670 69176102691080118) (.w4 181063368130103210 181486130346398970 6405585124495403 21041339233272786))) (.seq (.seq (.w4 10632726408007722 187256938568287302 299419146238363866 147147115180790950) (.w4 231414662364472950 273107953193258478 127722206601352922 136308709416933083)) (.seq (.w4 136343889451490038 67912901321757313 205550810495524782 200205182608412670) (.w4 110553482667692034 7107271136970214 230886131185950002 68893914801311342)))) (.seq (.seq (.seq (.w4 300268570522879906 92539487899293194 299419146246230038 147147115180790950) (.w4 188942511384634998 133775061018902659 144895268168466562 300268957021574394)) (.seq (.w4 230919395743180406 64811324983805733 226799555611000842 145878605139219074) (.w4 90430693365325754 181345147950664326 187116192510578706 300267329220710422))) (.seq (.seq (.w4 129973984764565002 150384180387186598 181486130346398746 212165135338159) (.w4 26957866897965606 184020371507317422 198937978323804478 300265662778642478)) (.seq (.w4 155166467626571274 92545470824257954 51266566993283290 209910180824809498) (.seq (.w4 26951317130123302 205836374382154370 121952420331196974 129975256156803386) (.w4 68752365537005014 150387169757435510 79730611213248118 200484913886336490)))))) (.seq (.seq (.seq (.seq (.w4 200205182666478618 144894860065837746 198937978323804478 34659431657968890) (.w4 35824504783962118 238908928223154226 187256938550595546 127723589381459842)) (.seq (.w4 148974482001955518 90432711906469495 205550900730865858 257199853872416678) (.w4 346429289815281262 72694763209556270 197388925319581862 181486667312338442))) (.seq (.seq (.w4 141515128868378134 224662789013048878 189786721611096066 212164059698454) (.w4 145878755542631374 230740286842019278 164033393182976150 116464238207766998)) (.seq (.w4 202312237666470498 168398463052359286 187256938550595546 181486667312336918) (.seq (.w4 141515128821585430 151338557579922990 200203529047443146 365606516413109822) (.w4 208647439011482641 143910084201228454 51863351537633162 109004717467568806))))) (.seq (.seq (.seq (.w4 257199853872418814 125333770805251702 197388083709156486 142782582316930614) (.w4 117451230266855442 150661699725103030 227088176532395530 95494352336915078)) (.seq (.w4 144754530715109286 96761341943289082 268498001601562642 208647439011482641) (.w4 67910229876615334 115760705241679302 68613921598802970 125333663431072910))) (.seq (.seq (.w4 197388083709156486 142782582316930614 117451230266855442 198514825155381950) (.w4 268494767469829582 129272006721215093 268458861545331334 52848926242449558)) (.seq (.w4 35255821018005530 38492345195889618 144754564965142694 185993728578884806) (.seq (.w4 127722855017944102 16265752098704062 167520989414754886 198514679187179210) (.w4 186975455035725370 365854031090847339 35395506296393322 340755410))))))))
def a22 : List (Nat × Nat) := [(1760,5395462648389491679076205061046283),(1889,2843669000842955938444038217887581089961951290),(1865,96718677692073663508357137),(1932,347130055983334353123539733568094523834426),(291,631425289059872230593510129802),(600,631412291816039281572136771614),(1730,42374030936451934145817954545746649118),(1641,343038524943011432867588934047102675550234),(1462,45312015025159675622303581167085537544007404634250),(968,84745911548724346606617049147288477769),(657,77077912979657712661504065),(1460,628884188121118094383287162519832675623050),(2461,23295369863820137174854138449054634727136297222175),(2597,113648509818779435128479817),(1907,347128061411084788662448394004528871514143),(922,113648509818779439087902793),(2599,7528735003643468229404376805763140016368955107952938286442305849442843361692585705514)]
noncomputable def s23 := ReplayFast.carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s22,ReplayFast.get4 s22 0) p22).1 a22 = true := by
  simp only [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : ReplayFast.Good4 f s22) : ReplayFast.Good4 f s23 := ReplayFast.splice4 h ok22

def p23 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 38492345195899037 129974835226415670 69315315466177774 346433520425174946) (.w4 168398463052352190 144894958890061842 198937978323804478 117451230106031354)) (.seq (.w4 103937359556086342 114353828609854906 41449314303281038 147848582170346486) (.w4 141656583714836610 7533709930856566 215124597782158050 14999698689039662))) (.seq (.seq (.w4 61996141567350930 43137798984630506 2322303866831578 774084103439614) (.w4 35255821049593874 21462791275742182 360644390316999766 198516251157139598)) (.seq (.w4 144752864202920986 299424721104213154 145739740297237670 117445930232123266) (.w4 168217057731217990 61574345577006890 351858813634106 143911827865667030)))) (.seq (.seq (.seq (.w4 227790915745943374 91694788048787870 133493332489080750 127585523462638786) (.w4 200345924433679386 186975455022223378 189931032433857734 129974607517781258)) (.seq (.w4 202312237666470450 141411529942177258 159389528577743285 242145413702680694) (.w4 208368605347781934 4434014754899558 35114022713884738 5137573317379010))) (.seq (.seq (.w4 161501273967756374 68893085825306546 18794628774954898 181064837004338806) (.w4 142782582287308306 187256938588868626 198937978323804478 140530645013566714)) (.seq (.w4 346463336009105870 95210996294687973 126173342610165654 189929503429305906) (.seq (.w4 110552250012077322 125048748153939507 91131601997073030 123086137228201450) (.w4 110553194917729558 38774116520466867 61295743906283526 137863526267162830)))))) (.seq (.seq (.seq (.seq (.w4 144752868527512806 117451230265283778 72693801232307878 141514497516179642) (.w4 52848508587314734 251288780604899350 94650369880298994 67906974264657814)) (.seq (.w4 238904667615597986 95493940055575174 72701411998631846 198516251157141158) (.w4 144191666597335006 188944499920670682 141517340614791066 110552121134222894))) (.seq (.seq (.w4 61714991871272566 145878368835929814 264805893081862142 68893094474222782) (.w4 223703489787791258 127722644510152310 200205182614574570 185848253736227506)) (.seq (.w4 16259627519643670 143907772424889974 121248174561627110 124343656255392982) (.w4 133636823020280266 197388083709156486 142361765706535962 127584389557720302)))) (.seq (.seq (.seq (.w4 142499207819136514 272684916104040562 56085493331592638 61572661893334834) (.w4 151508358288574162 82968716010264990 97322157303203750 181345779360009730)) (.seq (.w4 144752907153905206 188523610280105122 230780354722336298 105025448398625361) (.w4 39055149220306034 37091351747724006 366132065743706511 107456759819209026))) (.seq (.seq (.w4 55668701201500142 67910461781118658 55945022419966546 24699435670635686) (.w4 39061694636819174 181345779360147466 185993728577572882 145739435370812454)) (.seq (.w4 140536954199935558 160936498587805707 224691851956133910 189791493219620118) (.seq (.w4 64952327849611286 37374124946032082 48665696931874150 137578439074454621) (.w4 153199797718946270 125335471607062114 229057119320608126 92539346205347370))))))) (.seq (.seq (.seq (.seq (.seq (.w4 144890496421664018 137152219423903494 188946252196546470 153233478964024810) (.w4 227649774477712321 90712834091847198 126174128347094946 144754564967502294)) (.seq (.w4 93522885062496278 68894967020980342 68189398430189474 168398428684752502) (.w4 41870675312481318 24700560959799302 161641719254815162 110271002681613230))) (.seq (.seq (.w4 289012711125356502 144752864153634698 114493913305387054 68613028182558614) (.w4 121533042597627802 288305003463908962 141233623736192266 189791493213457866)) (.seq (.w4 68752365564136938 185849391890372214 188946935151133838 289045640536331542) (.w4 24706664078967973 237113155047326438 137578439074454621 237076978546708978)))) (.seq (.seq (.seq (.w4 273668304698548246 121530646131707338 127585523462638786 189788950658879506) (.w4 41027801905960214 115901124980183062 68752365575802094 168398428684752502)) (.seq (.w4 140537388119168038 136558093275702902 284788606438018590 67910955702361614) (.w4 5137552053440562 153200300335242598 129975256056663230 68470890536044446))) (.seq (.seq (.w4 202311391557781426 117456006225405962 142924977660040470 299423428279603890) (.w4 188946149222323366 346461008113635374 160377418297841985 300266255482032146)) (.seq (.w4 150384180456265226 168398428684751898 137859290241012774 166675293166964786) (.seq (.w4 230602783570729590 144893661846116594 142924977755852038 202312237666471534) (.w4 197390093580570802 262803082227946162 226809468488581266 57634000846526610)))))) (.seq (.seq (.seq (.seq (.w4 35395497649570522 35536857938985958 163749242384879514 144754573583390218) (.w4 299424721104213154 145739740297237670 238445665715948102 226376265202861230)) (.seq (.w4 366974880051563026 257621164443112062 137575101999028466 227508835193262130) (.w4 144752864108418778 117308590122012694 93524422736290134 68894967068297882))) (.seq (.seq (.w4 68189398430189474 197389853033830006 224655998748660402 72697808393800222) (.w4 127582851873836102 132930378373041223 333341828747565298 20766014540679050)) (.seq (.w4 160373741827981458 129974564487892418 68893085845491462 127582113113376658) (.seq (.w4 346429917038843510 142924977660035534 144893661792506906 198937978323804478) (.w4 346463336035456250 55669156544450697 51863836921761278 51159968997255318))))) (.seq (.seq (.seq (.w4 915521723631070 35255821017874454 85361807351546854 149120111557939102) (.w4 127581112435542030 191900163273068710 198515980612474090 200064402212328474)) (.seq (.w4 184018683532744250 299423428319057058 145739740297237670 191792836306609782) (.w4 238906338262061377 152773513791472086 124209185169017390 114916233229700586))) (.seq (.seq (.w4 127585523462641362 144894915900937738 117451230267647606 116463808635669062) (.w4 68752365533597294 197390093590533750 194819943275106994 210762697514620374)) (.seq (.w4 127722223539915858 42119592282623926 16678485669904398 152494186242574038) (.seq (.w4 145878605139218026 127165746281908154 97322157453941050 68189398424162322) (.w4 284962196018497654 0 0 0))))))))
def a23 : List (Nat × Nat) := [(1004,23295369866545553249847856672149757699784455036959),(1644,6088450567260311814292470180652557440088391818),(874,27419943705978778159086947750638692846088329638076174144446508),(22,702371386891049685305510993929691560386571),(1635,90673421260576926688583691),(345,316950433232108333789473931293),(2053,23295369866545553270130261439470825248822846300192),(1684,15895257725187698047808582634875769351908928774158),(998,347128061390802360923064565784995770499098),(1611,113648509818779438953685065),(2562,517271737904257428684198014334353579450427),(785,5531170137280749858775960035581873709626040458),(2461,77077912849043426252431391),(1362,5172611197994422617536589264920641),(948,5172611198599586679259090282684481),(907,46590739754843421634371363824906758457773291462801),(2024,1846915562072510828848085118547814810739737201476936735855393840283707)]
noncomputable def s24 := ReplayFast.carry4 6 s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s23,ReplayFast.get4 s23 0) p23).1 a23 = true := by
  simp only [s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : ReplayFast.Good4 f s23) : ReplayFast.Good4 f s24 := ReplayFast.splice4 h ok23

def p24 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 127724199193157537 69176102803283242 114775783539673002 346430067146819486) (.w4 137150797738347954 202312237666470554 181486130346399050 144895010341590294)) (.seq (.w4 284964287723147830 127156898640236977 284784380190196894 22870552809375278) (.w4 221313662781823210 56226385444799654 211280200925914 35396537031393306))) (.seq (.seq (.w4 35537012558201830 21463637618135510 264805601015960046 118856882837197366) (.w4 129975256056663230 69456044364335770 69315302580881318 197390179499706274)) (.seq (.w4 181345779354375690 144752864174609938 144894958890063010 198937978323804478) (.w4 346429590477411578 92538482920723730 185846432709383499 263964361883226134)))) (.seq (.seq (.seq (.w4 84655710286318834 72553553316874602 188523614603775370 74247294072231190) (.w4 289005916393642630 270575876716560854 115900875867102818 114915868063106982)) (.seq (.w4 202317129779316642 197388220930525546 144893661804696242 189931032621552890) (.w4 133530544056241418 133494247304534793 346431093765117258 110981751126922571))) (.seq (.seq (.w4 121952613605251350 71290153385822222 140529352102318358 198938115868398030) (.w4 161356700848950534 95493940055578902 168398578896668582 300274003612603430)) (.seq (.w4 92539487899293194 163754091528000762 162732616268453194 255793767520731654) (.seq (.w4 181064755399167778 198519390751493674 224658193519153118 226806187165689090) (.w4 25686350471698578 35395497649569954 35537012558201830 163748722719658446)))))) (.seq (.seq (.seq (.seq (.w4 187116162407536146 198938115868398794 259031532893704238 117306910718627210) (.w4 116464238226772458 202312237666470554 346430062957105842 150382368031842646)) (.seq (.w4 197388749263145542 83778915375846426 51866409597077650 50737468769376858) (.w4 166566813935796238 272264082246534870 200205182666477346 144894950297243650))) (.seq (.seq (.w4 92537112839263906 69315332703848806 110697832259848074 68752365575803370) (.w4 197390093551998582 127582980801761970 300274003612601738 191760353492669962)) (.seq (.w4 133775061018912375 150387169770677878 142924977660040522 191795778384761882) (.seq (.w4 51863811060205021 39337646281398262 67628763535185462 57216112318715698) (.w4 198797760406816606 151329503893329058 186835129864095434 123782569298203842))))) (.seq (.seq (.seq (.w4 257202379324202086 27237100034527362 217511371080532734 211301702239950) (.w4 141513775895872902 200205182668183050 185993728539299842 208926865380545574)) (.seq (.w4 191756028465581310 270293524588757470 49189373741308110 211116970804186) (.w4 252975830745809098 16825936100393570 200063869636122178 299424721104213102))) (.seq (.seq (.w4 38638511658833062 129373433491691314 129306984920714686 51868471065776241) (.w4 257201249764444286 200205182666346102 151472697975967746 129271791955679862)) (.seq (.w4 61293149857189494 127861526441952718 67628780660394686 38633641134984446) (.seq (.w4 16259636112201522 144049112418257023 67203428643445202 35396537031655430) (.w4 144893601539234290 232610259794204322 151506511224711353 187117403726352498))))))) (.seq (.seq (.seq (.seq (.seq (.w4 188523610305664202 129272001333264994 916406492270198 67625439077007382) (.w4 39340652852352818 257064574140126538 123783141594305826 21468177344174578)) (.seq (.w4 67208474070585510 35396554211528718 126174128347090366 149112024111583370) (.w4 16259636001179774 191900090260194378 185993728580064490 67630129333605414))) (.seq (.seq (.w4 149996830144272178 51866156197158257 211301702244894 155022856707966342) (.w4 200205182650093630 208926865330081794 224691285135787102 68752365583013142)) (.seq (.w4 197390093551605366 263918472349815474 51828915588630558 144044825789531598) (.w4 273672436371886326 76495555842737226 144191666597334966 39342503937249298)))) (.seq (.seq (.seq (.w4 189791493213459786 189932097567526434 68894554743312406 188944654593099682) (.w4 16295902794290666 7113829495146357 263953672664453118 146297798378193650)) (.seq (.w4 200485283212895282 208926865368487478 189932097629389918 68752365556535318) (.w4 197390093551605366 326054072384950962 52292070923901469 38633958824673462))) (.seq (.seq (.w4 181063256422547934 127302910304915474 68752365624957170 16260718422201974) (.w4 149962784205507970 144895036201178602 200200943486013923 147463409462351422)) (.seq (.w4 41307545934700033 51725526069219258 49048610329271318 181064896956007590) (.seq (.w4 144191666597336094 185993728575868890 39197454424020006 235209025462277938) (.w4 916294814866946 252975835041300490 200063869636122178 147571247596609027)))))) (.seq (.seq (.seq (.seq (.w4 226523806020210746 184015762820891610 191761203937481926 125330618285362430) (.w4 129974732132653298 168398578896668582 188946102021983618 299419661593416978)) (.seq (.w4 49088270169216166 67211606108215285 223421842949211974 289293898238460922) (.w4 49047527955828794 187256938589782626 67630434264228158 68752365559811266))) (.seq (.seq (.w4 121673097200342646 189790269224589678 191761203799592982 200200943501739379) (.w4 164351908064990782 153477420131488193 138137943436268654 153475371518467346)) (.seq (.w4 143908430738428478 61996154477288270 914813047473638 6544510110728202) (.seq (.w4 146860082372090902 326023307401692530 299425111940601410 208926865380545702) (.w4 189791493213459786 144895040529436138 68752365556010758 197390093551605366))))) (.seq (.seq (.seq (.w4 154709814928413362 155445352857274354 10345294213617774 152771722598220246) (.w4 226666076704543026 115900875761192710 114916044156766118 202317129779316642)) (.seq (.w4 198516251125813414 144894958848774834 198937978323804478 39342503937250554) (.w4 149996774449812810 167696940147217049 27234398509800054 61293149918790398))) (.seq (.seq (.w4 49750708582024758 181064897068731882 200345924451111970 186975455022223378) (.w4 67630434264228158 191761203915850826 202312237666471534 168398428684751034)) (.seq (.w4 149960722333242406 57216112334181898 633346668562294 141231102536909806) (.seq (.w4 217517070502140190 206815257409290422 200485480689243554 185848270933399058) (.w4 52139206 0 0 0))))))))
def a24 : List (Nat × Nat) := [(1605,45311702814726896193579599666586940054684480708746),(1362,9408924908330496368705),(279,9371463956732813254687),(353,10425787481752245093752414486904878),(1075,13873068516959866216521),(1817,328066599644502905671513886441186276130833),(918,149915989196261092939661488),(543,1143929442751279272189662453919),(1047,113648177277424425163628560),(1920,172884047397387988462002205540479045607435),(1167,113648177466575609513189434),(1065,596749668410721152541204750401),(397,269918635935090757663903830285511857073072443712553120603847179604372619181465377390762326919090836480011)]
noncomputable def s25 := ReplayFast.carry4 6 s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s24,ReplayFast.get4 s24 0) p24).1 a24 = true := by
  simp only [s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : ReplayFast.Good4 f s24) : ReplayFast.Good4 f s25 := ReplayFast.splice4 h ok24

def p25 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 299423428319184437 38638236797179046 95496237936611894 123358506699130930) (.w4 150665655364421558 181486130346398970 149961852031140318 226523806020175923)) (.seq (.w4 252975830739911642 147282294881190498 187116106624472642 181486667312338122) (.w4 164035394765657622 61117508287271078 129267389652862670 200202966395061638))) (.seq (.seq (.w4 186975454983951934 194817576763986414 72412390600940994 189929662339158510) (.w4 68893803137141402 69315332696246178 197390385610036854 238659180197778098)) (.seq (.w4 200205135293780633 61191329100535358 141655252183486933 41871273300921946) (.w4 120825638976722442 142501824479824250 233701417818197906 187256938626745282)))) (.seq (.seq (.seq (.w4 21502657150649418 167693671741596801 35542952754480026 152493971486611582) (.w4 141655252090425630 140667624285341114 186833373219982938 39338191862043846)) (.seq (.w4 191761203915850826 87188972191813230 150665655363372950 168398428684752394) (.w4 167656194939360294 87191282937436790 61156763230736398 213105597548406))) (.seq (.seq (.w4 21463547190771738 82967002205198974 202311318543337382 149960391749734966) (.w4 299424145589212650 188946149222323366 191756028522071938 255794934669612310)) (.seq (.w4 143912174873710646 181060361512751102 6407956100617782 68891514045564366) (.seq (.w4 202316966425333834 185849391890372074 208926865371238422 129237205680067914) (.w4 51866087477681294 151363682177320990 164034067562172558 198510422794897102)))))) (.seq (.seq (.seq (.seq (.w4 144191666597336642 198937978323804478 191756028522071938 164068551837158654) (.w4 83672003904080241 148271494568287566 161605389223662826 289289581801702758)) (.seq (.w4 68891513910271514 68754740709232350 116888658302933358 57214142027468798) (.w4 212860788475270 197388212323422774 181486130347709962 187116196805546002))) (.seq (.seq (.w4 208926865371238422 149961585784587358 217509807586841143 148690739168216538) (.w4 149676872469516286 73114312847984998 255792487487966274 188381653047644302)) (.seq (.w4 164036399935329518 200205182668183018 185993728539430914 67630129333605414) (.w4 189931092465096498 32866714473173158 71716945228664962 48629348587604394)))) (.seq (.seq (.seq (.w4 100138702393122086 67630129283271458 188664356424324914 16823981788041334) (.w4 148657033452392394 246221204647381702 129270743944073374 129978979948764494)) (.seq (.w4 82967985710501102 100700750326466478 143904964591815458 151364425233141758) (.w4 61996154459200030 914813063464422 6403772622372870 146015657441958934))) (.seq (.seq (.w4 181064897133875318 299423428277769782 188946149222323366 149960138238658434) (.w4 208929807284374782 115056721517417802 208510863587445551 215828117564887034)) (.seq (.w4 211134211622374 200488272612884682 185993728575870518 141515115869574678) (.seq (.w4 191761203915850842 68894804010143058 181486130350983074 229054147235876038) (.w4 189790269224586030 48629304620453910 229762778157486138 67630726285036930))))))) (.seq (.seq (.seq (.seq (.seq (.w4 115058748660062002 144895036238532318 68752365559812262 197390093505730166) (.w4 289257087179100850 16541119636376962 68894662203736542 202317129634090718)) (.seq (.w4 168398428615936814 39341894123852838 100737433754735946 247491496850428017) (.w4 100278516499943034 142216114731552918 151364425233141754 53130293826624030))) (.seq (.seq (.w4 6828836940218386 252978167265558730 68894747924562674 194856797322416182) (.w4 39198463765326018 200064458061845046 185993728539430874 67630129333605414)) (.seq (.w4 204004785608005426 230602319726548647 105908917928925634 95352553970010006) (.w4 110411512489642630 188663128027236366 127301402711626990 226659827491180495)))) (.seq (.seq (.seq (.w4 223709227864101170 198516251149407862 144894915935146674 125330618287330578) (.w4 115764470938569926 116323479117039694 144052874782384078 51722609807003642)) (.seq (.w4 181064836869195470 144893644642260534 125330618287330978 191901314361789638) (.w4 230144550310184974 352563180144174 148971428379165866 124483792502593962))) (.seq (.seq (.w4 116322139087245426 215825334537756622 181062350034634590 144894915900937250) (.w4 198937978323804478 115056721517418146 67628939574969434 208929201790457082)) (.seq (.w4 72556031610524910 204004841300627574 52143263107157247 366838849864533874) (.seq (.w4 286475678134503406 72553746643485142 188523614644408438 144895354039112934) (.w4 142357165726963362 67625563737757350 208929201790457082 55668700165150026)))))) (.seq (.seq (.seq (.seq (.w4 42010151033439802 16538138817272946 273672303323844910 124626582952681418) (.w4 202317129634088870 115057241126409446 181064802579320298 142782582287307810)) (.seq (.w4 299423428317876242 188946149222323366 191756028522071938 181381663812687122) (.w4 57493289123514201 140668702355292166 127862561733283838 198797760492145730))) (.seq (.seq (.w4 144752907153905206 208930511796638882 187150200063988974 215822534035179357) (.w4 144191666597332418 11893895141103410 41870998374253722 200205182668177674)) (.seq (.w4 151328271176110082 61998709898418710 148690455765909530 207236688207086738) (.seq (.w4 212044744688478 48625775177957642 110131596639146142 286473710985087354) (.w4 144752864066080766 188524087086486722 39199357087978730 367115840840209606))))) (.seq (.seq (.seq (.w4 224693625852463118 144895040496145442 67625563737757162 220716079228720946) (.w4 142498732066408290 215825506222542978 110133791464430422 286477855686725630)) (.seq (.w4 147849024352485850 82967332982555738 148269046436399222 367119491659011406) (.w4 204003252294981874 144893601689966242 39342503937250554 203898012719322442))) (.seq (.seq (.w4 123640591723994389 190213362189408546 55946048726307250 61154761600074502) (.w4 211301710632998 144754612256179590 67630434264228158 93525857247237938)) (.seq (.w4 68894967068297882 68332085839857570 68613028365666194 155307187817613210) (.seq (.w4 125330622651892830 267195050257222174 118857170636446170 188946252196808622) (.w4 2107912033770 0 0 0))))))))
def a25 : List (Nat × Nat) := [(434,13873068549395459235913),(1065,72845344634584387811876929),(1884,6111106567250475809615963051313696382533238801),(830,40047760288985395731671549381938888734),(1329,37819187388643925677009526735660708895867864989726),(368,628912229826388885581343473696),(66,702368063253125513690320104062423560069145),(1448,72845418507129075570122817),(490,1483636042636316503772649795470480095797925475792300679172)]
noncomputable def s26 := ReplayFast.carry4 6 s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s25,ReplayFast.get4 s25 0) p25).1 a25 = true := by
  simp only [s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : ReplayFast.Good4 f s25) : ReplayFast.Good4 f s26 := ReplayFast.splice4 h ok25

def p26 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.w4 203862849814202281 162307616335926794 142216222067591910 159386036841159762) (.w4 69032925748600194 194432729340648198 299425120548230722 95496761913316518)) (.seq (.w4 69457070861125542 68613028365666226 188944676067936154 181486130295674346) (.seq (.w4 149960722420400606 39342186236547390 90147262987343178 161500590797425290) (.w4 32870211639480251 200485416230784970 200381057249121854 96478690280547069)))) (.seq (.seq (.w4 163052169369423786 61995484279539402 914808723932550 6403772622241798) (.w4 206679313236170790 110410666477688570 144754612256182766 198938115868397590)) (.seq (.w4 149961590095546242 95496237778669886 102249549893011366 114779502799292342) (.seq (.w4 150665655363635102 168396766540272890 198514722024133670 243972465881355938) (.w4 126173978209749782 48629705075525914 245802239079161126 189788920555317410))))) (.seq (.seq (.seq (.w4 68894967029500514 68332085829502882 68613028365666194 235247103523096474) (.w4 61996729919145446 142501047030841370 41173220826223110 252975843625206962)) (.seq (.w4 198938115868399158 26531080302433858 208926908181450842 189931187110219738) (.seq (.w4 202312254846864818 211742010268390066 197390093546885306 39342186236547390) (.w4 9044276773328202 140389916121440506 83956932005923190 200204607142564902)))) (.seq (.seq (.w4 104467931760759102 31741278304568350 97044028139834426 144192018656069874) (.w4 39340867631386646 68752365528877414 141520046585878134 144050585509105850)) (.seq (.w4 28921848069162434 37089231019771026 67625172792580942 53128610160641202) (.seq (.w4 353344818577434 299425112007573690 200486623267460262 208929296162424746) (.w4 203864310105445706 163047741327704339 234121676187698054 9646451534142214)))))) (.seq (.seq (.seq (.seq (.w4 162341824691375618 41173220931732278 634819838149810 7107451468185626) (.w4 39196200343896250 147282294876737462 184018623455237698 67630434264228158)) (.seq (.w4 39340867631388466 68752365535171914 69315332676585938 68470881988320614) (.seq (.w4 188946136308717174 168398626210387434 96765202031023142 268073315229829130) (.w4 197667084503287601 144472149284947094 144752864247356894 9750489708826646)))) (.seq (.seq (.w4 41165988113876450 163046736191226790 24983470443007882 200205195496327210) (.w4 198515155944804314 42433969803399039 154178921606742270 85641366692237550)) (.seq (.w4 200205195444554058 200240319753555930 52848204868815769 351867343406454) (.seq (.w4 142778957202129614 25439097773164418 299419640113600057 26112875195208870) (.w4 30722029028446702 41166640948381538 110132060387213830 97606312248546838))))) (.seq (.seq (.seq (.w4 142779764766085138 67630077782856814 211742010208749926 26113180005372070) (.w4 95493188564881902 160657694887186750 194857364274878806 69457715219075094)) (.seq (.w4 68894967047456690 188944676067936162 198515765842351594 78187668868142754) (.seq (.w4 365990125667027114 139687495709824490 352733982985482 240028325447533354) (.w4 243691223933194674 167692984558096902 330671656056856170 154182572156849506)))) (.seq (.seq (.w4 84657892080943578 268039475084198630 206816198219469270 144191503399458546) (.seq (.w4 144894958889799642 189931032493492098 191756028472135846 138840446475110518) (.w4 68752365533597294 68189398437924478 264799699676630450 202312229076274366))) (.seq (.w4 197390093596823738 181486130352426974 91130415465859930 110410769465544230) (.seq (.w4 69597081512677870 142216243589876098 61572666227098770 129275481371248330) (.w4 117447841494668810 71569914576866794 3525128948946 0)))))))
def a26 : List (Nat × Nat) := [(1423,327777551704841667698552077370415471861967507150995494),(263,3925404881167839556855297257558285121023746080),(726,72845344445433203462316097),(1904,5531170165692977968945026836235476256743891082),(1422,1395268575873805408087393148259128512878757279175422179594347506565150),(992,521543878740726995455908536311920759597168984780692378689072497789911740702448768868183703625),(1289,72846414631309055885910081),(1147,71450893416047793264789119013149589550),(890,14909443724914583741540639919595879462346725861053681584567498598787711008),(820,6982118551194069097650625155997668063410137369938870219217958334041782186184481824800)]
noncomputable def s27 := ReplayFast.carry4 6 s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s26,ReplayFast.get4 s26 0) p26).1 a26 = true := by
  simp only [s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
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
  let v : Nat := (if page < 31 then (if page < 15 then (if page < 7 then (if page < 3 then (if page < 1 then 0x27f84fec9fd13f927f04fdc9fb13f527e84fcc9f913f127e04fbc9f713ed27d842808408f401bb035c063d8a88150c2a0053f0a751338255446d88ab111e21c842307d00e261bbc35d86580ad815ac29f053d0a7814ec29d05390a7014dc28c850e0a1614241fd03f007820c0016602b103e2006800b0014 else (if page < 2 then 0x287850eca1d1439287050dca1b1435286850cca191431286050bca17142d285850aca1514292850509ca1314252848508ca1114212840507ca0f141d2838506ca0d14192830505ca0b14152828504ca0914112820503ca07140d2818502ca0514092810501ca0314052808500ca01140128004ffc9ff13fd else 0x28f851eca3d147928f051dca3b147528e851cca39147128e051bca37146d28d851aca35146928d0519ca33146528c8518ca31146128c0517ca2f145d28b8516ca2d145928b0515ca2b145528a8514ca29145128a0513ca27144d2898512ca2514492890511ca2314452888510ca211441288050fca1f143d)) else (if page < 5 then (if page < 4 then 0x297852eca5d14b9297052dca5b14b5296852cca5914b1296052bca5714ad295852aca5514a92950529ca5314a52948528ca5114a12940527ca4f149d2938526ca4d14992930525ca4b14952928524ca4914912920523ca47148d2918522ca4514892910521ca4314852908520ca411481290051fca3f147d else 0x29f853eca7d14f929f053dca7b14f529e853cca7914f129e053bca7714ed29d853aca7514e929d0539ca7314e529c8538ca7114e129c0537ca6f14dd29b8536ca6d14d929b0535ca6b14d529a8534ca6914d129a0533ca6714cd2998532ca6514c92990531ca6314c52988530ca6114c1298052fca5f14bd) else (if page < 6 then 0x2a7854eca9d15392a7054dca9b15352a6854cca9915312a6054bca97152d2a5854aca9515292a50549ca9315252a48548ca9115212a40547ca8f151d2a38546ca8d15192a30545ca8b15152a28544ca8915112a20543ca87150d2a18542ca8515092a10541ca8315052a08540ca8115012a0053fca7f14fd else 0x2af855ecabd15792af055dcabb15752ae855ccab915712ae055bcab7156d2ad855acab515692ad0559cab315652ac8558cab115612ac0557caaf155d2ab8556caad15592ab0555caab15552aa8554caa915512aa0553caa7154d2a98552caa515492a90551caa315452a88550caa115412a8054fca9f153d))) else (if page < 11 then (if page < 9 then (if page < 8 then 0x2b7856ecadd15b92b7056dcadb15b52b6856ccad915b12b6056bcad715ad2b5856acad515a92b50569cad315a52b48568cad115a12b40567cacf159d2b38566cacd15992b30565cacb15952b28564cac915912b20563cac7158d2b18562cac515892b10561cac315852b08560cac115812b0055fcabf157d else 0x2bf857ecafd15f92bf057dcafb15f52be857ccaf915f12be057bcaf715ed2bd857acaf515e92bd0579caf315e52bc8578caf115e12bc0577caef15dd2bb8576caed15d92bb0575caeb15d52ba8574cae915d12ba0573cae715cd2b98572cae515c92b90571cae315c52b88570cae115c12b8056fcadf15bd) else (if page < 10 then 0x2c7858ecb1d16392c7058dcb1b16352c6858ccb1916312c6058bcb17162d2c5858acb1516292c50589cb1316252c48588cb1116212c40587cb0f161d2c38586cb0d16192c30585cb0b16152c28584cb0916112c20583cb07160d2c18582cb0516092c10581cb0316052c08580cb0116012c0057fcaff15fd else 0x2cf859ecb3d16792cf059dcb3b16752ce859ccb3916712ce059bcb37166d2cd859acb3516692cd0599cb3316652cc8598cb3116612cc0597cb2f165d2cb8596cb2d16592cb0595cb2b16552ca8594cb2916512ca0593cb27164d2c98592cb2516492c90591cb2316452c88590cb2116412c8058fcb1f163d)) else (if page < 13 then (if page < 12 then 0x2d785aecb5d16b92d705adcb5b16b52d685accb5916b12d605abcb5716ad2d585aacb5516a92d505a9cb5316a52d485a8cb5116a12d405a7cb4f169d2d385a6cb4d16992d305a5cb4b16952d285a4cb4916912d205a3cb47168d2d185a2cb4516892d105a1cb4316852d085a0cb4116812d0059fcb3f167d else 0x2df85becb7d16f92df05bdcb7b16f52de85bccb7916f12de05bbcb7716ed2dd85bacb7516e92dd05b9cb7316e52dc85b8cb7116e12dc05b7cb6f16dd2db85b6cb6d16d92db05b5cb6b16d52da85b4cb6916d12da05b3cb6716cd2d985b2cb6516c92d905b1cb6316c52d885b0cb6116c12d805afcb5f16bd) else (if page < 14 then 0x2e785cecb9d17392e705cdcb9b17352e685cccb9917312e605cbcb97172d2e585cacb9517292e505c9cb9317252e485c8cb9117212e405c7cb8f171d2e385c6cb8d17192e305c5cb8b17152e285c4cb8917112e205c3cb87170d2e185c2cb8517092e105c1cb8317052e085c0cb8117012e005bfcb7f16fd else 0x2ef85decbbd17792ef05ddcbbb17752ee85dccbb917712ee05dbcbb7176d2ed85dacbb517692ed05d9cbb317652ec85d8cbb117612ec05d7cbaf175d2eb85d6cbad17592eb05d5cbab17552ea85d4cba917512ea05d3cba7174d2e985d2cba517492e905d1cba317452e885d0cba117412e805cfcb9f173d)))) else (if page < 23 then (if page < 19 then (if page < 17 then (if page < 16 then 0x2f785eecbdd17b92f705edcbdb17b52f685eccbd917b12f605ebcbd717ad2f585eacbd517a92f505e9cbd317a52f485e8cbd117a12f405e7cbcf179d2f385e6cbcd17992f305e5cbcb17952f285e4cbc917912f205e3cbc7178d2f185e2cbc517892f105e1cbc317852f085e0cbc117812f005dfcbbf177d else 0x2ff85fecbfd17f92ff05fdcbfb17f52fe85fccbf917f12fe05fbcbf717ed2fd85facbf517e92fd05f9cbf317e52fc85f8cbf117e12fc05f7cbef17dd2fb85f6cbed17d92fb05f5cbeb17d52fa85f4cbe917d12fa05f3cbe717cd2f985f2cbe517c92f905f1cbe317c52f885f0cbe117c12f805efcbdf17bd) else (if page < 18 then 0x307a60f0c1d983a307260e0c1b9836306a60d0c199832306260c0c17982e305a60b0c15982a305260a0c139826304a6090c11982230426080c0f981e303a6070c0d981a30326060c0b9816302a6050c09981230226040c07180d3018602cc0518093010601cc0318053008600cc01180130005ffcbff17fd else 0x30fc61f4c3e187b30f461e4c3c187730ec61d4c3a187330e461c4c38186f30dc61b4c36186b30d461a4c33986630ca6190c31986230c26180c2f985e30ba6170c2d985a30b26160c2b985630aa6150c29985230a26140c27984e309a6130c25984a30926120c239846308a6110c21984230826100c1f983e)) else (if page < 21 then (if page < 20 then 0x317c62f4c5e18bb317462e4c5c18b7316c62d4c5a18b3316462c4c5818af315c62b4c5618ab315462a4c5418a7314c6294c5218a331446284c50189f313c6274c4e189b31346264c4c1897312c6254c4a189331246244c48188f311c6234c46188b31146224c441887310c6214c42188331046204c40187f else 0x31fc63f4c7e18fb31f463e4c7c18f731ec63d4c7a18f331e463c4c7818ef31dc63b4c7618eb31d463a4c7418e731cc6394c7218e331c46384c7018df31bc6374c6e18db31b46364c6c18d731ac6354c6a18d331a46344c6818cf319c6334c6618cb31946324c6418c7318c6314c6218c331846304c6018bf) else (if page < 22 then 0x327c64f4c9e193b327464e4c9c1937326c64d4c9a1933326464c4c98192f325c64b4c96192b325464a4c941927324c6494c92192332446484c90191f323c6474c8e191b32346464c8c1917322c6454c8a191332246444c88190f321c6434c86190b32146424c841907320c6414c82190332046404c8018ff else 0x32fc65f4cbe197b32f465e4cbc197732ec65d4cba197332e465c4cb8196f32dc65b4cb6196b32d465a4cb4196732cc6594cb2196332c46584cb0195f32bc6574cae195b32b46564cac195732ac6554caa195332a46544ca8194f329c6534ca6194b32946524ca41947328c6514ca2194332846504ca0193f))) else (if page < 27 then (if page < 25 then (if page < 24 then 0x337c66f4cde19bb337466e4cdc19b7336c66d4cda19b3336466c4cd819af335c66b4cd619ab335466a4cd419a7334c6694cd219a333446684cd0199f333c6674cce199b33346664ccc1997332c6654cca199333246644cc8198f331c6634cc6198b33146624cc41987330c6614cc2198333046604cc0197f else 0x33fe67f8cfe99fc33f467e4cfc19f733ec67d4cfa19f333e467c4cf819ef33dc67b4cf619eb33d467a4cf419e733cc6794cf219e333c46784cf019df33bc6774cee19db33b46764cec19d733ac6754cea19d333a46744ce819cf339c6734ce619cb33946724ce419c7338c6714ce219c333846704ce019bf) else (if page < 26 then 0x347e68f8d1e9a3c347668e8d1c9a38346e68d8d1a9a34346668c8d189a30345e68b8d169a2c345668a8d149a28344e6898d129a2434466888d109a20343e6878d0e9a1c34366868d0c9a18342e6858d0a9a1434266848d089a10341e6838d069a0c34166828d049a08340e6818d029a0434066808d009a00 else 0x34fe69f8d3e9a7c34f669e8d3c9a7834ee69d8d3a9a7434e669c8d389a7034de69b8d369a6c34d669a8d349a6834ce6998d329a6434c66988d309a6034be6978d2e9a5c34b66968d2c9a5834ae6958d2a9a5434a66948d289a50349e6938d269a4c34966928d249a48348e6918d229a4434866908d209a40)) else (if page < 29 then (if page < 28 then 0x357e6af8d5e9abc35766ae8d5c9ab8356e6ad8d5a9ab435666ac8d589ab0355e6ab8d569aac35566aa8d549aa8354e6a98d529aa435466a88d509aa0353e6a78d4e9a9c35366a68d4c9a98352e6a58d4a9a9435266a48d489a90351e6a38d469a8c35166a28d449a88350e6a18d429a8435066a08d409a80 else 0x35fe6bf8d7e9afc35f66be8d7c9af835ee6bd8d7a9af435e66bc8d789af035de6bb8d769aec35d66ba8d749ae835ce6b98d729ae435c66b88d709ae035be6b78d6e9adc35b66b68d6c9ad835ae6b58d6a9ad435a66b48d689ad0359e6b38d669acc35966b28d649ac8358e6b18d629ac435866b08d609ac0) else (if page < 30 then 0x367e6cf8d9e9b3c36766ce8d9c9b38366e6cd8d9a9b3436666cc8d989b30365e6cb8d969b2c36566ca8d949b28364e6c98d929b2436466c88d909b20363e6c78d8e9b1c36366c68d8c9b18362e6c58d8a9b1436266c48d889b10361e6c38d869b0c36166c28d849b08360e6c18d829b0436066c08d809b00 else 0x36fe6df8dbe9b7c36f66de8dbc9b7836ee6dd8dba9b7436e66dc8db89b7036de6db8db69b6c36d66da8db49b6836ce6d98db29b6436c66d88db09b6036be6d78dae9b5c36b66d68dac9b5836ae6d58daa9b5436a66d48da89b50369e6d38da69b4c36966d28da49b48368e6d18da29b4436866d08da09b40))))) else (if page < 46 then (if page < 38 then (if page < 34 then (if page < 32 then 0x37806efcddf1bbd37786eecddd1bb937706edcddb1bb537686eccdd91bb137606ebcdd71bad37586eacdd51ba8374e6e98dd29ba437466e88dd09ba0373e6e78dce9b9c37366e68dcc9b98372e6e58dca9b9437266e48dc89b90371e6e38dc69b8c37166e28dc49b88370e6e18dc29b8437066e08dc09b80 else (if page < 33 then 0x38006ffcdff1bfd37f86fecdfd1bf937f06fdcdfb1bf537e86fccdf91bf137e06fbcdf71bed37d86facdf51be937d06f9cdf31be537c86f8cdf11be137c06f7cdef1bdd37b86f6cded1bd937b06f5cdeb1bd537a86f4cde91bd137a06f3cde71bcd37986f2cde51bc937906f1cde31bc537886f0cde11bc1 else 0x388070fce1f1c3d387870ece1d1c39387070dce1b1c35386870cce191c31386070bce171c2d385870ace151c293850709ce131c253848708ce111c213840707ce0f1c1d3838706ce0d1c193830705ce0b1c153828704ce091c113820703ce071c0d3818702ce051c093810701ce031c053808700ce011c01)) else (if page < 36 then (if page < 35 then 0x390071fce3f1c7d38f871ece3d1c7938f071dce3b1c7538e871cce391c7138e071bce371c6d38d871ace351c6938d0719ce331c6538c8718ce311c6138c0717ce2f1c5d38b8716ce2d1c5938b0715ce2b1c5538a8714ce291c5138a0713ce271c4d3898712ce251c493890711ce231c453888710ce211c41 else 0x398072fce5f1cbd397872ece5d1cb9397072dce5b1cb5396872cce591cb1396072bce571cad395872ace551ca93950729ce531ca53948728ce511ca13940727ce4f1c9d3938726ce4d1c993930725ce4b1c953928724ce491c913920723ce471c8d3918722ce451c893910721ce431c853908720ce411c81) else (if page < 37 then 0x3a0c7414e821d033a047404e801cff39fc73f4e7e1cfb39f473e4e7c1cf739ec73d4e7a1cf339e473c4e781cef39dc73b4e761cea39d273a0e739ce639ca738ce711ce139c0737ce6f1cdd39b8736ce6c9cd839ae7358e6a9cd439a67348e689cd0399c7334e661ccb39947324e641cc7398c7310e611cc1 else 0x3a8e7518ea29d443a867508ea09d403a7e74f8e9e9d3c3a7674e8e9c9d383a6e74d8e9a9d343a6674c8e989d303a5e74b8e969d2c3a5674a8e949d283a4e7498e929d243a467488e909d203a3e7478e8e9d1c3a367468e8c9d183a2e7454e8a1d133a247444e881d0f3a1c7434e861d0b3a147424e841d07))) else (if page < 42 then (if page < 40 then (if page < 39 then 0x3b10761cec31d853b08760cec11d813b0075fcebf1d7d3af875ecebd1d793af075dcebb1d753ae875cceb91d713ae075bceb71d6d3ad875aceb51d693ad0759ceb31d653ac8758ceb11d613ac0757ceaf1d5d3ab8756cead1d593ab0755ceab1d553aa8754cea91d513aa0753cea71d4c3a967528ea49d48 else 0x3b927720ee39dc63b8a7710ee19dc23b827700edf9dbe3b7a76f0edd9dba3b7276e0edb9db63b6a76d0ed99db23b6276c0ed79dae3b5876aced51da93b50769ced31da53b48768ced11da13b40767cecf1d9d3b38766cecd1d993b30765cecb1d953b28764cec91d913b20763cec71d8d3b18762cec51d89) else (if page < 41 then 0x3c167828f049e083c0e7818f029e043c067808f009e003bfe77f8efe9dfc3bf677e8efc9df73bec77d4efa1df33be477c4ef81def3bdc77b4ef61deb3bd477a4ef41de73bcc7794ef21de33bc47784ef01ddf3bbc7774eee1ddb3bb47760eeb9dd63baa7750ee99dd23ba27740ee79dce3b9a7730ee59dca else 0x3c967928f249e483c8e7918f229e443c867908f209e403c7e78f8f1e9e3c3c7678e8f1c9e383c6e78d8f1a9e343c6678c8f189e303c5e78b8f169e2c3c5678a8f149e283c4e7898f129e243c467888f109e203c3e7878f0e9e1c3c367868f0c9e183c2e7858f0a9e143c267848f089e103c1e7838f069e0c)) else (if page < 44 then (if page < 43 then 0x3d187a2cf451e893d107a1cf431e853d087a0cf411e813d0079fcf3f1e7d3cf879ecf3d1e793cf079dcf3b1e753ce879ccf391e713ce079bcf371e6d3cd879acf351e693cd0799cf331e653cc8798cf311e613cc0797cf2f1e5d3cb8796cf2d1e593cb0795cf2b1e553ca67948f289e503c9e7938f269e4c else 0x3da47b44f679ecd3d987b28f649ec83d8e7b14f621ec33d847b04f601ebf3d7a7af0f5d9eba3d727ae0f5b9eb63d6a7accf591eb13d607abcf571ead3d587aacf551ea93d507a9cf531ea53d487a8cf511ea13d407a7cf4f1e9d3d387a6cf4d1e993d307a5cf4b1e953d287a4cf491e913d207a3cf471e8d) else (if page < 45 then 0x3e2e7c58f8a1f133e247c44f881f0f3e1c7c34f861f0b3e147c24f841f073e0c7c14f821f033e047c04f801eff3dfc7bf4f7e1efb3df47be4f7c1ef73dec7bd4f7a1ef33de47bc4f781eef3ddc7bb4f761eeb3dd47ba4f741ee73dca7b90f719ee23dc27b80f6f9ede3dba7b68f6c9ed73dac7b54f6a1ed3 else 0x3ebc7d74fae1f5b3eb47d64fac1f573eac7d54faa1f533ea47d40fa71f4d3e987d2cfa51f493e907d1cfa31f453e887d0cfa11f413e807cfcf9f1f3d3e787cecf9d1f393e707cd8f9a1f333e647cc4f981f2e3e5a7cb0f959f2a3e527ca0f939f263e4a7c90f919f223e427c80f8f9f1e3e3a7c6cf8d1f18)))) else (if page < 54 then (if page < 50 then (if page < 48 then (if page < 47 then 0x3f467e88fd09fa03f3e7e78fce9f9c3f367e68fcc9f973f2c7e54fca1f933f247e44fc81f8f3f1c7e34fc61f8b3f147e24fc41f873f0c7e14fc21f833f047e04fc01f7f3efc7df4fbe1f7b3ef47de0fbb9f763ee87dccfb91f713ee07dbcfb71f6d3ed67da8fb49f683ecc7d94fb21f633ec47d84fb01f5f else 0x3fda7fa8ff49fe83fce7f98ff21fe33fc47f84ff01fdf3fbc7f74fee1fda3fb27f60feb1fd53fa87f48fe81fcf3f9c7f34fe59fca3f927f20fe39fc63f8a7f10fe19fc23f827f00fdf9fbe3f7a7ef0fdd9fba3f727ee0fdb9fb53f687eccfd89fb03f5e7eb8fd69fac3f567ea8fd49fa83f4e7e98fd29fa4) else (if page < 49 then 0x407480e501c2036406a80d1019a032406280c1017a02e405a80b1015a02a4052809d013202540488085010201f403c807500e201b4030805d00b20154028804d0092011401e8039006a00c401680250042007400c80150022003400480050001fff3ffc7ff4ffd1ff93ff07fdcffa9ff43fe47fc4ff79fee else 0x41168229044a088410e8219042a08441068209040a08040fe81f903ea07b40f481dd03b207540e881cd039207140e081b9036a06c40d681a9034a06740cc8195032206340c0817d02e205b40b4816102ba05640aa8151029a05240a2813d027204b4092812102320454088810d020a03f407c80f501e203b)) else (if page < 52 then (if page < 51 then 0x41ba837106da0da41b2835906a20d141a0833906620ca41928321063a0c6418a831106120c0417e82f505e20bb417482e505c20b5416882cd05920b1416082bd05720ad415882ad05520a94150829d05320a441468289050a0a0413e827904e209b4132825d04b20954128824d04920914120823d047208d else 0x425884ad09521294250849d093212542468489090a120423e847908da11a4232846108ba1164228844d08921114220843d087210c42168429084a108420a8411081a1024202840107f20fd41f683e907c20f741ec83d507a20f341e483c507820ef41dc83b507620eb41d483a507420e741cc839507020de) else (if page < 53 then 0x42e685c90b8a17042de85b90b6a16b42d485a50b4216742ca85910b1a16242c285810af215c42b685690aca15842ae85590aaa15442a685490a8a150429e85390a6a14c429685290a4a148428e85190a2a144428685090a0a140427e84f909ea13c427484e509c2137426c84d509a2132426284c1097a12e else 0x437086d90daa1b4436686c90d8a1b0435e86b90d6a1ac435686a90d421a7434c86950d221a3434486850d0219f433c86750ce219b433486650cc2197432a86510c9a192432286410c7a18e431a86310c5a18a431286210c3a186430a860d0c12181430085f90bea17c42f685e90bca17842ee85d90baa174))) else (if page < 58 then (if page < 56 then (if page < 55 then 0x440c88151022203440488050ffa1fe43fa87f10fda1fa43f287e10f9a1f243dc87b50f621eb43d487a50f421e743cc87950f221e143c0877d0ef21dd43b487650ec21d643aa87510e9a1d243a287410e7a1ce439a87310e5a1ca439287210e3a1c6438a87110e1a1c2438287010dfa1be437a86ed0dd21b9 else 0x44a48945128224f449c8931125a24a44928921123a246448a8911121a2424482890111fa23e447888ed11ca238446c88d511a2233446488c5118222f445888ad11522294450889d11322254448888d1112221443e887510e22194430885d10b221544288849108a210441e8835106220b441488251042207) else (if page < 57 then 0x45388a6d14d229945308a5d14b229345248a3d146a28c45168a29144a288450e8a15142228345048a05140227e44fa89ed13d227944f089dd13b227544e889cd139227144e089bd137226d44d889a5134226744cc8995132226344c48985130225f44bc897512e225b44b4896512c225744ac895512a2253 else 0x45c68b89170a2e045be8b7916ea2dc45b68b6916ca2d845ae8b5916a22d345a48b4516822cf459c8b3516622cb45948b2516422c7458c8b1516222c345848b0516022bf457c8af515e22b8456e8ad915aa2b445648ac515822af455c8ab515622ab45548aa515422a7454c8a95151a2a245408a7d14f229d)) else (if page < 60 then (if page < 59 then 0x46508c9d193232546488c8d191232146408c7d18f231d46388c6d18d231946308c5d18b231546288c4d189231146208c3d186a30c46168c29184a307460c8c15182230346048c0518022ff45fc8bf517d22f945f08bd917aa2f445e68bc9178a2f045de8bb9176a2ec45d68ba9174a2e845ce8b99172a2e4 else 0x47e09dad667adea5900b71136c2a594cc897c55c1a4d659a2ab694c5a5ef4bf6b05d230acad53e8b895382acb55698b499325a41b5456b88d4b926a54c6899454b0aad35b089f592edad435ae4a9256d62cf64a48afc16b6a81e57feb8c11c1a35146a08d3119ea33b46748cdd19a2330465e8cb1195a329) else (if page < 61 then 0x4fa897713a9a7f04a3c9351487aa024e909b396dfaa514a2ca8811e9a72754529ea54b8a78552e6a89930aa4e05692ac1958f2a9d54b4a7c92f9aa06578691193d2abf2538e9da947da6a748d8994155aa72455729a8d38826a254beb3852e52b764d689dbd47f2dff4cde9ae54b4255e4ed8a4695dea90b else 0x4de29cdd41c28c64f3aa52d596a6934988a5314b2a3ff4a5aa3b937dab194fcc95bd4262b3d))))))
  (v >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := outDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet) i)
noncomputable def outRhs (i : Nat) : Nat :=
  let r := outRef i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r)
  else if r<9149 then prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet) (r-5054)) else get4 s27 (r-9149)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg1 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg2 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg3 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg4 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg5 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg6 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg7 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg8 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg9 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg10 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg11 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg12 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg13 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg14 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg15 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg16 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg17 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg18 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg19 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg20 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg21 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg22 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg23 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg24 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg25 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg26 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg27 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg28 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg29 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg30 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg31 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg32 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg33 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg34 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg35 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg36 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg37 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg38 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg39 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg40 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg41 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg42 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg43 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg44 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg45 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg46 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg47 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg48 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg49 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg50 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg51 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg52 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg53 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg54 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg55 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg56 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg57 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg58 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg59 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg60 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg61 : ∀ i : Fin 20, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outEq (i : Nat) (hi : i<3924) : wantedMask i=outRhs i := by
  by_cases he0_31 : i<1984
  · by_cases he0_15 : i<960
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
      · by_cases he7_11 : i<704
        · by_cases he7_9 : i<576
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
            · have h := outPg10 ⟨i-640,by omega⟩
              rw [show 640+(i-640)=i by omega] at h
              exact h
        · by_cases he11_13 : i<832
          · by_cases he11_12 : i<768
            · have h := outPg11 ⟨i-704,by omega⟩
              rw [show 704+(i-704)=i by omega] at h
              exact h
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
    · by_cases he15_23 : i<1472
      · by_cases he15_19 : i<1216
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
            · have h := outPg18 ⟨i-1152,by omega⟩
              rw [show 1152+(i-1152)=i by omega] at h
              exact h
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
      · by_cases he23_27 : i<1728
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
            · have h := outPg26 ⟨i-1664,by omega⟩
              rw [show 1664+(i-1664)=i by omega] at h
              exact h
        · by_cases he27_29 : i<1856
          · by_cases he27_28 : i<1792
            · have h := outPg27 ⟨i-1728,by omega⟩
              rw [show 1728+(i-1728)=i by omega] at h
              exact h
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
  · by_cases he31_46 : i<2944
    · by_cases he31_38 : i<2432
      · by_cases he31_34 : i<2176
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
            · have h := outPg37 ⟨i-2368,by omega⟩
              rw [show 2368+(i-2368)=i by omega] at h
              exact h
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
            · have h := outPg45 ⟨i-2880,by omega⟩
              rw [show 2880+(i-2880)=i by omega] at h
              exact h
    · by_cases he46_54 : i<3456
      · by_cases he46_50 : i<3200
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
            · have h := outPg49 ⟨i-3136,by omega⟩
              rw [show 3136+(i-3136)=i by omega] at h
              exact h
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
            · have h := outPg53 ⟨i-3392,by omega⟩
              rw [show 3392+(i-3392)=i by omega] at h
              exact h
      · by_cases he54_58 : i<3712
        · by_cases he54_56 : i<3584
          · by_cases he54_55 : i<3520
            · have h := outPg54 ⟨i-3456,by omega⟩
              rw [show 3456+(i-3456)=i by omega] at h
              exact h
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
            · have h := outPg61 ⟨i-3904,by omega⟩
              rw [show 3904+(i-3904)=i by omega] at h
              exact h

end CollectiveLeaf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  unfold OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2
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
