import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
  let v : Nat := (if page < 20 then (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x49c123043410b04281090420103040810103d80e803980dd03700db03680d903600d703540d4034c0d103400cf03380cd03200c5030c0bf02e40b502bc0a502880a1028009a02540930248091024008a01fc0540124046011004100fc03e00f003b00ac024006c01a00640180058014 else 0x8b822b087421c086c219085c2150844210083820d083020b082020407e41f607d41ef07b81ed07b01eb07a81e907a01e5078c1e007501cf06941a20660197063418b060c18205b01680590163058415f057815c053814d050c14004f813c04e813804d813504cc13204c412e04b412a) else (if page < 3 then 0xcf43330cc83310c9c3250c903180c503060b882df0b6c2d70b582d50b502d30b482d10b402ce0b0c2c00afc2be0af02bb0ad42ac0aa42a80a882a00a7c29e0a742970a542940a4c28009c426d09b026b099c2660994261098025f097425b0968259094c250093823d08e823808dc232 else (if page < 4 then 0x10cc42f10b042b107841c106c416103440c102c40a10244080ff03fb0fe83f90fe03f70fd83f50fd03f20fc03ef0f943e40f883e10f803d70f543d00f383cb0f203c70ee43b70ed83b30ec03ad0eb03ab0ea839d0e7039a0e643950e5038b0e283890e203870e1836c0dac3510d3834d else 0x1454512143c50d143050b1428508141c506141450413b84ed13b04eb13a84e913a04e713904e313884dc13544d313044c012fc4be12f44bc12ec4ba12e44b512cc4b212bc4ae12b04a812984a0126c498125048e122c488120c47c11ec47a11e447811d0472113c44c112844210e0435))) else (if page < 7 then (if page < 6 then 0x17a85e917745d817545d117405cd17205c717105c216ec5b616d05b316c85b116b45aa16a45a8168859c165c590163c585160c582160458015f857c15e057515a85671594563158055f157855d154854e153454a1518541150053f14f853d14f053b14e853914e0537148051d146c517 else 0x1a546941a486881a186841a0c67c19d067319c866f19b866c199c6641988661197865c196c659195c6561954654194c652194464c192c64a192064518fc63e18dc63518cc63118c062f18b862a18a4628189c620187c61b183460118005ff17f85fc17ec5fa17e45f817d05f317c85ef) else (if page < 8 then 0x1d8075f1d647561d547541d287461d107431d0073f1cf07381c987251c907231c8471a1c587141c4c7121c4470c1c287091c086fd1bc86f01bbc6ee1bb46ea1ba46e81b9c6e61b906e21b846df1b646d81b546cc1af06bb1ae86b91ae06b71ad86b21ac46a81a986a41a8c6a21a68696 else (if page < 9 then 0x204480e20348061ff47fc1fe47f51fcc7f21fc47f01fbc7ed1fb07eb1fa87dc1f687d91f5c7d61f4c7d11f407cd1f287c51f107c31ef87bc1eec7ba1ed87b51ecc7b21e7c79e1e687961e547941e447901e3c78e1e3478b1e287891e207851e107821dfc77d1de47701da87681d9c761 else 0x24a88fa23e48f823d88f123c08ef23b88e723948e4238c8e223708d723448ce23348cb22f88bc22ec8b922b48ab22a88a922a089a22648982254894224488c220c8822204860217c8572158846211483620d483420ac82a20a0827209882520908232088821208081f207481c2068814)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x27b09eb278c9e227849e0277c9de27749dc276c9d8275c9d627549d427349c226e49b726d89b426c09aa268099e267499c266c99a265c9962654994264c98d260498025f097b25e897525c096f25b896d25ac95b2560956254c950253c94e253494024f893d24e892f24b892d24b092b else 0x29f8a7d29e4a7729d8a7329c8a7129c0a6e29b4a6c29aca6929a0a662990a632988a612980a5f2978a5c296ca5a2964a582944a502938a4c2918a432904a3f28f4a3b28e4a3828d8a3228c4a3028bca2e28b0a2b28a4a28289ca212840a0f2838a0d2830a09281ca0628009f427c09ed) else (if page < 13 then 0x34e0d15344cd053410d033400cf633d4cf133c0cef33acce93398ce43378cdb32b4cab3294ca32cc4b302cbcb2c2c88b212c80b1d2c70b1b2c54b132c40b0e2c2cb092c14b032bfcafd2bccaf12b38acc2b14ac32af4abb2a3ca8e2a34a8c2a2ca8a2a24a872a18a852a10a832a08a7f else (if page < 14 then 0x3dc0f6f3db8f6a3da4f633d84f5d3d6cf563d4cf513c20f033be4ef83bd0ef33bc8eee3bb0ee93b9cedc3770ddb3768dd73734dcc372cdc83718dc036f4dbb36e0db636ccdb136b4dab368cda135d0d7335c8d6f3594d64358cd60357cd5e3564d573550d52353cd4d351cd443508d3a else 0x42950a1421d086421507e41f507c4161057415904f413904d41290484111043410903f409d026408d019406101740510124015004400d0003fd8ff53fd0ff13fc0fef3facfe93f78fda3f40fcf3f2cfca3f24fc53f0cfc03ef8fb33eb8fa33e7cf9e3e74f983e58f923e40f7f3df8f7d))) else (if page < 17 then (if page < 16 then 0x471d1c5470d1bb46e51b746d51ac46a51a746951a0466d199465d18d462d189460117d45ed17545b916c458115f4561151453513544c512944a1125448511c4465116445110d443110844190ff43f90fd43d50f243c10ee43990e4433d0cd43190c343050ba42cd0ae42b50aa42a50a7 else 0x4cc132c4ca53224c7d3164c212fb4bbd2e74b592c64ae52b44acd2a74a912a34a652984a5d28d4a252874a1927c49e127649c926849992614961255494d2504919243490923a48e522348852134849208480d20247fd1fe47d91f247c11ee47b11e347851df47751d5474d1d1473d1c9) else (if page < 18 then 0x513944d513144b512944951214475119445511143950d943550c943150c142f50b942d50b142b50a1425508141b5055414504d40a501d405501140350054004ffd3fe4fdd3f64fd53f14fc13ef4fb93ed4fad3e74ea13a44e713974e4d37d4dc53644d5d3564d393484d1d33f4ced336 else (if page < 19 then 0x53294c753114bf52f54bc52ed4b452c94b052bd4ae52b54aa52a14a652954a4528d4a2528149f527949d527149b52694995261497525949552514935249491524148f523548c51f547c51ed47a51c947151c146e51a54685195464518d461518145f517945d516d4595161457515944f else 0x57c15ea57695d757215bf56a55a756955a25659594562558855d157355c956e55a5568559d564558d562558155f55795565549550552d54955215465511543550954054e153554d152a54a1527547d51a5421505540950153fd4fe53f54fc53ed4fa53c94e753994e153754d153394cb))))) else (if page < 30 then (if page < 25 then (if page < 22 then (if page < 21 then 0x5c557145c4d70e5c3570c5c197055c117025bfd6fb5be16f75bd16f05bb96ec5ba96e45b6d6da5b656d75b496d05b1d6be5add6b65aa169e5a556925a256885a0567e59ed67a59d967459b566c59956645959654593964758f163958dd63058ad62a58a5628589d626585160c57fd5f5 else 0x5f617d75f557d45f417cd5f157c05efd7be5ef17b65ed57b25ec57ad5eb17ab5ea17a75e8179f5e4d7905e3d78e5e3178b5e297895e1d7855e0d7825e017755dd17605d7975d5d6d7575d517535d4974c5d297495d197445cf573b5ce57335cc572f5cb972a5ca17225c8571d5c6d71a) else (if page < 23 then 0x628589e626d898625d894624188c622588361f987461c986f61b986961a18676199862618585c6161854612d844610d842610584060ed83360c182f60ad82a60a5828609d8266095823607d8166051813603d80c602580460057fa5fe57f75fd57f35fc97f15fb97ec5f957e45f8d7dc else (if page < 24 then 0x66bd9ac66ad9a866999a0667d99e667599a663198b6615982660197f65f997c65e597865dd97565cd97265c596f65b196765719576545950653593564d192f64999206469916644590f643990c642d90a64219076415904640d8ff63e98f563b18e063618cf63098c162f98bc62d98a5 else 0x6a65a956a51a926a41a8d6a29a876a01a7c69eda7969c9a7169c1a6f69b9a6c69ada666995a606979a5d6969a576945a5068f9a2d68a5a246889a21686da1a6839a0c681da0268059fa67d99f467c19ed67ad9e967a19e767959e167799d767599d567519c5670d9c267059c066e99b1))) else (if page < 27 then (if page < 26 then 0x6e99ba56e91ba36e89ba16e81b9e6e5db956e39b7d6dd1b716dc1b6e6db5b696d9db636d85b5b6d69b596d61b556d3db4d6d31b4b6d0db3e6cf5b386ccdb276c99b1d6c41b0b6c0db006ba9ae76b85ade6b75ada6b61ace6b35acc6b29ac46b01abb6ae1ab46ac5aa96a8da9e6a75a9c else 0x71bdc6e71b1c6b719dc62717dc5c7165c577159c557149c51712dc477119c437105c3f70b9c2d70b1c2b70a9c22707dc1e7071c187055c127041c0b7025c077011bfb6fadbe76f99be56f89be06f79bd96f61bd56f4dbd06f25bc76f19bc26eedbba6ee1bb76ed1bb36eb9bab6ea9ba7) else (if page < 28 then 0x769dda4768dda2766dd987651d927641d8c7625d61756dd5a7565d547549d4c752dd497519d4474f1d3a74b1d2a74a1d237451d137449d117441d077411cfc73e5cf873b5cea739dcdc7351cd1733dcc8731dcc67315cc27301cb272b9cac729dca67255c917241c8f71f1c7b71e9c79 else (if page < 29 then 0x7a71e9a7a65e987a5de967a55e937a49e907a01e7e79ede7a79d5e7079b5e6c79a1e5f7961e4e7931e4b791de46790de3978d1e3378c9e3178c1e2f78ade277895e207879e1d7849e117841dfe77e1ded7799de57761dd77751dd1773ddcb7725dc576fddbc76eddaf76addaa76a5da8 else 0x7f8dfe27f85fe07f7dfde7f75fdc7f69fd67f51fd37ecdfab7e91f937e49f877e19f847df9f7d7df1f7b7de9f797de1f777dd9f757dd1f717dc1f697d95f597d59f537cf5f2d7c91f0f7bc5ee97b9dee27b55ecb7ae5eb87ac5eae7ab1eab7aa9ea97a99ea57a91ea37a89ea07a7de9d)))) else (if page < 35 then (if page < 32 then (if page < 31 then 0x83ce0f183ba0ed83aa0e983a20e7839a0e4838e0e183520cb82de0b58272098825a0928226086821208381f207081be06e81b606b818e05f81760538126046810e042810603e80f603a80e203680ce02b80aa01d806e01a80620178056014804200f801e0007fe1ff27fadfe97f99fe4 else 0x88f623c88ee23788da234888a219885e214884e210882220487f61fb87d21eb879a1e587861df87621d786f61b986d61a7869a19f85f6177856a151853a14d851a145850e14284f213a84e613684d212f84b212b84a6127849a115844e1128432109841210283fe0fc83ee0f683d60f4) else (if page < 33 then 0x8d5e3348cc230b8baa2e98b7a2dd8b662d88b5a2cf8b262c48b062c08ae22b78ada2b28ac22af8ab22ab8aaa2a68a8e2998a5e2968a4628e8a3228b8a2227e89e627889de27689d627489ce27289c226e89b226a89a6268899e266899225b8962256894e252893a24d8932246890623e else (if page < 34 then 0x904a40d902a407900e3fc8fee3f58fd23f38fca3ee8fb63e68f723d98f563d48f463cc8f2e3c88f1e3c38f023bc8eee3b98ed23b08eb63ab8eaa3a98ea23a68e963a48e823988e5e3958e463908e3a38d8e263868e1637e8dea3798dde3748dc636f8db63698d8e3628d863608d7e35d else 0x97b25df976e5cf97365cb972a5c796fa5b6969a59395ea57795da56c95aa555954a549950a53894d652994a24ea93424cf92e64b892de4b692ce4b292ae4a7929a4a5929249e9276499923248b920647c91da47591d2472919245c916a456914a44f913a446911644390ee43990b6420))) else (if page < 37 then (if page < 36 then 0x9e0a77f9de67779dd67739dca76d9da27679d967639d767599d5e7559d4e7529d467509d3a74d9d2e74a9d266ff9bf66f49b7a6c19af668f9a0a68199f667c99ee67a99e667899de67699d667399ca67199c266e9992661994a651991e63a98e663298c6619983260b980a5f297c65f0 else 0xa3c68eca39e8e6a3768dca36e8d8a35e8d6a3568d4a34e8d1a33e8c8a31e870a1b683fa0ae82aa08e807a0167fe9ff67fb9fea7e99f927dd9f727db9f6a7d29f2e7c99f1e7c39f067bf9ede7b39eca7b09eb67ac9eae7aa9ea67a39e8679f9e6a7979e5a7929e4678c9e1a7859e12783) else (if page < 38 then 0xa68a9a1a68299fa67a99da66e998a65698fa63a988a61a984a60a981a60297ea5ea978a5ce971a5c296ba59e966a57695aa52e949a522947a51a945a506940a4fa93da4f293ba4ea92aa49a925a492922a486920a46e919a45690fa42e909a41e906a4168fba3e68f7a3da8f4a3ce8f2 else (if page < 39 then 0xa9aea68a992a62a986a60a97aa5da972a5aa966a58a956a51a93ea4da92ea4aa926a48a91aa44a90ea41a8fea3ea8f6a3ca8eea3aa8e2a37a8daa34a8cea32a8c6a30a8bea2ea89aa21a866a17a856a13a84aa11a83a9fea7f29f4a7c29d7a74e9d0a73e9c5a6fa9bca6ee9b4a69a9a3 else 0x2aefaabaa91aa2aa88aa1ea86aa12a83aa0aa81aa02a7ea9f6a7ca9eea7aa9e6a78a9dea76a9d6a74a9cea72a9c6a70a9bea6ea9b6a6c))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def rhs (i : Nat) : Nat :=
  let r := refAt i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r) else prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet) (r-5054))

noncomputable def seedValue (i : Nat) : Nat := rhs (if i<2527 then i else 0)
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
theorem inPg0 : ∀ i : Fin 64, refAt (0+i.val)<10992 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg1 : ∀ i : Fin 64, refAt (64+i.val)<10992 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg2 : ∀ i : Fin 64, refAt (128+i.val)<10992 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg3 : ∀ i : Fin 64, refAt (192+i.val)<10992 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg4 : ∀ i : Fin 64, refAt (256+i.val)<10992 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg5 : ∀ i : Fin 64, refAt (320+i.val)<10992 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg6 : ∀ i : Fin 64, refAt (384+i.val)<10992 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg7 : ∀ i : Fin 64, refAt (448+i.val)<10992 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg8 : ∀ i : Fin 64, refAt (512+i.val)<10992 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg9 : ∀ i : Fin 64, refAt (576+i.val)<10992 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg10 : ∀ i : Fin 64, refAt (640+i.val)<10992 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg11 : ∀ i : Fin 64, refAt (704+i.val)<10992 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg12 : ∀ i : Fin 64, refAt (768+i.val)<10992 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg13 : ∀ i : Fin 64, refAt (832+i.val)<10992 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg14 : ∀ i : Fin 64, refAt (896+i.val)<10992 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg15 : ∀ i : Fin 64, refAt (960+i.val)<10992 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg16 : ∀ i : Fin 64, refAt (1024+i.val)<10992 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg17 : ∀ i : Fin 64, refAt (1088+i.val)<10992 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg18 : ∀ i : Fin 64, refAt (1152+i.val)<10992 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg19 : ∀ i : Fin 64, refAt (1216+i.val)<10992 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg20 : ∀ i : Fin 64, refAt (1280+i.val)<10992 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg21 : ∀ i : Fin 64, refAt (1344+i.val)<10992 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg22 : ∀ i : Fin 64, refAt (1408+i.val)<10992 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg23 : ∀ i : Fin 64, refAt (1472+i.val)<10992 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg24 : ∀ i : Fin 64, refAt (1536+i.val)<10992 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg25 : ∀ i : Fin 64, refAt (1600+i.val)<10992 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg26 : ∀ i : Fin 64, refAt (1664+i.val)<10992 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg27 : ∀ i : Fin 64, refAt (1728+i.val)<10992 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg28 : ∀ i : Fin 64, refAt (1792+i.val)<10992 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg29 : ∀ i : Fin 64, refAt (1856+i.val)<10992 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg30 : ∀ i : Fin 64, refAt (1920+i.val)<10992 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg31 : ∀ i : Fin 64, refAt (1984+i.val)<10992 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg32 : ∀ i : Fin 64, refAt (2048+i.val)<10992 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg33 : ∀ i : Fin 64, refAt (2112+i.val)<10992 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg34 : ∀ i : Fin 64, refAt (2176+i.val)<10992 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg35 : ∀ i : Fin 64, refAt (2240+i.val)<10992 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg36 : ∀ i : Fin 64, refAt (2304+i.val)<10992 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg37 : ∀ i : Fin 64, refAt (2368+i.val)<10992 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg38 : ∀ i : Fin 64, refAt (2432+i.val)<10992 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg39 : ∀ i : Fin 31, refAt (2496+i.val)<10992 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inEq (i : Nat) (hi : i<2527) : refAt i<10992 := by
  by_cases he0_20 : i<1280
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
      · by_cases he15_17 : i<1088
        · by_cases he15_16 : i<1024
          · have h := inPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
          · have h := inPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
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
  · by_cases he20_30 : i<1920
    · by_cases he20_25 : i<1600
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
          · by_cases he23_24 : i<1536
            · have h := inPg23 ⟨i-1472,by omega⟩
              rw [show 1472+(i-1472)=i by omega] at h
              exact h
            · have h := inPg24 ⟨i-1536,by omega⟩
              rw [show 1536+(i-1536)=i by omega] at h
              exact h
      · by_cases he25_27 : i<1728
        · by_cases he25_26 : i<1664
          · have h := inPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
          · have h := inPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
        · by_cases he27_28 : i<1792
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
    · by_cases he30_35 : i<2240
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
      · by_cases he35_37 : i<2368
        · by_cases he35_36 : i<2304
          · have h := inPg35 ⟨i-2240,by omega⟩
            rw [show 2240+(i-2240)=i by omega] at h
            exact h
          · have h := inPg36 ⟨i-2304,by omega⟩
            rw [show 2304+(i-2304)=i by omega] at h
            exact h
        · by_cases he37_38 : i<2432
          · have h := inPg37 ⟨i-2368,by omega⟩
            rw [show 2368+(i-2368)=i by omega] at h
            exact h
          · by_cases he38_39 : i<2496
            · have h := inPg38 ⟨i-2432,by omega⟩
              rw [show 2432+(i-2432)=i by omega] at h
              exact h
            · have h := inPg39 ⟨i-2496,by omega⟩
              rw [show 2496+(i-2496)=i by omega] at h
              exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedOk (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 5938, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet) j))) (i : Nat) (iok : i<2527) : Sat f (rhs i) := by
  have e := inEq i iok
  unfold rhs
  split
  · exact hr _ (by assumption)
  · exact hi _ (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem seedInit (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 5938, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet) j))) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  split
  · exact seedOk f hr hi _ (by assumption)
  · exact seedOk f hr hi 0 (by decide)

def p0 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 167130541378316153 36524691951260290 345726422716584534 338554389960107899) (.w4 122093333926707646 223572347523501450 166714285958309618 109997164354538510)) (.seq (.w4 210202281545630986 225788963807891802 97046227322865750 82685930930899630) (.w4 133773368820434206 166708655438761694 82650872423715474 78185685872479014))) (.seq (.seq (.w4 160801687158629986 355610972303066398 75093781595884993 355579253737852538) (.w4 91129961412234966 167136472773494454 107598914517410534 91173258734277250)) (.seq (.w4 51442045292323825 333444788910098366 13866304162564182 156299312374677946) (.w4 164878990606535630 290386723684421370 166706838720940766 25933870774945966)))) (.seq (.seq (.seq (.w4 330944670113529878 46094050820820338 121812022128484838 351640768736071050) (.w4 36526216609993346 134901923059410766 45391196657493850 210202281545630990)) (.seq (.w4 91173258769535322 15559221326842961 46101859057208274 78190401746570354) (.w4 201750644963871894 45117212282259998 355295145912239374 354028465855205114))) (.seq (.seq (.w4 156295395498201730 345732371447352306 346145113511077711 313921459720884862) (.w4 100566850482807162 338409735399344898 118572264101841362 45670713060825122)) (.seq (.w4 46374752675111842 267194891303986214 345724026101369906 24846435319191455) (.seq (.w4 190066452940787126 210199593082626866 351643319961981274 315297916207048526) (.w4 205409888395002562 350794604467528866 217372669351888830 320953235953879362)))))) (.seq (.seq (.seq (.seq (.w4 325597594555189118 109853763802303474 195699400128308834 289296672673041618) (.w4 157978769320512950 198654115295471394 109707258225429474 60448879430539474)) (.seq (.w4 118572263876922750 45670713060825122 46374752675111842 354033306280731686) (.w4 36665399364622166 186800324658407154 241305253586207826 30752371937706922))) (.seq (.seq (.w4 36250574310810482 109846728698433210 350795012427026782 217372669303128846) (.w4 320953235953879362 325597594555189118 210202243097765642 212770448708538714)) (.seq (.w4 315185374312860881 25273174571946870 33567057096409090 34136333520405310) (.seq (.w4 245101510930923534 36250574310808034 132788257840631482 217372669303134110) (.w4 67486153308047682 325597573070128406 350795012427031458 69738709178319630))))) (.seq (.seq (.seq (.w4 156299784922007222 345732195354484138 345449801048168351 109846728528958602) (.w4 156292689668673886 134901927181491626 201858389582352742 104780647150979454)) (.seq (.w4 262831306484983394 82971834117459242 311946229973452386 321524702936112766) (.w4 185003480819111182 59041934096665074 353241774097750 49329539888522710))) (.seq (.seq (.w4 223568859903100262 107600224406939378 354028860718385086 345732371369496922) (.w4 45537818228462731 324898984017988662 267195767676019714 354028435605886806)) (.seq (.w4 61997133577229451 115485432462249502 123502637325952162 15552297802597422) (.seq (.w4 156437219762569230 71848087745659662 83393595537954674 67493420381832470) (.w4 107603746297677406 35441213529461082 129840578834533957 10636514756332754))))))) (.seq (.seq (.seq (.seq (.seq (.w4 351211654202335478 69736505811469042 82825109295272346 83393595537949538) (.w4 67493420381832470 107603746297677406 345724992615682394 129838353982718959)) (.seq (.w4 267194891275798702 274232890156361314 127156645025742946 179942948482387154) (.w4 493055827709366 27518953058542386 83393595537950654 67493420381832470))) (.seq (.seq (.w4 107603746297677406 345724902421369178 5567126025700495 33425155632202470) (.w4 10635298976760750 5595245271388506 197673874821285061 123501026549236706)) (.seq (.w4 5562655118002246 132505597416637570 194995838222535530 132788257840632574) (.w4 118572264126874606 82825762173949986 45670730205693822 27521001827935270)))) (.seq (.seq (.seq (.w4 60448879505119062 267194891533487486 36526216609998602 351256137476674698) (.w4 51723640537814633 89406100066077602 354739677778219722 267194891316956210)) (.seq (.w4 132651093705271151 311953686238013294 322788063375723818 85499430840371526) (.w4 84374858069248310 46655944176109902 49338889980282134 156721911500178790))) (.seq (.seq (.w4 210192278851492050 121528665948228594 351640768796763982 351256137322269710) (.w4 161077021403193469 330664144232059354 132788257840630066 45389229458525882)) (.seq (.w4 185002742337440822 210199592967276214 69746229570507098 249427660867970826) (.seq (.w4 156289726007550850 156719704010199390 161783757190302770 98029980982910790) (.w4 319829938869176494 36672619145920954 106335326593420338 37230187574006438)))))) (.seq (.seq (.seq (.seq (.w4 64248577115750402 279583449534106210 91840447579496614 26257336294245670) (.w4 185675545738020074 346143867788656686 131097900492325234 27522333114568014)) (.seq (.w4 157133455313774335 245798421019426830 196965767944930146 326303060292347646) (.w4 27522333250487990 82688387723765582 51724224781423466 351634743138782158))) (.seq (.seq (.w4 278879762092328342 210202109850886310 238901893025829210 156435364323331066) (.w4 91383773592097122 65516653202049626 207105013337366342 15554720243063622)) (.seq (.w4 92256415255036310 324194484815988910 91841169142386074 107876700341732726) (.seq (.w4 302664943249982754 223569654546767626 210192278851488718 104789864170983770) (.w4 167834550998861758 50322617831326638 174869183347099382 351641043572032958))))) (.seq (.seq (.seq (.w4 353718451886429322 349947258865525502 107876201856699642 48630199057060806) (.w4 223569654551747258 107598579604587278 33144561188415310 293789509128750138)) (.seq (.w4 276198727547294570 326345601883383562 116885978063381245 288869542613157574) (.w4 158541895209787146 223569654551743502 156295395377882866 33145806993689586))) (.seq (.seq (.w4 293789509123900390 276198727547294570 326345601883383562 345725293197987149) (.w4 216533913810018323 6263507856858142 131103569745610926 160234722425114358)) (.seq (.w4 167834572472783310 82692240153051366 276198727589497518 95776643545767670) (.seq (.w4 302384288446874902 116434376504443746 107173893048439634 194994287765032586) (.w4 181638622 0 0 0))))))))
def a0 : List (Nat × Nat) := [(2526,9107433332190282477897012095475857),(580,2746531360576643152042811471179389153823685881106027511824),(2515,8855369462631025344542),(369,6133031637890728028343233490595116467209986128),(39,304914270863517553046640774011266305073177),(607,6066129402295136158918626335777171382692044880),(1314,72542928527591307846615070),(2272,4259886082396037994744124573838740451856859142),(2318,72540899309182006130638878),(2052,4995647349212397935588105970151759002634551324),(2162,1569465518030676868476714812221806712234368046754918039581),(1385,830061931145829004790036289507024010673046591179862364353467091272498806255616011)]
noncomputable def s1 := ReplayFast.carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s0,ReplayFast.get4 s0 0) p0).1 a0 = true := by
  simp only [s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : ReplayFast.Good4 f s0) : ReplayFast.Good4 f s1 := ReplayFast.splice4 h ok0

def p1 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 30478954170095013 267199349436129298 293789509096769470 46093105999710510) (.w4 156720167877549738 285067481987786338 161640688417183578 218502675268833790)) (.seq (.w4 78182490223741718 122515718201612046 49197040155829246 278874522232490794) (.w4 302664943249982754 267194904387591946 106330456100509526 294776797614122738))) (.seq (.seq (.w4 50322617831325926 174869441075677486 345730069061109182 22588880146440651) (.w4 120686096397566050 219768256216108398 122374989295593178 178105153490849178)) (.seq (.w4 304346302644295758 45394434958892690 97043835021757494 46092087965058494) (.w4 293797936089595906 210199592919045258 354035883033825626 65941523199796834)))) (.seq (.seq (.seq (.w4 252275996007277274 253541881806390110 260019160590652198 211186009523953390) (.w4 65375589223172506 57353595311031958 46374400468388146 324901019568375082)) (.seq (.w4 156439513281930278 260156956028113250 27523183470903742 118573715644686106) (.w4 350793835565098798 267194891303982934 325641914596796238 492802651790725))) (.seq (.seq (.w4 37226214721781762 30758840187558606 156575229685601082 352899730965466062) (.w4 12849995937157718 181632515567846514 182753287363825334 183734197768096046)) (.seq (.w4 48767921374697114 345729794285833514 82545644636378215 132510906021776386) (.seq (.w4 29204053218366390 245095386090766346 293229686187301574 123498063080001886) (.w4 132788257828308918 134904267949677570 199928341921467286 118575042694552802)))))) (.seq (.seq (.seq (.seq (.w4 105764555466548262 352904034757976258 185002866891096510 351635898354041614) (.w4 345732444280659370 82545644636381327 214979651109063682 33567035746881206)) (.seq (.w4 34410330935591742 27518953054214966 156297134937671902 42292171470707511) (.w4 212405482101338 338545267371344934 293230605223265294 79874131786141110))) (.seq (.seq (.w4 30052270804635326 241999780149531558 325599364214492922 10910773965031594) (.w4 295066914209729470 107600224406933854 280138449573324554 267200925778381954)) (.seq (.w4 345867160406004874 324338390863554146 83256245864729586 115480767885019450) (.w4 243127303236429258 289991083277621946 79872486859409066 132788206435116718)))) (.seq (.seq (.seq (.w4 45110413295423158 260156603784037646 121530259330768666 210198261663076710) (.w4 351643319961981274 260198982356379470 331932731491425397 87893935195755346)) (.seq (.w4 155590037272202238 319826339764838786 111114632996784866 15692704651480182) (.w4 156290099978111954 8097299844898218 54404004993631266 278879762092328738))) (.seq (.seq (.w4 52435385404563622 26257336293721366 108586262973318378 302659260946259722) (.w4 116575036683391330 87897392885733398 15700779318184674 306325226103574262)) (.seq (.w4 267194891349723306 293789509091791306 106335700391894794 320953253134272094) (.seq (.w4 108023758856758882 280138028756704478 119700839582862290 267197794870692934) (.w4 276198727576126222 349667072538779382 279578334467001338 320953253134273322))))))) (.seq (.seq (.seq (.seq (.seq (.w4 185007367971742082 210202144392161102 251473258006253914 196867112496993753) (.w4 317014669402377170 82691428638336814 107885955927835934 301820075831665050)) (.seq (.w4 354030797934633362 156295395678955274 273355061112933362 251430750843509734) (.w4 210199593135710594 351643319961981274 71380381280078 279578334459011230))) (.seq (.seq (.w4 345729579673783290 344180530831335811 110834510863476274 349665358573150594) (.w4 108582264401762950 279584257218905378 156575229797409698 27524884278484394)) (.seq (.w4 351635898303846230 37225149594150734 345729579665522690 107878534293004675) (.w4 108580963207682766 106331950648993502 345732195172945658 351918906599581403)))) (.seq (.seq (.seq (.w4 206824281239884603 240740551469106026 27522333114700126 156715310163759702) (.w4 106474229135410194 45813417615367286 206676392610308862 35968107263629678)) (.seq (.w4 110550227187469326 160371207895852762 37226077409317514 64248323712679938) (.w4 134901927284901150 317197665002131814 111113404743093349 185568685595364306))) (.seq (.seq (.w4 30330034914400622 267194899939396770 71663711486734 276198727558963358) (.w4 229095997291696730 30475973681941565 317155303739033266 173184469806422706)) (.seq (.w4 160371207895843858 33143762534077066 199926567953040418 156715310163759686) (.seq (.w4 78182653518578707 189752298630613566 97610048955029722 207941376612698090) (.w4 46375061903313706 107884508347047758 14286845871332026 48776219477345294)))))) (.seq (.seq (.seq (.seq (.w4 267194891302019586 293789509091791310 281239366937938094 302236030489004606) (.w4 107878473943949706 242008850869197018 79871653539943698 160378522087918662)) (.seq (.w4 82692240153051214 164598593889830174 349946150795808506 260162457990398994) (.w4 27524910278972554 350791473373714262 108159849149998690 241436228674328542))) (.seq (.seq (.w4 111115509399486818 106470029583649910 196830777096349442 30480435965528286) (.w4 267194899939399446 12745738530786254 293789509120099126 276198727594084654)) (.seq (.w4 156715310163367474 185007367971210258 107600224708011854 351635000655681746) (.seq (.w4 216495788672493158 6550961249256066 32731084876483742 102537982681091190) (.w4 214839141187390534 207942866768823986 2753376857562538 293789509120098534))))) (.seq (.seq (.seq (.w4 199926031124990662 156715310163628614 185007367971210258 210202144392161102) (.w4 207979593186479090 350235459747389017 110552769869448030 223569654393539570)) (.seq (.w4 33144561133752666 134901923006316546 306325830368072038 77342373164515683) (.w4 345729794285833190 171074936225825763 117134589317817954 119562309804033974))) (.seq (.seq (.w4 114210909226865814 62135981324963150 86062389363672958 302237069871090070) (.w4 30050642924085642 242008851001183226 267190458812142378 37225149571203854)) (.seq (.w4 46094051003269122 134901905739030186 260162457816338790 350798921031160970) (.seq (.w4 156295803474351958 112203301141944086 240737622178602286 345730636202713154) (.w4 207096814228903519 8021967833014 0 0))))))))
def a1 : List (Nat × Nat) := [(1314,8855090239454128373790),(1848,8855337937433633751070),(1398,1109271353555622951712380411968),(2144,72540641054764974196916254),(1230,33617570886652768227919953613210012113985018642440),(260,179609784515394357772232919941460679446135178919518255),(693,18743040535898481320129),(2486,1551065095496549814261638507938599422180912738326484197423),(1477,626470201294220435168954941470),(88,343041848662258382703259097972499836657756),(1353,40926818776454517457465018085436975582654602772544),(78,4868174493748496428548780753928220),(1431,1563299617546165757842743147012385848460909737414418997264),(1867,733719240441040756291027942289744705298472)]
noncomputable def s2 := ReplayFast.carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s1,ReplayFast.get4 s1 0) p1).1 a1 = true := by
  simp only [s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : ReplayFast.Good4 f s1) : ReplayFast.Good4 f s2 := ReplayFast.splice4 h ok1

def p2 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 86064365250743357 353752900631339774 113787365476994042 105483677711404198) (.w4 28922393771966778 42433514562454446 64248323712679938 301812662874211614)) (.seq (.w4 351643418818321634 223564783950702322 11093627988808026 30475814768158533) (.w4 110271299005385890 105766054358751194 267191240675230010 210192278851492050))) (.seq (.seq (.w4 354035883033825626 33144561126020234 293789509128750138 134901905739029730) (.w4 233379060123902338 120691001345770118 202593210168970614 345021446940336526)) (.seq (.w4 107880101744412842 173187978567293146 15697497954395922 134901905586981966) (.w4 267194904369763890 210192278851488718 354035883033825626 2753376981292170)))) (.seq (.seq (.seq (.w4 260162212969120802 10774923249296994 281830477610819354 2745220937879910) (.w4 271096707130785794 106475166393900122 322085368022374726 254251848495860670)) (.seq (.w4 211740670143961418 99856544526438898 92256415240495822 156575225456691374) (.w4 160234722201902506 37226077137342926 59181739772149762 46094639230552366))) (.seq (.seq (.w4 279443257745546922 100565467483540430 45812975227962662 95817596083963154) (.w4 13023515805027933 15700779085797702 113790371891711626 106335326729472674)) (.seq (.w4 97047463965295374 294079492653384990 238901892939321702 107880058940886030) (.seq (.w4 95817595930878362 122512462681024049 46376071256411214 320960374428730658) (.w4 27517424070103398 345730605889159246 10625785777785507 82123698254842846)))))) (.seq (.seq (.seq (.seq (.w4 5278495805346966 199920125775642626 45390762845475402 79870910641940210) (.w4 156295395394260134 113652189887663090 351641825315592190 260161676141071046)) (.seq (.w4 345729794469991562 19914459845797427 60309387559764610 111675710578951850) (.w4 227649555456003182 267193598524466946 46094488833433786 71530789281450))) (.seq (.seq (.w4 216103789995827358 260162457884624138 350798921031160970 275391363987347286) (.w4 36665764365669525 105771053970427054 275353375042114346 2745220937877678)) (.seq (.w4 46094051003269122 134901905739030186 45394434958887586 185007367971212342) (.w4 210202144392161102 345726422691156314 78046992612630163 172616966973233370)))) (.seq (.seq (.seq (.w4 134760248956098094 27522333225323682 82692240153051214 164598593889830174) (.w4 216103789995822842 260162457884624138 350798921031160970 156714476931716950)) (.seq (.w4 75225833828623970 105771053945785526 122653200151288134 164600895838293398) (.w4 45109287929319162 301814900337219582 2746006718712518 293797935815132446))) (.seq (.seq (.w4 260158373423682206 156721924589163658 107598579604594090 78610839359563506) (.w4 100558354960032458 45812597270840614 354070887215990034 13023717391794569)) (.seq (.w4 278879066289282374 246508791403708430 156434487896506650 280420285313129898) (.seq (.w4 295479097956569446 160521712154743947 78612691509906366 131803881317933402) (.w4 131242812615630894 46376071416058202 45670713060820258 86484614714690062))))))) (.seq (.seq (.seq (.seq (.seq (.w4 345731434861102382 233557132783691599 40749144559787046 349670791805735322) (.w4 166566109865254706 267194891303985474 65375829689306062 45812597270840614)) (.seq (.w4 345722566009226514 283237423306675335 131665561945449162 46657546221594446) (.w4 45670734501184790 292807568195126562 267194126974780082 351638260500465006))) (.seq (.seq (.w4 107598579604596466 243413394548827746 24281995037975958 338583995182555342) (.w4 128285491269148169 74804236550737430 51729481656634334 18367812251360874)) (.seq (.w4 71809709179206 14285329882746286 9081083744947154 314197952532775202) (.w4 104780552911392506 24281995038101862 118298013080297678 210202144392156298)))) (.seq (.seq (.seq (.w4 345872928320590170 27514494928332623 295100264534449954 351641619384437881) (.w4 107598579604596466 105767471879464783 279581736006913038 167979128129920426)) (.seq (.w4 71504918287002 46093105883717790 106478240615866026 314199670429651522) (.w4 46093019985680494 166711983940504702 185002673539721038 210202144392159426))) (.seq (.seq (.w4 354070887017288026 116994843740284577 217373820432229158 107595203607202114) (.w4 46233680169863038 177546901286790754 71251390825506 9085356936600922)) (.seq (.w4 106331950749253922 292809127230505742 36240829092135602 267193740360224058) (.seq (.w4 156297985487478166 45670713060825122 46374752675105778 345727286178284834) (.w4 291124506743514726 317581660998016034 119135390012218834 266493067888236738)))))) (.seq (.seq (.seq (.seq (.w4 45812111949891906 320953253133616422 267194895644298226 292809127230505742) (.w4 185008445749534766 177586081136451778 123894219305067657 294183431786404150)) (.seq (.w4 234258741260262466 225954963153687886 46093106109817994 78047967651366166) (.w4 292805184334924786 156715310074765358 293131554505295206 293089300900547837))) (.seq (.seq (.w4 69740195141453182 82657035701781862 74948925378725150 312792592005400746) (.w4 42439257172020522 237072301312902178 9087899556053434 48629846764355874)) (.seq (.w4 69740843706950370 27522333114700134 295479097956567994 210202144392156298) (.seq (.w4 345732444235305306 171068704269308855 233237639688946106 39055767602012330) (.w4 214983662470235166 28922565356487862 14292790266363906 156430029700533306))))) (.seq (.seq (.seq (.w4 280420285313126754 295479097956569446 30334574577911978 112667164909569030) (.w4 354033997548559786 210202144392159426 82828781623643122 345731434860840230)) (.seq (.w4 253406732198649055 268607188349294062 27522333114569050 289857793093213986) (.w4 36276193852850866 113224415434448093 267193560093628610 295064989987441814))) (.seq (.seq (.w4 156295395678955274 100418720194857970 338547277394810522 105764533892615226) (.w4 78040043539727722 289854275474623554 350798920976241802 354028435605886806)) (.seq (.w4 166146026491324002 105764229179450178 196687930689782130 321236630838779638) (.seq (.w4 156297513053003942 106335326593683806 24281999448542138 50318739631837862) (.w4 345730069061109182 314199670585861035 295479196533072810 272736386))))))))
def a2 : List (Nat × Nat) := [(260,42207167540248480421720857255244046383),(2498,1080926038143795230),(1314,4169401052156565643293),(2405,42014341619149721571811359),(2096,4169401052156565643281),(1563,33400382892411975585619035386338861072),(2515,1080969471269118016),(1584,77078355985288993902248013),(1813,958226043818961340962395357208),(2338,10912567792656830175518920904106061),(1605,4460492077566595730139357702909569181260513304),(101,335256694477095398111576027398801902767241690465296400),(1261,1080973869315629120),(2080,66465477031473274186865426699538259999)]
noncomputable def s3 := ReplayFast.carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s2,ReplayFast.get4 s2 0) p2).1 a2 = true := by
  simp only [s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : ReplayFast.Good4 f s2) : ReplayFast.Good4 f s3 := ReplayFast.splice4 h ok2

def p3 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 276198727547297921 349806498987222626 107876700341734186 279584256988089358) (.w4 349702561828512674 15556713065811029 9080933421091794 349671878431801634)) (.seq (.w4 292812945298229418 166711983873132846 185008433171731382 267200852716757038) (.w4 350791473373714262 74526351230871138 83393406594518566 165162659382397938))) (.seq (.seq (.w4 34276787737269770 278871339772478234 274509160394987726 128854286676333898) (.w4 106046069292209734 261842099247579586 130115873450164918 78190294416034678)) (.seq (.w4 210196217155490150 167271605510671310 69738623332060850 73255784776665050) (.w4 217372677908268342 107595203607202114 46233680169863038 156293054717436834)))) (.seq (.seq (.seq (.w4 22634102162401034 258051855191712601 28922565361341526 24419189276606466) (.w4 77900560007892594 30474444525734886 198555962430000846 6551468135487065)) (.seq (.w4 352065412363658030 258190797311640578 28922565361342570 40462726078201858) (.w4 156293763364356790 30472911222542686 198653260570208023 198520971307062902))) (.seq (.seq (.w4 210198261435272910 82825856650520306 83393595538213774 67486909211411734) (.w4 320953253134272094 351637384341294742 347977508387399266 156293020337767674)) (.seq (.w4 29914491510037930 244672138638590710 156293763524402502 182994833011056042) (.seq (.w4 316454120344980418 299570071299102546 164881876891017622 100565089548570978) (.w4 217375495413762514 107595203607202114 46233680169863038 78183022816207778)))))) (.seq (.seq (.seq (.seq (.w4 104783829642711930 191719677120030310 200625221971287674 51159518093976570) (.w4 278872246029978614 261842099263438878 103234918685016758 156713579462076186)) (.seq (.w4 167129012415566174 60448879502496402 51869918577624450 73255784776665050) (.w4 217372677908268342 107595203607202114 46233680169863038 133498353297990562))) (.seq (.seq (.w4 103758746897944922 130117982184999002 1059600829064982 223565574298862210) (.w4 60448879731611478 217372677961615666 107595203607202114 46233680169863038)) (.seq (.w4 351636147388752802 223386269129970010 211589584192050 493433775653614) (.seq (.w4 156435398630119970 156295395560463786 345873108935707634 12174396203368479) (.w4 47217433900941858 107739351304576190 69738623324192798 267194161105536694))))) (.seq (.seq (.seq (.w4 24002156326618562 118856878418896626 45670713060825122 46374752675105778) (.w4 128845683960251682 1101266267481866 109987728311652041 59323379043339926)) (.seq (.w4 46093153124549926 316592756646446362 1063440604667514 302939821067934910) (.w4 128853672499415978 227934578217651918 196970488092501062 22599145184626910))) (.seq (.seq (.w4 106333587132058842 49611809398662898 82832166015798658 217372677925570198) (.w4 107595203607202114 46233680169863038 351637384339334050 51123583383184994)) (.seq (.w4 315184841529959410 70860548800962 130115873193794834 352198921374075766) (.seq (.w4 223566278549251746 60448879502501618 51869918577624450 217372677893064006) (.w4 67485019425933634 320953253134272094 156295395679735446 345732195124972530))))))) (.seq (.seq (.seq (.seq (.seq (.w4 198653269160141811 198520971307062902 350794604467523282 104077900283316158) (.w4 45812597430226226 57352586041820434 131388240095675686 345732371266211534)) (.seq (.w4 217518131462708415 104497819420531722 334747331097854602 353186420107321986) (.w4 106333995249110066 49611809398662898 59329005460458882 210192128210830178))) (.seq (.seq (.w4 45812597430226226 57352586041820434 131388240095675686 345732371266211534) (.w4 354308884016045247 133493572974741726 258889966388315398 132366891496443598)) (.seq (.w4 121669403436588458 82834743018458774 53270550282438294 345731434860578078) (.w4 275079330200591551 261842099263445030 130115873193788206 323769948726299510)))) (.seq (.seq (.seq (.w4 10633581287253786 83393595538211458 46374400487786078 156439513022924050) (.w4 350791473423913314 121671568283995826 22634101985847050 132366891625549105)) (.seq (.w4 354704301426544986 156715310334549046 24425945016370094 170194709605454178) (.w4 78181730230142782 240701485618505314 352235531553023842 44690872029872685))) (.seq (.seq (.w4 316880095105057858 33149023609228878 73901369787190 223569401088639278) (.w4 107745192566002250 156575229871719094 156715310163759702 315748526150452074)) (.seq (.w4 49611543233761966 133500212966132642 170223398844569054 132368712387855718) (.seq (.w4 121669403436588458 156295395679735446 348863600170044402 253261175552018705) (.w4 133500152883905790 47641218285770206 210193824871548190 69738623238999026)))))) (.seq (.seq (.seq (.seq (.w4 121669072781510326 267194891531259570 348863599868970342 305052476807915289) (.w4 295911222976120630 118855190526371518 267194891327048690 101833203517072994)) (.seq (.w4 323598795427356854 266207530064745134 130113498127730486 107603690696021514) (.w4 49611809398655906 104365001734163842 345726409830237542 295903676730873355))) (.seq (.seq (.w4 325078964388566278 10625785616733565 240732717475079151 102811030979782487) (.w4 39477842846328631 270427983702203078 20760074673127426 267194187013227574)) (.seq (.w4 30333973333480014 233694605893633094 40889022938940042 270467037932234582) (.seq (.w4 91271226957961109 46655892731007458 188098185147262134 109426534739945270) (.w4 267194161215115618 134901927083968446 131380882919588482 345726410033532290))))) (.seq (.seq (.seq (.w4 13159373953602787 242991191450913806 157560417986740226 270433116381578422) (.w4 40893137567157962 115767396852891834 199920787082650606 35254906217501258)) (.seq (.w4 211602316004294 325036856477817330 210202144249548498 121669403416926418) (.w4 134900166339923634 348821934516142722 156292990235511714 35300476114380554))) (.seq (.seq (.w4 253820062422997673 273383814549150582 165160216665332258 22876973651133362) (.w4 188131161974968058 13721907295360033 242991191457205262 157560417986747562)) (.seq (.w4 104362587877349466 134901656466037294 298687551318987110 71989027237991282) (.seq (.w4 45814981084907478 82685793715029278 242986806325482238 107031935902222502) (.w4 32869282 0 0 0))))))))
def a3 : List (Nat × Nat) := [(2498,131948979265600),(2501,188587058177726882497976169877458115734220779735605277),(2059,4868273539227877732661679910297677),(212,2576106206026129693655279318835206),(160,72542928527605051741962270),(1839,304916098694050521533270604277770300424221),(1209,163818783646217579185406091),(2502,5128766859127122518063),(2478,626470202806929990614721634334),(2300,179607592117949483907648982583647603202195672963342364),(1891,188590712389011357589207594827141235476676666343932044),(1410,188590712277498101861618521641293750352597230872289310),(2309,347122412171854960928673175166452774305931),(2299,693275740406478144043527356424),(2517,5111511406141380633136337305165877),(2509,9087150927118737463872382104182848),(1336,2810083113281070383302229808801222289927675929),(250,142800953916006666680259062018336324552031621905576482455251797243377490481791550699305631095624422375453)]
noncomputable def s4 := ReplayFast.carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s3,ReplayFast.get4 s3 0) p3).1 a3 = true := by
  simp only [s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : ReplayFast.Good4 f s3) : ReplayFast.Good4 f s4 := ReplayFast.splice4 h ok3

def p4 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 89302005889172457 133499427042691294 210202144389535242 60447440636156114) (.w4 132367617215106434 351637384317181354 98594733482681954 55382561812848206)) (.seq (.w4 89300373788233330 210198261599112914 60448879731608562 132367320843619990) (.w4 48632956367742730 35300476117123714 26388440227453009 355573279362189590))) (.seq (.seq (.w4 235386762867835670 267194895644302010 165301220273751998 345724077684756218) (.w4 20618546717431891 216524885887746062 167125872852664506 134901927125258898)) (.seq (.w4 22873198402933094 133499427042689326 348821934403028218 60447440636155734) (.w4 132367617215106434 351637384317181354 353568385729111654 214002202428115542)))) (.seq (.seq (.seq (.w4 167271605256525662 48626316259035070 353648674526398954 54538742729743713) (.w4 91269882603572042 45811467801659990 82834103253927214 167271605261240618)) (.seq (.w4 133491945182135990 115731492012885242 198661743155151434 79879315865674934) (.w4 44826270997483210 348821934403030070 267194161159542614 131382158435223486))) (.seq (.seq (.w4 345722329814602074 19069953312728763 11339007882364150 123784206733482334) (.w4 28932353715409698 115763660161614150 10628972491898882 236517250101484818)) (.seq (.w4 168261303209099958 51722833192356854 107599868057552158 104784164794995038) (.seq (.w4 164878995053677462 156715310163759702 48628876304778082 60454905367299458) (.w4 345864505935072642 75231915430749794 47641218285766930 133210418741183774)))))) (.seq (.seq (.seq (.seq (.w4 109987715138653902 210198261538559498 104784164975873010 49613974053521342) (.w4 156299711917657474 348818554276224426 46094049840834146 201933662163506654)) (.seq (.w4 315185670454060865 214995472155570 233694799331661914 156430416414317102) (.w4 109850392233056466 210201358196343650 198516388579970034 121669403392673126))) (.seq (.seq (.w4 267194161215113150 345732371266211478 272963367537645659 89299626503112502) (.w4 72804797336586462 73256240232997882 46941172964984570 59613177596282158)) (.seq (.w4 52850240499811994 128853234459157922 14714972442788218 233698132024829770) (.w4 350791434719271002 156715310163104398 22872279353992890 133350284446862962)))) (.seq (.seq (.seq (.w4 325036856612296298 60447440636155402 132367617215106434 351637384317181354) (.w4 6550900266870370 3448392938756286 353183989174045914 330666794153617218)) (.seq (.w4 22880487036617990 201891996781448818 79878443979309922 134898366653732362) (.w4 121669403417838210 167129051120210278 69743579598754450 345732371266211478))) (.seq (.seq (.w4 108582213101060739 344322775966750394 347976590441120558 253402656123848878) (.w4 217510787032884582 70482568348590 25122588981665042 132366852791800158)) (.seq (.w4 30474448936181162 345726409816736026 33150315619657318 238625477420456558) (.seq (.w4 278878769917527134 156719583757671702 9925216550850910 108586657221280558) (.w4 198513519652053398 8102912469074734 73558017114218 23018505999162570))))))) (.seq (.seq (.seq (.seq (.seq (.w4 299985845545279698 115762556393688654 106893260003550906 156719751165318818) (.w4 46938110659463474 79167197312779570 223002620078132850 118853111960112818)) (.seq (.w4 83393595741245138 57352585984148758 22598161597007142 107600224708003774) (.w4 351637384339331282 8101276069635682 259316748916555778 127441727769739966))) (.seq (.seq (.w4 102818912238110774 30472193963138850 319548438081767574 267194161267019470) (.w4 336859252265648410 45670713060825122 46233680169863038 350790317902996386)) (.seq (.w4 131385268035458902 353648674779500890 20481193961000525 353607005004169810) (.w4 280429536630475994 319548438080065894 336859252362645198 267194161267541950)))) (.seq (.seq (.seq (.w4 22591993990162162 45670713060825122 46233680169863038 131381729077961634) (.w4 330708464177582426 73557764938009 24708451027067566 127441728027689614)) (.seq (.w4 61011979751066842 45253324076945098 77337666078313526 223002620078132850) (.w4 30469969337847506 83389120274042162 67486153308047506 46796630112535862))) (.seq (.seq (.w4 223571294968415506 267194161159542614 351637384339326910 156721898510688034) (.w4 13169414794094178 25126424243150534 118861225179915791 267194891327048690)) (.seq (.w4 235358357323581238 315470813402308058 130121899019410794 133490274385602062) (.seq (.w4 280427599689093466 203898218826502742 243547471311610029 127448608314687686) (.w4 51444772554876246 47641218285768398 45811459084067978 60877994072018546)))))) (.seq (.seq (.seq (.seq (.w4 156574083203139754 203863034454412194 48632956345451902 131380573557040486) (.w4 156295395678955274 231972845057543154 271387854109475506 83390017994165090)) (.seq (.w4 77337232285697302 264941635725495922 107600224571164746 131380573691782898) (.w4 48629584798483074 351636654386251134 203903987090788698 9506963797508905))) (.seq (.seq (.w4 330670814404354822 156434488187358834 9539747407794774 45251167928518929) (.w4 47641218285768398 203578174960772234 104781441696604378 9503854430325814)) (.seq (.w4 48632956345451902 131380573557040486 156292264516855538 294599618626397962) (.seq (.w4 45812597321047586 130121869017417526 118860894521330702 109986637184303914) (.w4 134898366545860258 156713321460999526 131389150685894486 156299711917658770))))) (.seq (.seq (.seq (.w4 285170026517962154 10915193612862314 156719742441823658 156578446582023086) (.w4 277613939869585758 107601847986759414 65380717459737550 118862603632051494)) (.seq (.w4 345722385421373786 13591919261754982 326731491666363542 13168200338053762) (.w4 156434500851925362 345872928246141282 277607846263423363 289857011386492578))) (.seq (.seq (.w4 156292607974377642 74528228062635618 263393377114066138 285214190372853290) (.w4 277608765290648830 28922565361336706 156430463727632386 280146124689969506)) (.seq (.w4 104077900372977394 27661739097262454 133498353211214986 83392758006224726) (.seq (.w4 78040687534736662 156292990281254570 46375061950113546 277650431039046946) (.w4 299562911584559253 103835256259414114 0 0))))))))
def a4 : List (Nat × Nat) := [(1434,42374274384784672557472018319000297536),(1939,190836675097081858244348974439219923305017373682130974),(1410,337581378087915264022779548691357598162958),(2435,42014858141494585059565599),(2349,39880896818510979189500165059546554396),(2512,29319292189980327376297991),(160,1080973871463112768),(1871,21270224098189126527870271917983473681),(96,1557170383580140934773629926770252933275165993329274003468),(1972,42207857139705169682498929671254007836),(737,948683694864952419011013273069419118547915903969524591338368706211178247025696832)]
noncomputable def s5 := ReplayFast.carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s4,ReplayFast.get4 s4 0) p4).1 a4 = true := by
  simp only [s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : ReplayFast.Good4 f s4) : ReplayFast.Good4 f s5 := ReplayFast.splice4 h ok4

def p5 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 277608666574820877 82832166015801554 46376178635048542 45812597424456994) (.w4 133498353489085714 118854640819836758 345732371266211478 285628092176965331)) (.seq (.w4 293375203659418666 299283571225206202 347984149535334806 46376071267422566) (.w4 45812597278311714 60026920641824018 350974662196005842 199641429438565925))) (.seq (.seq (.w4 318421859791479106 350932996723774718 42439458772683994 70452522976174) (.w4 156575229674200338 280138814781198002 45670713033691494 118854640989578146)) (.seq (.w4 3282857278116186 10913943773840090 156719742441820510 318846550385401783) (.w4 267194891349729014 24849898258236254 285630265424678478 299563036346617550)))) (.seq (.seq (.seq (.w4 350932897962334466 106470029622452474 350791816881446610 57354239752867506) (.w4 47500712730233642 85217942958704962 320953253134272902 22591813618047186)) (.seq (.w4 351636624132087854 345724923792922454 339108281880190675 267194891226513778) (.w4 7927194440638198 8661924688756866 211129854918738 105343004549388874))) (.seq (.seq (.w4 194016371154689270 309276744670972946 350932897984874646 108586091328115314) (.w4 107602385039335282 267194161158361442 46375358265499418 105491339903304994)) (.seq (.w4 289849186054643446 27655846467928126 345726422736505994 236235494730868326) (.seq (.w4 70392392385478 106475015966752862 289857329100821898 131385268080938706) (.w4 280141254269534994 156721898510683274 277644650041642370 184018043517603365)))))) (.seq (.seq (.seq (.seq (.w4 10908029639401094 184054220081925258 22736571411010813 128849059696542378) (.w4 182749881409146302 267197558549843162 156293050328353930 184060001129799414)) (.seq (.w4 37929627355647193 187538357774909878 220256674055278 302522479128284174) (.w4 107875501745052246 278871730631938442 210198261560054110 350788879173099290))) (.seq (.seq (.w4 132370413298061670 83392758006226346 107595560089355542 75509727788730238) (.w4 46375530077688574 131380827237975330 184060001129408266 10910932841073881)) (.seq (.w4 107603222495691190 156293020381155678 297983687487200682 176142108694611982) (.w4 263532620044899014 75512901841391218 189930461144615834 167136472728147798)))) (.seq (.seq (.seq (.w4 67484315113820818 102106858183919922 45812597270840614 46796647339590930) (.w4 133351207693788066 267194161317877954 121671568091056298 75551397607450378)) (.seq (.w4 285634126409962365 156719742441816374 251540316316303414 190629621630176298) (.w4 128854265301238442 169101063863345982 299569826555168282 102106858286289550))) (.seq (.seq (.w4 211178029397510838 107595203607202114 223002619863698482 133211299299790514) (.w4 46233680193590422 60026920417305506 101090318076678490 283236680231225942)) (.seq (.w4 160516021221136398 115762242963050990 167129050936580694 102107575495234194) (.seq (.w4 96477204020528422 89301288627012918 223002619808778462 60026920591756978) (.w4 297031238850382802 45670713027397558 264208515939247010 217935241530510350))))))) (.seq (.seq (.seq (.seq (.seq (.w4 297034979938864026 156433001955396578 267194161158361442 57355296171164434) (.w4 320953253134272322 106469741817039922 72699448185955938 225394100610081046)) (.seq (.w4 169101467689489782 263532620044900622 60026843310132850 350791434673657686) (.w4 57351216002830990 102107042869348498 46938896609641766 132366333253846322))) (.seq (.seq (.w4 131386917277081002 345726410033532290 70409786919011 170925926822777230) (.w4 280138668688736434 10773863444710238 156711259881409522 188941841389494523)) (.seq (.w4 304631273737226246 209916078043237106 165023769746278550 283237508969077222) (.w4 350791434719272754 82826071489712782 85219665277028498 320953253134272902)))) (.seq (.seq (.seq (.w4 79871249900706002 243977028174286210 277611501280756018 27658926062636722) (.w4 118852875588278102 351633304103225442 85262288775352666 166000638633383505)) (.seq (.w4 233279793918187870 221170064615473806 11618803741688174 352618966089962) (.w4 214132090680311830 2744469072838742 69461056752389566 243976946621025234))) (.seq (.seq (.w4 75509289612542014 27658161455436126 350788879173099290 121669996179427686) (.w4 277611501280756574 351636624256601778 345865661281277782 60027039598618210)) (.seq (.w4 203966308213131434 128845838575403690 163047307279931730 101269395349901870) (.seq (.w4 93098245837362710 280989841091010294 118861401008177214 350791434719398170) (.w4 67484315113816850 46233680211544370 79871249900708770 132370413298058078)))))) (.seq (.seq (.seq (.seq (.w4 210202169956834730 345724906567700826 922166160037543 115759846210082994) (.w4 267191953691969822 112950383637763926 79873307414430338 222481515839032982)) (.seq (.w4 241580694292340469 222439227455511794 225819804914090666 106470029569625534) (.w4 210192282942117542 351633304103231258 82828794669896026 96900537472058662))) (.seq (.seq (.w4 45670713060824946 204044724430513058 73967082897351121 107596311901970242) (.w4 46375530157118094 89301288882341154 67107148232591582 82834820392100161)) (.seq (.w4 46233680171697758 320953244544075242 41735415058966355 211357731062786) (.seq (.w4 2744469329477634 10766484648043070 225819805123939634 130113854635575222) (.w4 109987728105739942 223002619808778338 90989743503384274 320953235953879362))))) (.seq (.seq (.seq (.w4 267194161205154142 107600224407064214 350788879173099290 156299711907696998) (.w4 267478907985962594 323769832613417886 54687163642881730 171773731736062122)) (.seq (.w4 70452526912318 352203555423847274 156575229751657142 156293020281930514) (.w4 156715310163631530 48775629890233954 330708463995653426 30469994795965041))) (.seq (.seq (.w4 349071425824952670 238201826197186238 130113498126157622 156715310110022298) (.w4 267194891327047054 228492897099294306 492583686701390 28218714786565838)) (.seq (.w4 235386698481738898 272682176083595794 348969011275703014 118855190531343890) (.seq (.w4 167271283207113714 199925756349714098 156715310163628622 197922146766366310) (.w4 107877975714637202 335 0 0))))))))
def a5 : List (Nat × Nat) := [(2029,2920983924895669484789816149352465),(2265,304914270985268955910505484481139092873233),(2493,296747327680818954689181565315105670938630),(2110,167630950962096234394749684280185683917251279403065361),(582,1109271653573455055725578657856),(1972,8855337951177529098270),(2349,4868273537415891014342730299580444),(1692,38690312137554352815611911),(1702,2676361681788062173379154175346337505025056785),(2340,190835578792438368744263335278796530986838453230460956),(83,89728082638811769309906539814109544539)]
noncomputable def s6 := ReplayFast.carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s5,ReplayFast.get4 s5 0) p5).1 a5 = true := by
  simp only [s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : ReplayFast.Good4 f s5) : ReplayFast.Good4 f s6 := ReplayFast.splice4 h ok5

def p6 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 247488271385952589 783649285151354 102537926818201606 2744469072841702) (.w4 246225525394837198 105483677392764990 156575229751665810 267194891327050386)) (.seq (.w4 134901927181484818 348969255276482918 50035460723508906 55388355808792242) (.w4 11797315297413270 246224305454655237 133499560197161294 239645527958428314))) (.seq (.seq (.w4 176704079317244565 106470566468458894 323767998714678218 48774432698869442) (.w4 118854640770557630 79265771492158 24428702652632058 167130545718758386)) (.seq (.w4 132365134684820114 156715310163631530 44969692745370678 239606941996222638) (.w4 229868396981850458 106469960865352478 238487918250494994 70375200203402)))) (.seq (.seq (.seq (.w4 2186720324288594 130113790122853218 44828959595503706 132368386094992370) (.w4 165156286794895706 109991129721410138 291442704921074330 82124256566643929)) (.seq (.w4 242422842712719670 107878534009789638 54686923278583438 27657298077095174) (.w4 109987874156515066 267194161142504090 277613588634994910 210202144085707914))) (.seq (.seq (.w4 121671568243362802 189408025686910730 88175092639012345 235384847387397114) (.w4 314338028787407482 107182263933927430 284504902194364498 10766484660491070)) (.seq (.w4 156435497296135010 267194161215115618 134901927181484818 133496819989287270) (.seq (.w4 112945547662925914 210202144187024002 351637384425180146 351499391336879367) (.w4 133495286704701774 277612008065146970 107600224589516162 22591813714650866)))))) (.seq (.seq (.seq (.seq (.w4 273773313441736458 273249442472202866 133490274385600558 289887265261687130) (.w4 156296052636981869 317614109552876970 46374997684855201 345872928519292194)) (.seq (.w4 339395937365171951 280146124712513882 178920889013965158 299286771137054890) (.w4 33150454073592846 262975923453231106 106330456054629042 10348988101100306))) (.seq (.seq (.w4 320953253134271862 75092543815657058 109848120304536386 127438433742916419) (.w4 170504341474449922 98589705212595914 325323348056148566 123784198131360802)) (.seq (.w4 106336855555375542 102107575545827982 64107375540372774 96476942027131418) (.w4 320953270314665726 277608666551879830 109852415161205598 10353051128106674)))) (.seq (.seq (.seq (.w4 27659699168808322 210202144085707914 351637384339327986 15418697551029858) (.w4 73959841615777214 156719742664905050 96759143020922935 263962760878691102)) (.seq (.w4 115759940731342538 46233680193591506 211179558446893478 320953235953879362) (.w4 277608666551879830 109852415161205598 10353051128106674 27659699168808322))) (.seq (.seq (.w4 210202144085707914 351637384339327986 256077775414077026 123788549116338818) (.w4 2609332317916050 132366891575616314 10347428792835498 46233680168552594)) (.seq (.w4 62981419798562590 130121602701002038 112945461507071810 128815903930388826) (.seq (.w4 69461894255679402 45257550138248146 79168369991027766 30337400684742806) (.w4 289852209697459918 83389738637137778 223571294967891222 131386599498386382))))))) (.seq (.seq (.seq (.seq (.seq (.w4 156721898750542610 210195151867546554 351633304103226354 289541044799869274) (.w4 108580954677644110 342776665046978162 132366891324081010 118857591487798698)) (.seq (.w4 182719251028709722 326591274099738834 82688237395190814 272680337593272098) (.w4 123787921858299166 260578708933778222 24285242203775074 167269749903789042))) (.seq (.seq (.w4 105632034391920306 133493134850328746 156715310240831682 345726409811231014) (.w4 76919220298616255 130113790381589782 118859614416080318 10353051004902282)) (.seq (.w4 131379134827138434 210199593000046258 351643319961981274 75231915369145954) (.w4 134197286211356846 109987715138650414 258328446824290470 165578705169874986)))) (.seq (.seq (.seq (.w4 182334120135692902 33144170489643702 14709591100030978 302659261023059974) (.w4 156578987848962398 350797417584591218 104643105312153334 167972037105485230)) (.seq (.w4 174869973589627546 46093105959734426 267194161214594730 107598579604596490) (.w4 116143658758252130 22873786947279922 196967679208391338 6262863454083898))) (.seq (.seq (.w4 119418947980165986 174868174145258926 156295395457959870 8097518895434738) (.w4 51729992714879434 276198727576126986 107882575531540898 279578334330823066)) (.seq (.w4 302378481620685154 267200852773637798 132372582392080114 188282125956616550) (.seq (.w4 134196740691009349 30335759988098634 189088484310191102 293789509120102746) (.w4 46374752886135566 212457298658594 156438954734590598 134338711046654990)))))) (.seq (.seq (.seq (.seq (.w4 267195209142571622 192040397246932578 60031370031465722 279578664970297858) (.w4 46233680210108826 267195209156469666 10773192304862818 24426658189345634)) (.seq (.w4 293789509120102122 130675155504270330 278879487326757266 156719742441824422) (.w4 60034620354045538 273382710747243695 222021361489745894 330384898222260530))) (.seq (.seq (.w4 1909781038959666 188239588304166682 223565230713147010 106330456100509526) (.w4 166707581637961458 8092489659784618 50322617831326638 107885079754507550)) (.seq (.w4 132372582392078746 232961473514639718 109987221195129814 28220376948473870) (.seq (.w4 350649692136741190 216246421595953698 7676672338103854 5990214709093946) (.w4 119418947981214562 69740762142676438 167973476000143190 351640768774083226))))) (.seq (.seq (.seq (.w4 71582079975530 82685235109503134 9227280081160902 302659261023059974) (.w4 156578987848962398 105633378613796642 350791434728707302 132372036714431894)) (.seq (.w4 31040829399344738 278879487317050058 307130907043369318 222020459665891182) (.w4 245242076528313182 290696926676717290 124204082809212462 1900271946506106))) (.seq (.seq (.w4 280424876639847186 238904955237504230 108582264618288422 279584257218905378) (.w4 156575229797409698 350791473373714262 267195209154240698 33143925470865162)) (.seq (.w4 46093488362553346 188282125757783722 106749855429235793 12464671812947402) (.seq (.w4 107876202081231246 11474999562015066 60026920496469554 203300642832319850) (.w4 165779826 0 0 0))))))))
def a6 : List (Nat × Nat) := [(2256,2799195380505748072994299665588230),(1979,70729798246281318814302346),(1945,187856804153183992473720918808951810940945),(1972,18910329650905789794642113422547658659033445031953),(720,25613652666680502655573421348871215661020964091035077190066240),(940,131954817736768),(2347,116972981842062199070367886),(1518,1287496027830583403683017646086),(1337,131950656987200),(1264,956069958822908078561425761300860438210734753844810233278504354849349447001890820)]
noncomputable def s7 := ReplayFast.carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s6,ReplayFast.get4 s6 0) p6).1 a6 = true := by
  simp only [s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : ReplayFast.Good4 f s6) : ReplayFast.Good4 f s7 := ReplayFast.splice4 h ok6

def p7 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 276198727547294657 2749163594648562 267195209304965122 32973189029111398) (.w4 134055814283592494 308572541803240498 203157002115027450 57353165887315546)) (.seq (.w4 46655403230959262 90285858421409062 240734787679102686 60026027155464258) (.w4 175010711122289154 122237503180178194 107598579604592850 131946285480086478))) (.seq (.seq (.w4 2755112247562882 71663707685530 93521721065152670 276198727594085038) (.w4 188240507555221170 122276248212803942 235383730634425113 302097118401469522)) (.seq (.w4 130678071577223358 119418986866744102 174873010307666850 166711709097985982) (.w4 276198727547297978 156715310163626902 342775139099715170 75087540205486794)))) (.seq (.seq (.seq (.w4 268741590573588418 46374752938561254 203719200269732358 108587839498166626) (.w4 339397354724594610 62701796055777970 165158554375883054 199922625175423898)) (.seq (.w4 127723061102315690 181484240391317230 276198727558955794 134902223665696490) (.w4 293789509091791206 131943523678748966 210202144239979922 166714286032884058))) (.seq (.seq (.w4 350693187445395122 350651440378094105 175010711334883050 122232636982231334) (.w4 70452671352570 166712520975650470 210202144392154802 267194891303981414)) (.seq (.w4 28641278445725282 131520353265714282 210758303775784962 300548263020405534) (.seq (.w4 108581783614328010 50175511207156686 306747103465251626 131804087462731126) (.w4 109005954408975738 95211013307176790 345731434860840230 213015419831428710)))))) (.seq (.seq (.seq (.seq (.w4 217372446124348866 57352586087173106 46233680171698086 320953235953879362) (.w4 347279112621762146 95215325551594758 347314731604837670 213012186646390201)) (.seq (.w4 45814822121050630 46233680180610322 339856400672425922 239893081183290549) (.w4 77899434709159378 125893520987591558 306745664763404014 46233680205123930))) (.seq (.seq (.w4 109988943557101506 320961697093192570 114319483068288026 156292264637571878) (.w4 69881117396241350 345724236495127830 226104393844827579 42440232096832678)) (.seq (.w4 339810667788960826 316317248249594506 30475123086009962 322925523644524174) (.seq (.w4 156295803519963486 345731435013540890 42433699237242511 113088252173687330) (.w4 258749031390055522 162768984972920998 312375065255939066 30473121811865914))))) (.seq (.seq (.seq (.w4 110411396764866470 347273147876319042 68895770319327582 211178012217117330) (.w4 320953235953879362 319410144421153778 196655204428488054 49612376460560150)) (.seq (.w4 51864292361438902 162346690782758182 85077205470349250 336577398461671010) (.w4 162349865034779994 46233680180612122 345724236517680034 334190527234483575))) (.seq (.seq (.w4 46233680205129078 50179208113791906 111259141484907090 210196208520078710) (.w4 320953253134272422 49757103022909026 126035654345433614 156297079293682550)) (.seq (.w4 46375908022622038 265406269552133410 125471179880598657 267194891450912402) (.seq (.w4 78607759787664290 109565369655168670 192504250370689834 109995093923798521) (.w4 346430866126216682 92113530187221942 45812597378978430 68190588120925458))))))) (.seq (.seq (.seq (.seq (.seq (.w4 16255667425050706 129552171914166278 321799503686603722 46937874411102930) (.w4 64819120453518642 320953253134272422 69316539580222034 345728054824078822)) (.seq (.w4 107179222345950822 92114664283645410 104780453840096242 46375104965578338) (.w4 69316050139809058 121389904126613334 42126266848055642 30330163866698754))) (.seq (.seq (.w4 156292251509395102 345731795595101366 44409886972876127 19351411091637018) (.w4 109565305240486434 107596956184415898 46376071362974046 45670713060820258)) (.seq (.w4 109991116833629090 346848641750045987 131660845959545478 16821890120750370) (.w4 301109928776115266 71663856066978 105063810089297138 58908592518010898)))) (.seq (.seq (.seq (.w4 53271095744333462 83393406491755806 167129050966983958 305193197062655650) (.w4 160794008566303246 109991318657240058 162769319881152030 46233680205127994)) (.seq (.w4 156292685279077282 58944378452910486 78603607663511985 345724932329638330) (.w4 915435776411203 28643285278592430 24140492954340926 303510527709613034))) (.seq (.seq (.w4 56235082777168938 115195354415041434 58901866600406642 68893060235593242) (.w4 104782085940251066 129550389309670162 121395315821579258 199217271435628890)) (.seq (.w4 299283635705811474 95215325470591570 345731434860840230 107181129043650150) (.seq (.w4 346427125292672482 69314744336846434 125189700424108626 68897415229148146) (.w4 104788854796518694 209739482993335670 40467179966368746 121955048932574458)))))) (.seq (.seq (.seq (.seq (.w4 266910684725191086 213008166780998902 68893060132310002 46376028303067946) (.w4 45670713060820258 69877007027086242 2887942538071010 108589320990033130)) (.seq (.w4 345724021802476614 103382303752693350 44835243310753443 199639925372847230) (.w4 124766942443802102 107313071534180646 316307507265611178 125891515165639930))) (.seq (.seq (.w4 156291362700725594 320953253134272818 178254648373747062 109009338872437202) (.w4 339106984675841878 346611800338533390 188802903403865301 68893060132312998)) (.seq (.w4 125860262056102458 281551107262718830 339106984665622138 156295803475272774) (.seq (.w4 320953253134273562 178254648555801506 315016261064136534 120543898895058490) (.w4 24137774298109482 236801409104808938 211178012217116978 107595203607202114))))) (.seq (.seq (.seq (.w4 156292702445439146 317437082603464290 271834791804210354 36106306300093962) (.w4 104498510721520026 195986485328285062 59329005482739882 83393406492017958)) (.seq (.w4 107603604563100950 107880191924175634 345730773544542614 235383468628018747) (.w4 258752068007691466 118994703926363262 77908325299588410 107602402220641254))) (.seq (.seq (.w4 107878482573201754 278562571520385430 103520319055398458 299283236302818358) (.w4 156295803473831546 320953253134273170 178254648373747062 300520299763406678)) (.seq (.w4 168394442962175750 121110950442109078 45813379110209330 46375104862422290) (.seq (.w4 162342825568044322 258791611917470266 124914234246108733 107596621144722778) (.w4 241013082 0 0 0))))))))
def a7 : List (Nat × Nat) := [(2176,4077108516051880878847607393476636),(1493,16106758208),(1885,5152227257054758231659926423584784),(1367,2230335888117053650570959539476176718241710139),(400,745941156026196841818757383199632766771354),(1266,42207187820193084105705499248136929310),(2472,76473450353623910285656141),(2410,63475788845243613424555147824384688187),(2462,345761282622888044145150624830819261595678),(1838,2623812725040548957966022362453520666152649499248561586206)]
noncomputable def s8 := ReplayFast.carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s7,ReplayFast.get4 s7 0) p7).1 a7 = true := by
  simp only [s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : ReplayFast.Good4 f s7) : ReplayFast.Good4 f s8 := ReplayFast.splice4 h ok7

def p8 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 46233680179305657 345872928285467554 212208134560955 238199215098502902) (.w4 331651870624916334 223564783900892970 27656726892056922 199217271565657762)) (.seq (.w4 258755005740812226 46375908154215330 345732195325904162 124914234150528211) (.w4 299288390190047026 156292264643861690 320953253134271862 178246161700424610))) (.seq (.seq (.w4 8630748914456406 105349562741096470 87327940091511434 209069179039060650) (.w4 199219801302306430 107881265649226258 302524364729160154 126034146734577574)) (.seq (.w4 69886782597828318 223566274208797642 87611189083443546 99152259988523666) (.w4 27664711177798950 94616217518677366 67486952424015758 46375908005447590)))) (.seq (.seq (.seq (.w4 46938716462187810 345732195325904178 65804618000802923 189935228787429906) (.w4 57352586014295722 46374812788787110 45670713060820258 83951339924294158)) (.seq (.w4 324902286583989534 132615695856895938 328833839537791346 109004451292456150) (.w4 65374373758436918 156292599630597502 104787652447509930 46938716278170642))) (.seq (.seq (.w4 46375104862422322 328878876800386338 305902966191492713 69878591949315906) (.w4 121530873799051642 27660356160130542 267193405392227234 67490040345598162)) (.seq (.w4 46233680196339622 320953270314666510 259168996660323938 33284899382435466) (.seq (.w4 24428302953546190 28643688920973614 103656675851838038 109989583702527642) (.w4 85085666689488742 223564783859599302 51863158218492954 46233680205122446)))))) (.seq (.seq (.seq (.seq (.w4 156293003211252642 326724890374115846 345732195222751814 328553279445177603) (.w4 346991793264987070 13591752818492266 109990360898669466 270008017757738190)) (.seq (.w4 45952196651976890 92114097068508766 83391916250437462 107603604563100950) (.w4 24423728838937506 131811006568662250 345731611012567386 115195247285017919))) (.seq (.seq (.w4 287741022620552766 346855763061712530 267194139851424894 210194765456414930) (.w4 269408350943906722 106471253670175294 263399531858037814 156575229724663290)) (.seq (.w4 92114097068508766 52850274830194518 211993174279402 189222298574857638) (.w4 45812597378978430 131803971512239378 320953244544078170 106469938490615394)))) (.seq (.seq (.seq (.w4 10769688736375586 270008481591928290 33285766812470318 339106984637301562) (.w4 67485028016128694 211178012217117482 92115999841390242 166567737657857878)) (.seq (.w4 45670713060823558 27658114165187490 345867160255536922 24850750617134690) (.w4 197109919912368746 126879976095023238 210754468524132202 17663123936580578))) (.seq (.seq (.w4 123219684705108306 247495589935644694 104508187260947658 215125576843724454) (.w4 156432937435990174 91833270796882274 92114097068509842 162345776107424326)) (.seq (.w4 320953235953879362 280138814629940210 30337675502096742 129558296344339314) (.seq (.w4 345724953857696838 107179222034392678 215266494867246034 236790839190290522) (.w4 319967674320493386 118290187529689714 286612820898414930 129558296282336926))))))) (.seq (.seq (.seq (.seq (.seq (.w4 104779904302515678 108581783626519810 223566274208797030 320953235953882966) (.w4 189267288198549154 156296091166778853 158551606319028703 34551064170011102)) (.seq (.w4 235383464332821230 33151832676440906 24425945016370282 263784349087764834) (.w4 238909172895384810 267194899939397978 354730096008144739 232995716039246738))) (.seq (.seq (.w4 7679859054019150 87334511487552714 99434074334891542 210198261510244534) (.w4 89019753558771138 8095676308194146 156571201215987714 156433074969448098)) (.seq (.w4 258047864012645986 99435053502636890 107171599560934582 107031605330517266) (.w4 131807480546136414 322925523829984250 94651108538649498 46938716462188914)))) (.seq (.seq (.seq (.w4 109004090428163378 70025475404533026 106332947314710358 156298775534568742) (.w4 60167064144684642 346848555911423414 238909374935662598 156292685373706590)) (.seq (.w4 186130376103002978 182325418465100718 267194899939400978 210194765456414930) (.w4 335873886953383526 128284056799743178 107313092987259010 99576611459633758))) (.seq (.seq (.w4 493038638662382 77202666504002378 112381021311010454 156292994586187606) (.w4 261708885682136674 43985531054528174 287316800141853754 190065984466393870)) (.seq (.w4 238909112994175618 267194899939397978 123216038588093723 17241783404528166) (.seq (.w4 51168030805786634 284785535396282374 165864187520160578 33149242791108854) (.w4 261849422151877066 109009338872435038 46233680171697602 121387486056220138)))))) (.seq (.seq (.seq (.seq (.w4 156292410415189666 284828042968373078 70161153688669717 76635477328202666) (.w4 107313092987258494 157419667643506590 276060597154814794 109707872280054642)) (.seq (.w4 131805758173677714 109987861208566778 85078700177695706 46796647334093282) (.w4 30472992769774098 70025475404533026 46376247539603286 129550556989556002))) (.seq (.seq (.w4 189230785230605066 345870475939614074 226098645973706338 345725250164689050) (.w4 276092470218754203 76217774589414933 115201470458831266 45670713050072530)) (.seq (.w4 162912874953253794 345872928330555706 228911842226904195 8100241804302670) (.seq (.w4 209072859804925954 129550556782202526 168677489742252810 109989536208456726) (.w4 85085666774944386 109008007391414214 59323756968744790 211178012217117138))))) (.seq (.seq (.seq (.w4 107595203607202114 90573887515986894 160802375162463542 162772137398045690) (.w4 156292685404119354 99476775099243894 280990897434858461 320953253134271862)) (.seq (.w4 99680327558046010 192462533368417322 109996077574199338 128288837189834462) (.w4 14857965056625686 34413925823219226 232857478174277938 2744778461745746))) (.seq (.seq (.w4 243694427919156466 123215686087548662 69602859407711430 107031605162609618) (.w4 109008007535595874 59323756980803414 83393406492017958 107603604563100950)) (.seq (.w4 302517947887061966 299283236262841722 156719742441819042 325318463752873570) (.seq (.w4 105766050181227554 189089519456552578 261560624258417582 302941461725643614) (.w4 240755342 0 0 0))))))))
def a8 : List (Nat × Nat) := [(2330,2687561061861451582455407686075367748531208238),(1349,2687522945583977307611737089592128111855616046),(1885,628933991339692166950674612254),(1344,345765935063003682788471108017832986148911),(2520,5152048990365034878926911988932670),(550,3166978075990190974158640188583422627810582540),(1961,5760590602511842384714553977151500),(706,42207187820193084105705499248136798224),(698,579418507823832374085470519434),(1902,21376769845350300906160639770167453182213891538961),(1836,1743857231949105875026092245951726597980734442446604443044496555666768057498973218291386134160502148189204550180642220594055985146102210076764235869869823868940)]
noncomputable def s9 := ReplayFast.carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s8,ReplayFast.get4 s8 0) p8).1 a8 = true := by
  simp only [s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : ReplayFast.Good4 f s8) : ReplayFast.Good4 f s9 := ReplayFast.splice4 h ok8

def p9 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 104503046200433841 194716394927492150 210198261663075314 95211584535333674) (.w4 47500313259869846 45670713060820766 320953270314665726 162765621950221262)) (.seq (.w4 280138814629945658 267757025165250918 345730872322624890 59890253455533670) (.w4 285627490786151998 311244973706650470 59323525052569810 45812597270840614))) (.seq (.seq (.w4 104782352471885074 311280909544130094 27796691391552033 2744481954725910) (.w4 118290788833106394 106470033916895886 280146141867214194 302518523404813074)) (.seq (.w4 156714897815704834 265366948973318490 156860045215245922 11189517546881038) (.w4 212044780995542 165162729197345306 317719963371774834 60025464599544958)))) (.seq (.seq (.seq (.w4 162344006689431022 278596015140438710 105485129284132246 156575229797010418) (.w4 46233680169863038 320953235953879362 347975572656950222 345865644151608578)) (.seq (.w4 10629216213116514 237777221613456698 91412239404178922 15833416305284074) (.w4 316729724086850230 339116236322966470 92122656981325266 267194891354967054))) (.seq (.seq (.w4 91832793889834262 69877573908368130 16117038824105634 24425945016370094) (.w4 320961697099223394 345867151685127194 30335020242544226 156292616619232526)) (.seq (.w4 278871734977863147 123923295090056454 156714730484208498 59322434286063962) (.seq (.w4 334921551945862114 40471745505989801 185989901775873326 58620378933953378) (.w4 89019732074891514 176705148921777146 3729790432904374 156711938704343042)))))) (.seq (.seq (.seq (.seq (.w4 156295803519963486 69884261228283542 109986688699279010 60450078001531774) (.w4 189231257669666178 320953253134271938 276026792764053334 20900391056514054)) (.seq (.w4 166569408369328226 267193405296285138 85077944239719942 345722570150842074) (.w4 278871734977861627 129127378113600774 116047725135990214 215541252368181030))) (.seq (.seq (.w4 107878001463724282 22876432766803694 176704049275408090 317998199673523098) (.w4 267194891303981414 59322601589245822 45812597270840614 69884261228283154)) (.seq (.w4 109986688699279010 109010979704867710 345872928396613462 120542953894876063) (.w4 352062817980055554 121811858869650270 103517815130492298 156434488168877110)))) (.seq (.seq (.seq (.w4 265370329068409186 11195045034141346 183176400747865698 157415763380737626) (.w4 30751341140578694 346857236172308482 40462726078210930 326730306255003102)) (.seq (.w4 113226678806449166 11194022761269994 156434487968338278 69884261228286306) (.w4 107037274604119714 25685653565974114 319825979014840370 30052245022252790))) (.seq (.seq (.w4 115866929544106342 315886166759512078 158125352106533678 156998438574170026) (.w4 71199854238078 267194900088291714 54257628358711506 156719742441825954)) (.seq (.w4 46515163763646826 83391916250436078 24427748945102102 44262955874583274) (.seq (.w4 326725393099980806 210193571407530730 345865661234744290 106195936651748962) (.w4 75086239738957250 253261188523428046 109987719479757082 82827338494841198))))))) (.seq (.seq (.seq (.seq (.seq (.w4 156719742504733234 99158818434517562 339106984648320674 312088569745443854) (.w4 78040769277004722 166564228408477278 69879360663130630 83390206798010198)) (.seq (.w4 107603604563100950 236650736429540962 208508681425715834 30760811324966070) (.w4 13591752817836034 44826125020373790 104500800033063774 267191953736799618))) (.seq (.seq (.w4 46374752757815506 280138814856430882 83391916250435942 78048732008482070) (.w4 44262955874583222 326725393099980806 210193571407530730 345724923746388962)) (.seq (.w4 346850768043151727 256495440512358370 223562245575478666 46233680168554842) (.w4 326725392809928354 104782060266394238 210197213507289406 83395060110396386)))) (.seq (.seq (.seq (.w4 107603604563100950 237464119659269046 156719703926834366 215160589464310106) (.w4 235102423161439181 215122282659250570 116010050692518242 10909094584587082)) (.seq (.w4 168118375349297502 13021007316328182 109005954438335434 46233680201975678) (.w4 92115999721588230 98310090016098886 83390206798007202 107603604563100950))) (.seq (.seq (.w4 200169196346353250 15414296421531958 103518665622097626 23998243659779670) (.w4 267194899939265514 46233680193588250 69877556727973382 78043720000018262)) (.seq (.w4 124027427712206506 14712872394367634 45247109073273182 157984949809646646) (.seq (.w4 82408974328730194 193728341832438602 245236905553363806 78043728442756830) (.w4 267194899939397978 27657822060612634 92115999841787674 46657116927494726)))))) (.seq (.seq (.seq (.seq (.w4 99159531595433258 161506887237436710 104782060266394238 210197213507289406) (.w4 83395060110396386 107603604563100950 42438444222752354 316318090025575214)) (.seq (.w4 119135209499985022 107173974955986190 316353240063611226 27655846332274853) (.w4 30330296863724363 173780383469735226 199501950408138217 175010702568654074))) (.seq (.seq (.w4 14149711788972646 180215270843155606 71663838633898 316315130891935010) (.w4 26248428520015082 339106984637301154 156434487968334518 45670713232003426)) (.seq (.w4 320953253134272382 156719742441819086 316353240135442242 1344232446694557) (.w4 13025216329613314 10766484696145654 133915360183124618 92122657041359646)))) (.seq (.seq (.seq (.w4 27663465685781518 156714459616709538 106331942221843442 189232172465462646) (.w4 112062567948556118 107600443612537686 46374752675107162 45670713060820258)) (.seq (.w4 75334533073937314 279161422022903562 162343503936162782 65097262427474814) (.w4 85085666794997910 330525970745984386 67486952232127634 46374812790098226))) (.seq (.seq (.w4 75648296263288098 69885957683873046 253787185817396838 353043496480867118) (.w4 326728077436068650 69877745815063566 67492449755923706 83388372790478430)) (.seq (.w4 103516397720110358 156292307569681370 268010137521956450 235952079341290178) (.seq (.w4 257906251446554166 42438677373457266 37928755366265774 105345216450471718) (.w4 58625240687382030 175854762390128890 302524364727192034 246523698))))))))
def a9 : List (Nat × Nat) := [(1344,5152244606957163587122253326188574),(1914,517271073432226501443072129287358880636956),(1534,222155871829505057043341933917362373338603364414779867346126479372),(1528,187854145169777961845213202806372829331462),(1670,187854145575448441372978996534131766181900),(79,5152244606955171154103711983689758),(1115,40047192327042898744852638817757413392),(537,2810221961614401651254275420996370368313933840),(2508,1477501568182128283913869407262197760571246843925929500730),(1880,3097090127426383172596640318385114334454012342236307900784244640404009971874988725812899028674298295036828964529571250040257294613240526825498845196)]
noncomputable def s10 := ReplayFast.carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s9,ReplayFast.get4 s9 0) p9).1 a9 = true := by
  simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : ReplayFast.Good4 f s9) : ReplayFast.Good4 f s10 := ReplayFast.splice4 h ok9

def p10 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 156438542563741301 67490448470774114 83388772267918942 69879407858746646) (.w4 347975748545220974 322925326058983770 104499099136101402 46233680164758350)) (.seq (.w4 345872928416146338 196541837433151515 302520129715767098 77341759153706614) (.w4 60448265407766554 82826071376463126 46374812793898434 46515163763639586))) (.seq (.seq (.w4 210194035231499170 114322850322654822 8093108018160422 106051162821692770) (.w4 200345812816169882 162344006470928186 67485019425934322 30331061234894118)) (.seq (.w4 345726409814772082 106892309912856166 23011848621196390 147145526010122294) (.w4 148271451687817786 149819495341953158 150663885913264150 151508276484575222)))) (.seq (.seq (.seq (.w4 151789717101940694 152211903797596090 152493357299732386 153202645379256214) (.w4 76073300511625290 148553102635632746 166427386553239986 173462298175017582)) (.seq (.w4 109011769847913154 46233680198047574 46796647308396538 45812597424459886) (.w4 121811541119534354 160797186897285466 14715221755502326 156437009014129898))) (.seq (.seq (.w4 139831170929463650 137715852290363258 136593542974345022 135604716947967778) (.w4 135044906788523782 345866627649311286 114351071339258807 335451482155850010)) (.seq (.w4 82825405656665074 116742672199255334 135364830084927834 154604836238856481) (.seq (.w4 335034694356378550 182330602490630446 24841337296851250 16115655870975338) (.w4 261565258525638886 209068861266399930 162909009431825306 305198488706552282)))))) (.seq (.seq (.seq (.seq (.w4 77344911661932858 289148865754107270 85085666609668422 223569654393539570) (.w4 46375701888699418 46938896650929442 167133865881699634 30333719841673874)) (.seq (.w4 347973781478900986 345867147390162178 65097734021817954 112106001629127342) (.w4 46375061995457522 345723772895036706 156299754856817447 85077325860874035))) (.seq (.seq (.w4 121814328565335427 66781881743510774 353042349684495330 300552502032532662) (.w4 162344006470931922 107876223312273814 45814830652530714 46374585171379474)) (.seq (.w4 75647325621519650 103515019138639522 11193421655122906 189227967728919458) (.w4 215935316915201638 334472345836784538 289148526591151502 75656061820668798)))) (.seq (.seq (.seq (.w4 109005954392592750 59322601589245822 45812597270840614 189232172699288850) (.w4 345732195037419350 58196598661878127 63546951148838174 126602542874560274)) (.seq (.w4 91412750398460586 263674925000886122 67486952264111034 54257207391881522) (.w4 92537709910624194 46657116951486826 60030451102450986 46233680169863338))) (.seq (.seq (.w4 45812597378978430 278874616977491218 238901893152575846 238062527621697890) (.w4 500735305783938 345726414220231458 262268172045100646 73819052589124802)) (.seq (.w4 81989368874208126 166007914236281538 267197408281565806 193734676876167474) (.seq (.w4 46374752684934826 83391916250432802 189090610320835862 44831712697852786) (.w4 107603523037627230 345728055002599770 237777144242543943 221038471206080014))))))) (.seq (.seq (.seq (.seq (.seq (.w4 316872231120216982 28922767491274766 248894581016431810 263672622921623186) (.w4 30330296984999166 312091292571869614 267194899849618262 45952196695365842)) (.seq (.w4 46376028270954802 347975572460340514 78039781351692118 86493157641227278) (.w4 166567745986823470 45670713060823558 312131115487404962 204288468049139689))) (.seq (.seq (.w4 179094885757947270 172899666060706970 109568899965195094 354730177547543398) (.w4 95211713401392114 92121235286723490 278873319794215494 166004937950957926)) (.seq (.w4 27240858214537838 44269166370292842 497359582855174 189085589680751394) (.w4 156295803475272562 43885462610183418 103515912590527877 278030587045811274)))) (.seq (.seq (.seq (.w4 24843854236557142 238062527507794922 267193405367458574 45670713041029426) (.w4 66786052207874566 46233680179300154 210194249987459010 223564814117049598)) (.seq (.w4 345722565752066394 343051116494169702 43850329847955766 312089076360873210) (.w4 107598764193550974 45952196695365842 320953235953879362 189232172556033398))) (.seq (.seq (.w4 27658114075400022 182757559958212974 14003850502022174 493038647841794) (.w4 285205381392957850 71380385077794 109990068982448990 107881781258816458)) (.seq (.w4 302524364559294882 267194895598953126 95211438606194898 64107375540372774) (.seq (.w4 46937874406901014 69879408115123506 280141168370198178 78043719986254190) (.w4 312131120004142338 312089106608492157 189227967772953586 199499252283703614)))))) (.seq (.seq (.seq (.seq (.w4 215263677380758950 774058336518390 2191195908151882 30330296984994098) (.w4 200343794082581786 279020714387245626 27663465884884802 347973781554662306)) (.seq (.w4 107598592469960642 210196208628076894 46233680177334142 345729738404733858) (.w4 15414522911237734 66224128958339774 108303134456744978 297592608220057194))) (.seq (.seq (.w4 234970267003724346 217370882673288126 67486952264370346 59322391139649118) (.w4 86485142996191622 324332786805966126 83959779759818690 223564152437540126)) (.seq (.w4 45812597424458434 267053432189158674 90567857561739746 95215325449618742) (.w4 131247502607320358 308331203347160490 127166905861874477 42158752657507330)))) (.seq (.seq (.seq (.w4 28922565361346326 261852222470556802 156430463521456778 267194169677517154) (.w4 115450051604582746 177829562628900934 267194891358114402 50603701057850334)) (.seq (.w4 321523874032721926 93662608917859354 46938716221015334 45952196627989810) (.w4 177792421029028770 236798226534040682 267194891501116034 24841337278339823))) (.seq (.seq (.w4 164884204680711750 238061342056190538 42437779614408662 239887051080008810) (.w4 242562184347976822 267194169677515762 345724902244553050 335453835894889199)) (.seq (.w4 335729280738854070 156573739519253410 129832693215858366 237821721784422746) (.seq (.w4 216669244138786001 164743475884139838 36803954888745206 157978769166768742) (.w4 108307403781905134 167446470659084950 0 0))))))))
def a10 : List (Nat × Nat) := [(2249,40047192327042898707986205804482478096),(352,990424876846757329991818608656),(1344,628936109247457416272425779230),(2190,323983044986500511919117028272736836255791),(2357,2810174320919816110513937072919725880253997085),(1347,2687558338937861637384985545199902911315976330),(1189,776438907160057923318693131340691132440344906902632701291118797708669610022867773538816907266695020366235535626954472206179856932893)]
noncomputable def s11 := ReplayFast.carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s10,ReplayFast.get4 s10 0) p10).1 a10 = true := by
  simp only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : ReplayFast.Good4 f s10) : ReplayFast.Good4 f s11 := ReplayFast.splice4 h ok10

def p11 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 60456262609606345 54256829393078590 86493084626782146 132646008383669550) (.w4 331792590978615446 210199588846243114 93664043563682450 323353177779930406)) (.seq (.w4 305190645848279378 46796647334093842 211179558570363302 320953235953879362) (.w4 156292985999264754 233951016799772074 85360591976991762 27654983255662858))) (.seq (.seq (.w4 118581459429693974 267053432189166138 69883222031409154 121530873799058406) (.w4 265363779317993106 109005954500599210 93663416371713878 96900412918007078)) (.seq (.w4 83951339924294158 83393406491755806 107603604563100950 48911599988876898) (.w4 70019496927012450 50182485035820642 46375104916170222 341685988093003042)))) (.seq (.seq (.seq (.w4 128285736389516917 32722198433038646 223567270795613114 27658135622977174) (.w4 30332255295052602 166567737671618206 46657116740850182 45812597424457002)) (.seq (.w4 46938716278162706 189224982886024498 212517172479426 13022995969677958) (.w4 341645035651014390 265364238952107666 33148448264627106 346745300723236866))) (.seq (.seq (.w4 123219585932138809 45251116385245342 211503530714750 156718479918178038) (.w4 92678752169431390 51867539147131370 156573769590966842 341503533537627186)) (.seq (.w4 100561889829786086 46657116690253094 45812597424457002 46938716278162706) (.seq (.w4 131248134023480626 320959940468219306 346752537668163414 78322656447891437) (.w4 15416344989601302 189508751154679450 1763133480828950 1199543585931270)))))) (.seq (.seq (.seq (.seq (.w4 7108057258596958 278880483616030774 46376118557675870 92682080747324706) (.w4 161502682670239378 45670713060823678 156719742516274082 156292998798578058)) (.seq (.w4 70307490707121762 78322304269486062 249179736950640150 15410757237146806) (.w4 299846263604191726 46233680205123934 46796647315605498 245239078602479474))) (.seq (.seq (.w4 109009338828919138 83392045094737750 107603604563100950 129550105866210254) (.w4 299886954045836958 13018275661551585 15411487490907894 249182489968840254)) (.seq (.w4 157986981148823194 102107953467827838 245237884598422090 109004537098996750) (.w4 161225214771790686 86486255499678334 83393406492280110 90567857301685526)))) (.seq (.seq (.seq (.w4 280141215462655286 189224982872270318 51865469117075090 210201233574659366) (.w4 346752537668555098 346709248598284557 320953253134272658 345726409819102582)) (.seq (.w4 21040282430908031 131525906666032558 102671204248264306 115199713904888886) (.w4 59885916641494418 68901568433556414 46093153136741010 112383984972530970))) (.seq (.seq (.w4 46233680164754690 54961281490953122 299283236230341014 267194891326006910) (.w4 33848393842927202 244681626296975790 24003651206578546 285630248227638846)) (.seq (.w4 267194126782765266 156292410610879438 36106356788269414 311382141810449030) (.seq (.w4 259176595296157750 131525949708501674 69598448411673862 156433671915899858) (.w4 92678752136008034 54961281320946154 162773516122260318 45812597424464186))))))) (.seq (.seq (.seq (.seq (.seq (.w4 100566167562290450 189224982886026190 46374585357373074 156295395651159330) (.w4 320218742064746854 58761416917589638 72696803405663766 336720052367329226)) (.seq (.w4 80153334754778894 189084082019964278 347695983246248910 299281561131225618) (.w4 100559291542348182 46376118472738454 46796647339590946 45670713060824946))) (.seq (.seq (.w4 92678988404171682 267194126782764886 346750085241834874 316731854369134033) (.w4 174022233023646842 2040884714733786 238768375537008642 45670713178919270)) (.seq (.w4 131239118831289794 156292590766988714 346330325158662662 218981086078389) (.w4 104497909628738498 163898471245089994 213575136697322550 156431855132419034)))) (.seq (.seq (.seq (.w4 95211502933445658 108583926539291210 346285837933414970 131663873983971978) (.w4 88463482513073642 46233680210106578 211178020807313818 107595203607202114)) (.seq (.w4 46938716426800786 345726409901802802 131526787222377011 297034816485004466) (.w4 27655245028859674 346289411351710842 95213693439115914 92116296134888498))) (.seq (.seq (.w4 341503533549168110 88464092387550610 46233680210106578 46515163763645814) (.w4 45670713060824946 90572727874292722 210201233575183670 253795445039501658)) (.seq (.w4 252701846442021270 10626554416145294 23011509455360346 203018656863788047) (.seq (.w4 215263204910104578 105342853997076250 274375513986632638 37936464832832930) (.w4 131522518028321422 183876610389250750 304636586494858070 131670488215259366)))))) (.seq (.seq (.seq (.seq (.w4 326732505565177322 77201335064398862 88455321845566250 90565984696601430) (.w4 46657116690777398 45812597424457002 109848893462742290 210194267250430606)) (.seq (.w4 121394237824109034 346710412511747446 278846717966750042 123219543087586938) (.w4 107173991901634454 27655245091638758 199222026104674474 333063394509524090))) (.seq (.seq (.w4 95211979772464798 210194267196951382 267194891325999594 175826472763724306) (.w4 175897226724444530 27374543169198329 8514620193446474 284509343373263078)) (.seq (.w4 30474448985195146 2181759660264442 131240536291085434 118296273584987562) (.w4 168820094749479258 80151698359912882 333059220023216886 107880651490656562)))) (.seq (.seq (.seq (.w4 302524364751966682 346710412511749746 121390088849787370 210196208628080042) (.w4 61855936549554618 46233680211544530 211178029397510670 320953235953879362)) (.seq (.w4 252669557942717426 110130535879640326 156292436222610530 8234446596384371) (.w4 20899622458037618 133631175055835950 156292616627227870 28788845920819483))) (.seq (.seq (.w4 31315089948083462 28922565351250086 238910396960931846 156293763487046218) (.w4 30337082881806686 45254788380525443 114071365733515858 297030443121609998)) (.seq (.w4 114745303129460214 156298045531169534 280145853186671454 297027850123021942) (.seq (.w4 70392367743942 218073552110420214 250027593648767158 31600387265724478) (.w4 187684008699429726 107174803674171058 211745244422152042 101813282))))))))
def a11 : List (Nat × Nat) := [(1885,76774168864708516473471006),(1239,120900256739339471204622481),(1344,14758480740287962652817),(2427,526799478024620994502560129520001849229358),(1249,18300255619487324823697),(2463,60453375152005843262111774),(1795,41208603470150005248708305486377885721),(2460,2810231488357195201424047044613530818232033296),(224,835850506086336729039110219991427895939745650732279810281193429254161),(222,185596095154970910662960480336570747824553403584086044),(776,226282539441350819265762740707670832115995122316031094443709161501582846133288512799833939025480565754391713319150956983788273370646090610149895501787676676)]
noncomputable def s12 := ReplayFast.carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s11,ReplayFast.get4 s11 0) p11).1 a11 = true := by
  simp only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : ReplayFast.Good4 f s11) : ReplayFast.Good4 f s12 := ReplayFast.splice4 h ok11

def p12 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 163756659885284285 81988802057931818 156713630993031902 82826071479490770) (.w4 96900876786665014 109847037781674510 100563380119211022 83391916250440670)) (.seq (.w4 300970402392900886 46515163763647558 168398798032669686 69878986995206782) (.w4 210194765399526254 68901581449010974 345731434860840230 236791638294701467))) (.seq (.seq (.w4 198932686750941222 10770113905762038 281548908316786750 46233680179301362) (.w4 110698583824999330 345722565856268634 342066125834790502 175573291650195846)) (.seq (.w4 157978644581784090 46233680211546458 166564245588871694 320953235953879362) (.w4 109850388040846322 156719742517583274 23999428067426674 222017049505635326)))) (.seq (.seq (.seq (.w4 211190015268018 157985057183825922 104505030689358194 256501934637124542) (.w4 57353054238739826 166572788386432566 156573769590968838 168256767851301938)) (.seq (.w4 30333711289753370 121949074534763446 45812597424458454 120263252653966610) (.w4 156291083361916738 92537782764512666 323064315459603090 102958026458205210))) (.seq (.seq (.w4 210193571395738998 174137317960787582 94510354069916402 108581783583263302) (.w4 46375908043983898 102951605482095906 345728054925665918 95215639217348383)) (.seq (.w4 69885957684397350 307443922314962530 281546189582305658 107596170113387650) (.seq (.w4 109005954500599210 90567191627892606 79871026503681334 82830426526648258) (.w4 345731434860840230 78182494674658715 338413291897168974 156295803448527130)))))) (.seq (.seq (.seq (.seq (.w4 102107747282389298 83393406492017958 102951605225719062 323347663300925270) (.w4 320953244544076114 305199102709147234 156297079302332190 46938716373720490)) (.seq (.w4 308539858380457266 105769529186651114 285635007145381070 300827225322359862) (.w4 125332121445141938 106470034062249086 307444047962121150 109852453996664270))) (.seq (.seq (.w4 95210450719677866 46233680211543702 46796647339592206 160231050022685082) (.w4 83255581103690190 278877748008650042 70452641996966 238901892939325598)) (.seq (.w4 108583746404158458 345726418543124234 229339766823488239 33143925478327198) (.w4 118157670904535415 1906954851388750 156719704010195730 112244776349374839)))) (.seq (.seq (.seq (.w4 229340338050763934 282955991031684214 107602402162448722 46375062098743642) (.w4 45811708218377506 166708449371030802 26256507322572966 107882575531541738)) (.seq (.w4 279578334330823066 345722565812752738 114637313734646135 174027580259241194) (.w4 156434487889428658 30333711446384042 126743881569173683 280000889472126598))) (.seq (.seq (.w4 256363108243148042 156714429804642754 54255901737819562 62981419798562590) (.w4 306601705814426934 8092519440910654 293789509126259146 194431999213766594)) (.seq (.w4 95215325616868374 345732195070051622 58055994291821687 105209111988767738) (.seq (.w4 283347590018434514 21046892417716846 115056652689277742 166711708958133894) (.w4 39759351932715114 118114129575608322 6266402493637506 104646145929190534))))))) (.seq (.seq (.seq (.seq (.seq (.w4 194289947537116058 45670713196743586 167553106012079554 47079230613557890) (.w4 294079136140823098 212457024192930 156438954734590598 202172406497872910)) (.seq (.w4 194431999213766594 226381234481335318 223145668242906890 46375701995784850) (.w4 156295803673052450 345729738454928370 280143676541278583 134760141865159582))) (.seq (.seq (.w4 134799483613679110 116604507376002473 326162429976314166 46233680171703722) (.w4 30330331090322922 106047648638796562 279162710458828571 54257512485557570)) (.seq (.w4 45670713042863846 167971620472424190 32692126203580878 27660622433026358) (.w4 326162429974093226 53270550282438294 339218238289020190 281830220168495798)))) (.seq (.seq (.seq (.w4 66789763140621506 78044273845798426 267199349505333622 51863824041318610) (.w4 167553071727183258 47079230613557890 71380294770854 212457024200862)) (.seq (.w4 156438954734590598 223142292262816782 194432196744910450 95215325616868374) (.w4 279584815333836070 302420229012790646 39344750161759573 23011453526543718))) (.seq (.seq (.w4 217510022435512182 249885808027174598 2043908603185302 107600190130430206) (.w4 46515163828656338 88455218726634946 62981419798562590 108583862129984822)) (.seq (.w4 8097188286237242 293789509126259630 294080218346101518 109988479789239022) (.seq (.w4 324195713033507366 50455826319483402 279580954211585430 267199349493924702) (.w4 95217009241035394 210201233574659366 15414419858368098 281407883142177638)))))) (.seq (.seq (.seq (.seq (.w4 319829642687617322 78044273893121818 120404664466085926 109989669459009938) (.w4 69882096676574834 223569654393804998 95211266710245722 45812008860321062)) (.seq (.w4 46937874430231826 83255581103686962 294077396751025466 238901892966843114) (.w4 108583746404158458 98450651502812938 276060458754090594 215261237697127550))) (.seq (.seq (.w4 10774967244100786 156293763369468690 62981419798562590 8092489375876406) (.w4 267193735885950442 24428306456225378 74240861256063015 127023428255550670)) (.seq (.w4 107313093199203906 55664341772475722 163329018682347110 186274606482133542) (.w4 209074766754289266 223564783857108218 95211584586453338 52426125352307154)))) (.seq (.seq (.seq (.w4 167971586111636998 92117808033239498 44270905832046822 302659261023059974) (.w4 156578987848962398 125329737911049986 320953278938423818 118430658756417366)) (.seq (.w4 278878241879822978 345726422838091942 7951777732004751 106471674785764178) (.w4 271136460201202002 27655245287723826 156292264467041406 62981419798562590))) (.seq (.seq (.w4 8092489375876406 2041623558292230 280183705779375398 31739823369421917) (.w4 224692466087954094 354734133174671174 24421147682872002 51866534120334210)) (.seq (.w4 39759171551561078 212457024199438 156438954734590598 125329737911049986) (.seq (.w4 108863803857374502 103094241112299746 36387648239900138 279578334330948634) (.w4 75151464144630 47079230613561502 46375908114895522 3147436197154))))))))
def a12 : List (Nat × Nat) := [(2295,9408924973758821179530),(1885,7379319179563879628830),(699,9408461027671930306590),(412,1173642723223820206739731701903),(1825,19923388911102817673366),(454,128154696997159993552978056),(1360,7849790226846154010974954680721561),(1608,7121064762531945906206),(1545,63475788845243613424555147824384663599),(739,47153198829338166552952862),(1990,386152393227745712585298517053743653818950597466390539),(732,12706331392289899530854097675389778564965110322872610791456798)]
noncomputable def s13 := ReplayFast.carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s12,ReplayFast.get4 s12 0) p12).1 a12 = true := by
  simp only [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : ReplayFast.Good4 f s12) : ReplayFast.Good4 f s13 := ReplayFast.splice4 h ok12

def p13 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 210194615083011757 267198219958688034 76458788008306278 55664049936993258) (.w4 109989493334022686 280140107501344370 104079407974386402 77197839063912802)) (.seq (.w4 167971603292031634 47079230613557922 294079492591920034 293789509123117414) (.w4 108588208693779262 215826026041777930 345729738397391138 282534271566980710))) (.seq (.seq (.w4 80018992657793462 77623641943903210 217513746329182034 30330296961405554) (.w4 95211266807503058 70721981658105630 294072410038798078 107882575531541738)) (.seq (.w4 156578987848962398 306600443142150134 302657645936707902 245381018700153618) (.w4 210196552277365414 320953253134271938 226384348335644074 285630496173958754)))) (.seq (.seq (.seq (.w4 193447034524470478 87893553101480434 112522626392852666 245379030184429082) (.w4 107882193539370474 166712911803523482 267198219959866010 51863201203033942)) (.seq (.w4 46375908052108894 45670713042863394 320953270314665726 252698022838511202) (.w4 187679529038581366 118012135899594810 15415799568859150 317300198951821010))) (.seq (.seq (.w4 156719819735115422 96905914873745754 166566131064053110 45670713060823558) (.w4 67492217935039474 102952356902800434 95211734878456378 109010979447178534)) (.seq (.w4 199541129319880534 316592349776520057 46097942115585114 46233680193586458) (.seq (.w4 45670713033688390 126633655668515746 350506772731076685 109011542303383286) (.w4 156719819921229762 277650430987272486 15413995753379989 249175905783717738)))))) (.seq (.seq (.seq (.seq (.w4 118012358980213542 199496770834206174 209491615003246886 102952356902802098) (.w4 109005954438335538 30337026990081958 162345775997848590 107595203607202114)) (.seq (.w4 46375062112114238 92114818878735650 126639110351820630 336997283836795897) (.w4 267194891519860434 282672089350998970 252033755442778470 44834633470778293))) (.seq (.seq (.w4 251994456592286578 223569654273605926 230854375369281882 113367416523129114) (.w4 200343678293189414 46375061995462466 69884261428167970 345728054764309518)) (.seq (.w4 9931743696496230 119275968735388539 215936781322625914 216001629925605434) (.w4 215962425648945857 278871537501018578 267194899939266918 337181808594979866)))) (.seq (.seq (.seq (.w4 264948679152049237 210760580108592494 46233680205122118 109011039636097594) (.w4 162343289308646342 345723772638659862 128002264222180719 124448643744861662)) (.seq (.w4 65101359945426430 261148693965768070 108583741927522586 85081809731390010) (.w4 345722587250233862 119000317658045695 156289928156224766 210757702443534206))) (.seq (.seq (.w4 46233680205122118 109011039636097594 162343289308646342 337138785848984854) (.w4 9929454675011170 109996635854936058 85085666702202726 108581783408414222)) (.seq (.w4 45670713084678490 320953253134273170 345728054743604598 168256797748530703) (.seq (.w4 280990227656938858 55945825301238742 46233680208792210 302518523590943650) (.w4 303503057780713058 99151267877428350 107885079540335910 268175926343542127))))))) (.seq (.seq (.seq (.seq (.seq (.w4 9930864445171258 156292620927962622 3734326109871862 345869603915759846) (.w4 9928764265635271 43418281918533110 33145029524652914 70375190102246)) (.seq (.w4 236798115124550414 156434488014084738 33116679518359906 5988784455352322) (.w4 267194904348400238 37930030012530970 129136882821300878 42432363682136766))) (.seq (.seq (.w4 247071844140647198 9930550873100886 156714833393028606 109005958732909554) (.w4 69885957683873046 158543140745058134 345870476043813890 335451610131441250)) (.seq (.w4 18231752036126162 42152168413791466 79119779561478 334329224397263446) (.w4 268176385941898098 337139013721852874 175854814014542522 104503046252339726)))) (.seq (.seq (.seq (.w4 209068895565190790 299283176088213410 30332792364540310 156295803622984690) (.w4 95210412005983510 320953253134272978 347975572656950202 126639110351820630)) (.seq (.w4 209913419441704569 95211266764248686 156292844252627810 210194250015909538) (.w4 46374709966871662 265363757965837602 42714108157994594 282675224846869926))) (.seq (.seq (.w4 156719785471186494 108586434777392198 45670713060826522 46374752675105778) (.w4 156292616807318818 179341233480738402 339115819382539498 8203433735160506)) (.seq (.w4 127585055372673030 65101359945424526 109991821206947990 212586572769203666) (.seq (.w4 244541713461743326 108581783626521962 68894327210316294 266630807444064722) (.w4 83393376708267534 67486909211411734 46233680169868662 345732195172557730)))))) (.seq (.seq (.seq (.seq (.w4 254391473654503247 125893005752206026 202878550800798598 212866398372432950) (.w4 299282355798739962 266633577933775254 107598592411635002 156295803622986078)) (.seq (.w4 95210412016863102 83388372790479314 105633279726126358 210202058230406518) (.w4 13023789437134434 165019784155175970 246793543405863602 156719665426009178))) (.seq (.seq (.w4 45952196695495002 265362190048102706 67487489191907982 83391916250433118) (.w4 245238357004190998 267193435355679794 94510362554076150 92537031130680174)) (.seq (.w4 68897415185107602 345731434860840230 20484990617822739 187677347115893550) (.seq (.w4 186413376888577022 82828781562691638 67490259308448450 108580383206082142) (.w4 45812597378978430 102952756533331218 239047406677333846 265365308379693070))))) (.seq (.seq (.seq (.w4 98591924660446818 127970877704834062 280419761450718306 156721658087804018) (.w4 107736606975267162 104499687647156034 168116245101352062 69878974120397438)) (.seq (.w4 91834035194366610 265363757719033686 46374752710501446 83391916250432802) (.w4 107603604563100950 342952625454909610 13027059016735257 278879890921029822))) (.seq (.seq (.w4 156719665422732378 156573808245674330 168398798124813326 78044570239960998) (.w4 174170469657545662 92115827985158826 92538225134471106 105625192455932466)) (.seq (.w4 166566036850810230 107597673373176326 46233680169863038 320953235953879362) (.seq (.w4 106895376483198562 15418707343117290 130261103427259814 45255574445558898) (.w4 256501934784580542 168397535350690646 342946857291811454 0))))))))
def a13 : List (Nat × Nat) := [(1885,621550080058982430),(1790,2832476426083746083026038854921237308427952145),(2270,386275074767916762839944257565),(1441,345768760362180840645781024784542352900234),(2395,345768760220174262859719321657066652926090),(1274,23203881074341336643433804707033654341090618368006),(899,512567629676274015133541965888),(1237,148102821827768033625063611),(2436,6224244281797392555495037943705520683342658204012568523009210901801195040122113030035770785080234200640690738428248463285134869123031068)]
noncomputable def s14 := ReplayFast.carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s13,ReplayFast.get4 s13 0) p13).1 a13 = true := by
  simp only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : ReplayFast.Good4 f s13) : ReplayFast.Good4 f s14 := ReplayFast.splice4 h ok13

def p14 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 156295803622991377 91833313615481882 265363757755598390 126600004450846658) (.w4 46233680169863038 326724890374112094 162345776107424326 320953235953879362)) (.seq (.w4 339363734880324594 256504808038271934 105625192359861242 126600004450852214) (.w4 46233680169863038 162345776215952398 320953235953879362 252036208178826226))) (.seq (.seq (.w4 28640716917512705 103518226587553498 215404191474460430 246502181153738182) (.w4 65091932620914742 280429729968753814 30331061337526618 156719703847144462)) (.seq (.w4 63267498191464034 207378727210393950 112100804707292946 68894327147669150) (.w4 217371432389254518 57352586041822734 45812597270840614 108583926809822482)))) (.seq (.seq (.seq (.w4 345872928416139834 165297024264216927 300555191009610902 265363440088191322) (.w4 67486909286783010 83388372790478430 30338723456025878 342913304997596174)) (.seq (.w4 110101073564343290 10344516883654166 310653557615168446 66788423191699134) (.w4 130538102876607774 300548262941492486 166573282391041806 223566454583003718))) (.seq (.seq (.w4 95210313222132058 46796647339591398 167132182020693366 126600004425290386) (.w4 46374752675105778 45670713060820258 96521283548947362 15948664232944869)) (.seq (.w4 113372673607537842 239042639019320550 106333058805472094 107598592393415402) (.seq (.w4 210194765456544090 320953253134273170 107884418100567414 239088359252894102) (.w4 186413376800758273 113368129262395234 111228266079916390 171780719649690986)))))) (.seq (.seq (.seq (.seq (.w4 503045925971306 33151347391005474 238768375277355086 210194765456544090) (.w4 320953253134273170 342952625365261686 107594654035941881 334997548142894506)) (.seq (.w4 280704315993035350 36106306251852914 267197416963903898 217377149071202514) (.w4 45812597281195902 302518523613086994 312370044700003274 107595942416812202))) (.seq (.seq (.w4 299284765222046774 46233680205122230 345872928416146338 24559926844103307) (.w4 12033676082194051 326590045583118954 111824432352264906 112105975969549402)) (.seq (.w4 243686967547602562 107598592516102790 267194899939397978 47500313259870514) (.w4 62981419798562590 46796647334093282 162912874903970722 345730885160870202)))) (.seq (.seq (.seq (.w4 42438444298905190 301116220888907778 156434487967810234 45670713060824946) (.w4 335739501822839794 280706892780342378 238762375463242866 9081027700395066)) (.seq (.w4 239045851649081634 212868691792694142 299287514005180950 30331873241538966) (.w4 95211438709477722 210202058230406518 107597673373173930 46233680169863038))) (.seq (.seq (.w4 320953235953879362 289675881003296354 24285572916253266 209493066556182138) (.w4 102952356959294122 91833313639861298 347981576839170706 107595203607202114)) (.seq (.w4 46233680169863038 108583926656476066 239088359016958522 275216094994439829) (.seq (.w4 25122404201727802 249316518724963306 165301250541949930 68899154820275046) (.w4 27658139877836070 326725392930119522 162345776061811270 320953235953879362))))))) (.seq (.seq (.seq (.seq (.seq (.w4 156293067508878322 125862108892046950 24567949762696182 156719819974314978) (.w4 345726409830769734 125890450228158095 123927757426857734 133635384278324510)) (.seq (.w4 249319817180285566 92115510292188894 91833313639865770 266629304232774290) (.w4 45670713060828834 46374752675105778 282676015221769506 15945816953917798))) (.seq (.seq (.w4 104216619383720910 186406882784251330 109996030428388218 312370147695332250) (.w4 282678540645376314 96483685188567826 347977303354316834 156434487968338278)) (.seq (.w4 95210661134404634 83388918251193638 46937874406901014 69884261428167986) (.w4 126639106056984406 307591133360497185 93663704147364718 46233680211544834)))) (.seq (.seq (.seq (.w4 69877591088761358 18226214572631650 42292364724603878 259731754384688302) (.w4 215944546813046 33144694564782082 31033984350755714 10346810379013822)) (.seq (.w4 156714631430741858 86908017037745578 45812597424458434 46094089685501202) (.w4 156295803621934362 89870784314149818 324901805547914534 46938716278165006))) (.seq (.seq (.w4 30332276966491442 50882590529398374 307450795295313514 307591133179088366) (.w4 65375468963564398 46938716273052418 324902389685486898 45952196627997670)) (.seq (.w4 107600443535068206 46233680169863038 320953235953879362 93706533708566874) (.seq (.w4 252983179430663041 6122778985176822 30332276813535650 253012187666776346) (.w4 318560071578229717 129836318161577322 301390278394977302 256072162944945854)))))) (.seq (.seq (.seq (.seq (.w4 109712433665346858 67490040448880998 99151267867723358 324893885627828546) (.w4 105628254780071306 107597673472793974 320953253134273018 217371654819522146)) (.seq (.w4 197950565319383110 78182494523689590 324901805735612090 267192254211761154) (.w4 210194765456414930 95211979679926142 46233680198830470 211178029397510670))) (.seq (.seq (.w4 320953235953879362 8059840386632690 30337808770727938 244531452735332194) (.w4 252698173033120038 228071531793944086 106468380240188022 156439401540295526)) (.seq (.w4 46233680205121406 282672089351005090 92537709750849894 2187845852008082) (.seq (.w4 112386982622206858 324375277019662726 106470837203439165 45249986671349402) (.w4 277467778967997494 174167793809953450 126597324384831290 68894327112277826))))) (.seq (.seq (.seq (.w4 46376118500526642 112387511192454434 92115999841787254 156291598723385926) (.w4 345724992562601386 73579432676879 257620030687479498 107041217446747894)) (.seq (.w4 61855833527225330 105633279726650662 10348988103459602 251856883368823734) (.w4 215402597867520594 66783127360308962 165302556148569554 246786434988179470))) (.seq (.seq (.w4 45814826611317598 46375908021306642 282672089621660962 265363963834995046) (.w4 92537709750850054 267194891283664530 215444465504032598 106470837203439165)) (.seq (.w4 45249986671349402 277467778866547766 174167793809953450 129551866716293278) (.seq (.w4 223564852592314078 95211713402702874 30330339680521046 156719291549163362) (.w4 92544869445995534 117935762 0 0))))))))
def a14 : List (Nat × Nat) := [(2361,2596462903819903237528835525443615),(1662,2596457946921995861611494611492876),(2464,316951038063993564321553014815),(1797,4543646026898238109284355511935005),(609,7379566900084715659328),(439,20463453993811761966007300119542907266621816168465),(899,19435470298567925065605821529848051651309549825043893974532160)]
noncomputable def s15 := ReplayFast.carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s14,ReplayFast.get4 s14 0) p14).1 a14 = true := by
  simp only [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : ReplayFast.Good4 f s14) : ReplayFast.Good4 f s15 := ReplayFast.splice4 h ok14

def p15 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 267194891283664397 83391916250437462 107603604563100950 319268233385846370) (.w4 126597393041399762 27655842129447950 156291598705819942 178670194028682614)) (.seq (.w4 278730842747508246 5988625602772994 281545412257849078 46375061995588898) (.w4 30332152412439842 10348988103459602 107884418319453306 85783504327483798))) (.seq (.seq (.w4 319308727542157658 36102355099652865 106327660255188146 106467925064745430) (.w4 317301676420569718 210194765456542706 320953253134272382 156719819751228254)) (.seq (.w4 299286367253102886 131241571496168442 319271146475030918 125158335551055458) (.w4 94789947614633266 109004451283405878 46233680205125462 156719291549163362)))) (.seq (.seq (.seq (.w4 46796647334093282 126602504175166370 267194891283664530 104216188755224162) (.w4 178670001808286750 317301676290146742 64107336885798782 46937874406901014)) (.seq (.w4 282672089621660978 265363963834995046 345726409785937382 95920541975617735) (.w4 94789797348707282 125195004688401670 262971950700890870 109004537039489502))) (.seq (.seq (.w4 102107953419065174 112387510936601894 90573887539191158 302525025936278838) (.w4 131241571493155346 319271146475030918 64530175544108642 246510719647418526)) (.seq (.w4 262972019495740218 299283236269007730 112379728422440462 320953253134272382) (.seq (.w4 156291598723390838 345732195129171370 157415729221504527 8663062852730902) (.w4 109705570290434278 198967686448612190 778860132768925 8662985582247938)))))) (.seq (.seq (.seq (.seq (.w4 290693984460407014 129550844620246550 9929455436633622 109712970396667170) (.w4 109011039636095838 45815006887480334 92541330429642002 70025054574414194)) (.seq (.w4 46233680205123086 156295395438044066 274895562802792838 37936439205239794) (.w4 115197506158527058 48913202936747366 108442248426627782 166572792713123686))) (.seq (.seq (.w4 162344006470928966 55944901868719090 83388372790479506 265363757709460758) (.w4 109988943522632338 131247502682170330 109009338872170886 108483970059147094)) (.seq (.w4 25121944700134237 48910299550516082 125194510766115402 108447368311411590) (.w4 126595507822595126 210194765519065446 46374997514061694 265363757965837602)))) (.seq (.seq (.seq (.w4 267194891283664530 42714108023383650 118290608646202790 129559279826833058) (.w4 326727162598724070 210198261565426702 90565984696601386 46657116690777398)) (.seq (.w4 45812597424457002 131240991692752146 282673240496610730 265365303935044730) (.w4 126850084514107750 106471670455407614 78875100512486 278871515934432126))) (.seq (.seq (.w4 118298451046767498 46233680179302750 131662740100817826 282672089518507842) (.w4 265363963834995046 131248129911229434 345729794285832582 292110789988689510)) (.seq (.w4 31033365756578858 331511176349819026 5984562656905402 341508747676158970) (.seq (.w4 156433147864088870 265361945233918762 45670713060824946 267194126799807394) (.w4 85781494287501890 341545250649215322 244118611910004321 109991301495596102))))))) (.seq (.seq (.seq (.seq (.seq (.w4 322930295285812062 267194126998513130 85781494287502362 265360837284925786) (.w4 254390192749389410 108869004988587722 306746549348404710 156711496366891414)) (.seq (.w4 46233680205123934 105624913131014670 102389879374677958 341509370544718706) (.w4 109009338848846754 156291598662045342 266391431918851926 310823826365420669))) (.seq (.seq (.w4 211326630972819642 341501652488490274 131239703026272834 267194891303979398) (.w4 55944901883270998 45812597270840614 265363757965837586 256640733929514594)) (.seq (.w4 107602402124437054 88455218762418046 107885079540335910 126419445323343458) (.w4 267200706851970662 107883816878019202 336999731126575514 186382042015272590)))) (.seq (.seq (.seq (.w4 281830615060914018 2749468660535654 263785367122935810 107320957265838962) (.w4 341508880881491774 267194891437809254 45670713042864274 46796647308396506)) (.seq (.w4 47079230613557890 293789509120106662 108586262973318378 156579692222943582) (.w4 335171312929150414 109003995943604890 217794452424166454 95211043511929002))) (.seq (.seq (.w4 320953253134272382 263783408666222346 9086168774673098 166711709097853222) (.w4 156437009014129898 213716457039696226 65372840554733210 47079230613557706)) (.seq (.w4 108586262973325478 156579692222943582 196405549533829318 223566587888339898) (.seq (.w4 108865539010269530 92117808033113398 210197372458437658 320953253134273170) (.w4 345732195106889482 337002687000248579 107037459133039474 30478537804550994)))))) (.seq (.seq (.seq (.seq (.w4 194157890101648510 105766084443048858 174872726879409974 209209633053540610) (.w4 196401297763276182 223569654348060870 49189334977155418 95210618205571514)) (.seq (.w4 167553071727184338 306606511995556298 265363757710772542 46233680163443330) (.w4 279577831775085474 278880569603725142 8092519543021734 293789509120098970))) (.seq (.seq (.w4 89906621596240262 213713125515270133 27655232143695738 294079492643294334) (.w4 293789509091791206 279578334407622662 156579692222943582 83255581032123882)) (.seq (.w4 267196536475157818 1945691131941506 224268415561177077 89864710985029078) (.seq (.w4 108582264581062662 279584257218913278 167975305665913354 95217009131587974) (.w4 46375542934537626 156439513022924090 345728054927364450 74382285965657403))))) (.seq (.seq (.seq (.w4 79877945761924382 116745317955863174 173318687305833642 164598593778155594) (.w4 69880945458351866 210194580630078658 241823773457714222 110415270522458502)) (.seq (.w4 47080806726567362 51900296797950310 156292582377983089 101262046748509595) (.w4 266769449015124474 98625147338166618 109853093690153677 158406457779097954))) (.seq (.seq (.w4 134901927260131730 33429923253784934 267197481101099018 51907503757007546) (.w4 51865344611257433 134901905748593690 3026897529278822 240732390837649874)) (.seq (.w4 241154736416687030 345867147402609978 104500821625177539 164598030994309574) (.seq (.w4 241831925305779810 110415270522458502 79735640543667050 158262314328460238) (.w4 107739682201866646 249637889739660714 0 0))))))))
def a15 : List (Nat × Nat) := [(1413,3164372848602228521603215720161291),(464,1544934367784942670275045224013146004864763974824942977101),(334,75872812507200),(358,4056942481578368499584553087246394),(700,862823206217398256150238000844218825734718007117868045911341996130334),(368,104912466622560865014060280552980787866431093761354483703413473310),(2266,27118943215004277533548408544822836136700375791153302577676295),(1773,35357433584213774438890661187735081818225759633334071660962240540569361965575354971769178967819222410162027627340031537323195851268507631623)]
noncomputable def s16 := ReplayFast.carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s15,ReplayFast.get4 s15 0) p15).1 a15 = true := by
  simp only [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : ReplayFast.Good4 f s15) : ReplayFast.Good4 f s16 := ReplayFast.splice4 h ok15

def p16 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 165302281175899061 167268637507522298 326724070020026886 42861911824206406) (.w4 352344087397302 47080003646718930 345724988267629422 157421591714634679)) (.seq (.w4 158438575588573970 158401626070263473 323208957132080538 83247622459426734) (.w4 95071091902711070 109004468466158206 92537709805504450 34410326680209754))) (.seq (.seq (.w4 102950909499611846 97433144834201430 190212442939919002 173318687319330046) (.w4 95536120904225114 239183909084791141 106045931558738166 110409042804671114)) (.seq (.w4 109005963028009306 134901914328962902 345863625423393126 7811774653694175) (.w4 69880945540143822 8375188598883158 34410326655565910 109853093677302122)))) (.seq (.seq (.seq (.w4 109007861506707810 34128843106359126 345867147238251206 246223629982869090) (.w4 276731948908219654 174165367081863974 266769449015117974 167268637507131602)) (.seq (.w4 47079260478966330 91736208818506606 7847551649650933 180780716159861345) (.w4 113085498919813770 168261402139888706 94930556277427190 257340604181841198))) (.seq (.seq (.w4 79735352950855386 107032107589503950 156296597985233454 134902983686818842) (.w4 65234636973871462 107598764371282502 22173501113181254 352344097095766)) (.seq (.w4 47080003646718930 345872928416140142 345724026324681087 119135128015248311) (.seq (.w4 134901652162284690 34410326643118438 47084307080485574 45247976562393471) (.w4 15414416611675526 94510362683575642 68753164337746982 46094905541725362)))))) (.seq (.seq (.seq (.seq (.w4 202741773042517694 107594220089705834 134900209186314450 162345797451583846) (.w4 30050277765614138 351936093821626 102952786523784146 345723077043885910)) (.seq (.w4 67349202866251366 82688864351620366 74945721250022538 114071305651685866) (.w4 10907625735392502 167271274497245490 326731216838265414 42861911773745806))) (.seq (.seq (.w4 241154736416686166 105770409631877998 107596620968821118 134904250756171582) (.w4 109853093787796794 210194765559697762 345732195128118222 17809968815310931)) (.seq (.w4 257907123394511358 6544991381165658 89301172711130250 74948869487657410) (.w4 164880068755001690 30050024387973778 16396172983868090 35114392071241738)))) (.seq (.seq (.seq (.w4 102956832190169090 13443657994673078 65235109440980930 47080806805869062) (.w4 156573808245674342 106333587087629738 74988447830576142 42017233429266789)) (.seq (.w4 157278938741282394 40884440104506374 89298260730252018 95496542787535298) (.w4 45248092526286922 156292225891240018 134901914328961374 84234210877444454))) (.seq (.seq (.w4 30052554341818686 3026111590111930 34410326668018130 12737801406185586) (.w4 241154727826490342 156573808245672814 249601262299188238 69876573236303490)) (.seq (.w4 65235109550950970 345732195178186042 298013880202068083 94510358350465722) (.seq (.w4 90145301291928198 46374426279479946 68893107274056990 205836430143588258) (.w4 224830570977502674 167129094019678322 102952296977207954 69876573236303490))))))) (.seq (.seq (.seq (.seq (.seq (.w4 65235109550950970 345872928371574074 113223638057779315 13443657994666098) (.w4 69880932629814198 65238240472142342 13486169714132282 173321856936126097)) (.seq (.w4 338086755027452690 50457802000500262 164736513898521946 19492672626430542) (.w4 197669206188818446 34410326680210498 108586318835686086 156715310155504178))) (.seq (.seq (.w4 156290348867850594 232575387877221986 240169814552150998 235954794064843130) (.w4 4017175359325434 267194899939396594 210194765456414930 240732390953258746)) (.seq (.w4 33426461333716994 34410326681649238 109706308940667590 67349848423432307) (.w4 159105420698256794 79312187078542858 316873794637073682 119278502498731258)))) (.seq (.seq (.seq (.w4 27655245036981494 156715310258655578 44403697670757050 634214230327306) (.w4 105767570650629082 240178193029768802 79342127109575002 339953677624746741)) (.seq (.w4 287738849460820214 235949760113481202 110412019220808954 4014246192289382) (.w4 156575229797010478 156715310111333802 65238240472139714 162349830510809582))) (.seq (.seq (.w4 30052554341813234 42855606733839034 34410326681650102 241154745006883650) (.w4 345722050358086670 46093625726238835 119142519651110150 2608932884122870)) (.seq (.w4 164598593778156306 75473458761466 34410326643114954 114113469372373702) (.seq (.w4 94795191764326185 62419861460682602 100705401755338626 78182829619354874) (.w4 156292264426542694 92117640438418458 198133750141491030 269872099120057605)))))) (.seq (.seq (.seq (.seq (.w4 119137511633521530 27660205820284150 134901652153505278 92117790762275174) (.w4 291544121747900222 107598764371284454 34128843229307974 241154736416686166)) (.seq (.w4 4056753421224974 109572421922135221 30761004651581814 45811476267073610) (.w4 67204214524546446 202740441645254314 13440552617182570 30047464504099662))) (.seq (.seq (.w4 240736402456904658 326724903436753606 162344006470928190 164598593778158578) (.w4 69880945458351866 345872928376035158 50456749988938583 156577802385165306)) (.seq (.w4 156712630075855450 30052558528251842 301673895493215842 67205176589230042) (.seq (.w4 305057630710859046 345724992522621582 63130648693605199 117025762085111590) (.w4 212867240005667486 251153446202708502 160795872827868714 50034309663099890))))) (.seq (.seq (.seq (.w4 89300373841709934 345724885138214134 72552342337520975 218215638273295998) (.w4 77337232030243338 101263391259035966 99152676822262278 67204669759882902)) (.seq (.w4 29767376842199570 167127900157321522 102952825000497810 345724365375998538) (.w4 64675736063551078 310820437441846710 109707004651964758 156715310237027226))) (.seq (.seq (.w4 116743273477377010 47826112401447766 296048859479343781 237638597058826590) (.w4 30330296833218770 211824588072550 32732300128617110 107172325408188050)) (.seq (.w4 237636535470064134 44828238113741010 47080806726703666 345863303344492902) (.seq (.w4 224830974642127527 304768437699281574 235953651319245798 50033635362800890) (.w4 243971998885810566 47818845196983126 0 0))))))))
def a16 : List (Nat × Nat) := [(1597,4056912771017425650457955508265006),(1773,631425893264536635224324399181),(563,85742345988048694225634701986564366413),(213,4766878824487818769577000735080478),(368,12806556596172064680761686373013539752906558951166101357330462),(211,347129889829864593895171689968697185755166),(169,172884213774011300493267716301783417749532),(339,2102857730416694646114899241147447143543362396941314604858491866767310022913322495580481234542599)]
noncomputable def s17 := ReplayFast.carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s16,ReplayFast.get4 s16 0) p16).1 a16 = true := by
  simp only [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : ReplayFast.Good4 f s16) : ReplayFast.Good4 f s17 := ReplayFast.splice4 h ok16

def p17 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 223566278549243213 156712630075855194 30052558528251842 47826112284134446) (.w4 301674076974946181 101269562902258626 233841030078734854 59323877241325034)) (.seq (.w4 104502445007505554 298434752486245662 156715310163632434 30332276823364238) (.w4 92678777952863630 159280754188421342 159247760421100405 134901922928461250))) (.seq (.seq (.w4 201748106678830394 156290439062817778 60315841767509042 53274832518846622) (.w4 46096382952147798 299005901516768550 92677163098641038 53419704938105322)) (.seq (.w4 95634050413824318 212873085615544194 160802065932950498 156295803474350510) (.w4 50037277449063450 79874939261619054 188909754896157162 29767394127317358)))) (.seq (.seq (.seq (.w4 167127900162826546 89300764644020882 220474356291708514 327569044704660126) (.w4 107736130130478894 159247919122420146 210193571353792858 201750537512358546)) (.seq (.w4 113128306952963406 38780730765811001 32588483340469338 261842099263439930) (.w4 68755831696065218 55390520369679466 304770434855536838 219905596194227610))) (.seq (.seq (.w4 237636350786340018 164740052775675574 109709976937367490 50036946774328158) (.w4 134901656664474874 345726418441930042 99158650915825335 254145844298844306)) (.seq (.w4 111536948748035009 268744730349733554 107884770342540734 53270945464785974) (.seq (.w4 79025790064985374 69877702786221878 50035525193110158 235947767275001446) (.w4 134901656590290070 195881950151512422 219909800977302729 157560422317097610)))))) (.seq (.seq (.seq (.seq (.w4 113365415037052598 47786534235081870 156575229797010418 47080806734829398) (.w4 47818909623718246 46377857928860853 167271605462434638 251153805902972302)) (.seq (.w4 50037032720598570 92678777915640858 246223797627496034 354982795592666186) (.w4 77908982353691378 42434773055118826 30751143380059054 165296925578174430))) (.seq (.seq (.w4 156436918861368366 345726418441932538 224830111382150635 297876943612485098) (.w4 46375104871467778 167271605249057074 156292621023120430 156575238367023454)) (.seq (.w4 64675332586317410 296042713566611362 77899507644309974 268739090969985034) (.w4 235955489626462754 156434487979214074 47080806734827874 167272919509045606)))) (.seq (.seq (.seq (.w4 345872928248630318 90708028090130707 181061319525468574 92959539922936914) (.w4 195837583269632246 159112821113293974 47783605198456206 47081459516247086)) (.seq (.w4 167271605379729346 82227337108718422 20902036137904294 5707863402679262) (.w4 70383803245194 133630328948198622 79873384560133810 107597531547767210))) (.seq (.seq (.w4 165160220881785178 156712630075855450 345728054774400962 345724026250367407) (.w4 119134612606060211 107600224477185714 102951313230860634 30053868443077618)) (.seq (.w4 79031853257426254 105345989393188662 236095252157240378 25832834787777222) (.seq (.w4 26107652373414858 70375187088126 2744469072708478 119138370717162098) (.w4 104361621617184138 345726422716584534 78182829686030419 30469753453258338))))))) (.seq (.seq (.seq (.seq (.seq (.w4 47782217795571002 167271605227819354 107600224409296370 143060127344788815) (.w4 144193990122081618 145312150498905442 146441829978017846 147568271052050514)) (.seq (.w4 145175248417263722 144049378574143626 142923513025990822 141938367786324158) (.w4 140953222546919634 140249547989258458 139968081730277606 138982936362946798))) (.seq (.seq (.w4 137997799713083654 137012654473679130 136731188197003558 136027504939049246) (.w4 135746042846712118 135464018146037886 322363956705694070 301671208096310306)) (.seq (.w4 120261427291162302 121106659852225282 46377638957098674 159530824332412182) (.w4 305057630957015494 152638883788686098 220469525481857666 135041745538849170)))) (.seq (.seq (.seq (.w4 164739331329167926 151367938425164358 165300851004084878 107602041298423546) (.w4 53270593234340790 46094428763785122 69877621182505430 167267941604857686)) (.seq (.w4 148031208581825374 262693722778182553 28223108423294554 81003540683752366) (.w4 46373004779785194 311103510286112786 161640361955887058 199219990040879726))) (.seq (.seq (.w4 64955318157383358 349107661640109002 349241604265543338 223569654393672030) (.w4 165301220370747738 269732989388394234 59181602157825010 78048238087637646)) (.seq (.w4 167267941772625858 67169439466980190 275783846827330382 247911059578228066) (.seq (.w4 42295285317306962 235953651302204590 157839565057885434 156575229878669686) (.w4 156715310155372754 48768758893321714 304768437699282678 47083104453593258)))))) (.seq (.seq (.seq (.seq (.w4 345722484134187666 268744810758645350 240732399672955826 235384310415688106) (.w4 47080806734827870 320640598047658342 230744526081173334 326169134489739562)) (.seq (.w4 156297744883587090 107602840059054034 107880192020252610 55241845791855090) (.w4 345723076856843190 120270335067591155 72129717426785678 64951766111159766))) (.seq (.seq (.w4 109988406649490378 23434087012181698 194857304138389018 84092335218561558) (.w4 305057587718589434 295901967362761354 267194899939397978 156715310163759702)) (.seq (.w4 107602041445225102 59181739543956406 78048238087637646 167267941772625858) (.seq (.w4 80997801657345634 147991720429029034 148022111547101530 349241909487537657) (.w4 105484235866312074 107594727074366798 210193571353792858 312513778747680354))))) (.seq (.seq (.seq (.w4 351936224103722 92114677070496722 156292264472284174 69880945540144554) (.w4 47826116872831762 85641662994123381 338409330635934746 83530394524260210)) (.seq (.w4 235386741454472478 92397315758818070 175011114779084974 156433001919880022) (.w4 47080806734829778 27661331060560230 345729794285833346 240314061014862627))) (.seq (.seq (.w4 47080806767201266 220149345256280422 44403873724826150 42292553741829034) (.w4 23433803315486942 24841337317163010 10910679555051078 30336129376649894)) (.seq (.w4 108723757863603070 301251473890550234 132792879310644534 90007643501037946) (.seq (.w4 83952525378652814 46092925516319022 312511422045954266 105485129407071594) (.w4 27656374875654946 107594726936349826 28021086 0))))))))
def a17 : List (Nat × Nat) := [(1132,2843688057486250728430445956923511712349003806),(1805,23204148705065613849971737716729508551063126360122),(1130,2843688057486250725953659183988040741768224798),(1784,4056873156936168518289158736289822),(1916,76473450475224949254062273),(1260,2329629704593206748594978327753083740441232450848746233884),(669,6066151183191837131643240006497873144795234384),(169,21104030001710363719005568192152305681),(213,54509882893088395257015684007395977185359017844543189277476127234757065097223)]
noncomputable def s18 := ReplayFast.carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s17,ReplayFast.get4 s17 0) p17).1 a17 = true := by
  simp only [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : ReplayFast.Good4 f s17) : ReplayFast.Good4 f s18 := ReplayFast.splice4 h ok17

def p18 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 223569654393668437 164878994969006426 69880945458351866 30093189045229398) (.w4 83246707644767301 95639930279893710 109851775406644026 109009338872435034)) (.seq (.w4 104781192677756666 162343289171674470 210194263103965754 34410326655568218) (.w4 345732195128122054 99018081160963615 51589843679905046 345724464171648446))) (.seq (.seq (.w4 114350083388383939 61011069368868490 318002310024727486 156434487970308802) (.w4 69880945540141410 240741444644439398 352863807406082 34691810234270674)) (.seq (.w4 34737525939968710 69885717419330953 29389501327410534 170229914275875469) (.w4 167267988886588282 337953817376131442 109004326819537598 326728493829785538)))) (.seq (.seq (.seq (.w4 34692685626320482 326724903399663134 30048890626183514 216524825880602143) (.w4 77342446181223794 156434487967942822 345722565856268026 20482112776733659)) (.seq (.w4 120823831860420486 205549526500445186 45248161278010630 106047645302728062) (.w4 220890075797981818 67204669776401530 45811459159951046 298437406914583834))) (.seq (.seq (.w4 29775623427662302 109848751516230926 109005954500596066 156715310163759702) (.w4 167271605229258690 30050050115437950 107600224701062642 29811718363349854)) (.seq (.w4 55530201447860657 315608724737427938 88315795718742306 51581696126683574) (.seq (.w4 48634506761668030 345723149981651598 210623901375439695 156299411338104198) (.w4 48629584798487114 341826725752277362 120550925481086341 286899797518387818)))))) (.seq (.seq (.seq (.seq (.w4 120269231261026102 114358811006405202 89723084735058786 94930393186371946) (.w4 46093578331294118 164742539739464982 48626934823980794 314339776595432078)) (.seq (.w4 122091139204059794 30057931587789646 107600632598955322 345732195054719322) (.w4 209353724927707639 120541669586306242 235391650547958558 89723441208433338))) (.seq (.seq (.w4 116745472516626994 156575229679182670 134901922878265554 269724313554453818) (.w4 345724923843126814 203579841413284687 69886477405062850 317971486326457702)) (.seq (.w4 337981986784481714 107596406475136498 47083104534075602 216528149101380438) (.seq (.w4 107175478097019066 228073730624392810 62557824497948718 34413934475937226) (.w4 241161033027225918 108581783382992006 267194891303981574 345872928265668546))))) (.seq (.seq (.seq (.w4 92822204271731847 21466295980985290 200058853153769114 271976766107225670) (.w4 82544111114324246 329818937488770326 42435653581996034 157563497361769374)) (.seq (.w4 104784091842937050 102951317726759982 33285302944860382 353888183520919558) (.w4 216528334584876242 156715310155504174 129830532752018406 77902080418056342))) (.seq (.seq (.w4 30048937870821314 156297134914209082 327675827492824606 83812191624831358) (.w4 233835566699940175 34129405938959362 42433660556738570 165156690457071030)) (.seq (.w4 109709654662909690 129833603735815006 127157478264866966 156297135133755558) (.seq (.w4 128564209191167586 45247272264998450 230179424333139638 96900258303907698) (.w4 82544111103576486 127160282914424086 165162265213077654 69880945540141658))))))) (.seq (.seq (.seq (.seq (.seq (.w4 292526217518844834 79871666520656882 49329415540384910 267194891316954806) (.w4 343335517420323670 274658250581583458 45811523564669262 194572101021402398)) (.seq (.w4 109708155982121238 60448256662905990 210194580671103830 156299458504493278) (.w4 59717928906464682 160800739038660926 107596247548236254 343332811593025206))) (.seq (.seq (.w4 30048890679267674 216671726436787343 107739475960996654 83393221813146238) (.w4 115477160090469894 64678971421558038 29063642118685546 219307688534254)) (.seq (.w4 235812793650974314 107597080537794710 60448235257400214 44825815708796282) (.w4 156297134937676338 156575238367023454 129802346249266786 156295043346800878)))) (.seq (.seq (.seq (.w4 345728054743604650 181208568021947919 51581855085436890 69884317109389174) (.w4 345872928265669538 274658260459489907 107595276657566906 267194891316954806)) (.seq (.w4 94089072420038242 235811621049141546 30338968328800194 30051162524419450) (.w4 132789438968956218 156299458640159886 162208997529069154 129831812679672590))) (.seq (.seq (.w4 276488702492346686 132793016630841818 47079973467792526 121527738366101442) (.w4 109713026313954846 36809687878313570 106187373448069874 227512898104796610)) (.seq (.w4 104782343838835362 132793020817673598 134901656590294442 345726418441930042) (.seq (.w4 83255765752914595 160795872840722202 194572865572381346 48064427154019470) (.w4 45811630915258670 54685544511636766 105485129407075994 107594735719490702)))))) (.seq (.seq (.seq (.seq (.w4 48628000025675714 343332811593025206 30048890679267674 296188204607317602) (.w4 210193571558788082 338409330873575010 83389652740806514 83534144219679179)) (.seq (.w4 296325674481157406 93389419100182958 88173434511231326 78181519534918682) (.w4 345730567330662978 67773856054807135 324614845932447514 160938225034927794))) (.seq (.seq (.w4 48632956367735794 30479704898774626 223564783865367134 349384867401237882) (.w4 92395645129655990 156297135120649914 210193571337938462 265195276085560634)) (.seq (.w4 185149977941971666 59182675881167502 349387027563218206 329259402086779770) (.seq (.w4 343332811603379578 267193405173073254 47080016452589778 30093188918872002) (.w4 240312476247070605 110410099586040594 240739559423804270 156292264422214202))))) (.seq (.seq (.seq (.w4 156715310196003170 343374842419021762 345723772668156425 348579140193524235) (.w4 15419849742945533 353613455794179138 108163621294252454 50463291167155890)) (.seq (.w4 297592178687285770 61438641783775526 68753198766689026 82544416057002690) (.w4 298998192065676582 105774700355854626 156295803519831026 69880945458351866))) (.seq (.seq (.w4 167271605211958202 92678777952865326 224794833719465814 196269064045012802) (.w4 45811459138324386 9932470785876258 69880945540140018 345724782069224078)) (.seq (.w4 187675865508382419 108160331349303718 24286130989374702 297596280609245706) (.seq (.w4 220475912042127654 96197185087018442 82545433966086050 298998192065676582) (.w4 343374765071737122 0 0 0))))))))
def a18 : List (Nat × Nat) := [(2224,545855124641815444725809681439419612102795),(1844,76473450493239347024896139),(2259,2832537684886985456473759502493308919185809547),(2401,596749668373890757673549439115),(595,89395775644819718719441263574837084346),(626,89728082638809351015518431189772239004),(663,1557204808612314280346672703181287901225745529452687876220),(1964,39216668233449967564278483153702608973),(213,7379566877543385006110),(1666,16529431240452842414264),(2476,1064705510444298359826988523659),(437,2843641773434440859634892872320156733956268096),(436,1563325809208508378317961544513447956602111288182579650589),(2439,645640975176375820398073137778111947180204691887933501005843686107478922700406889004852539985285030671271448301623427079)]
noncomputable def s19 := ReplayFast.carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s18,ReplayFast.get4 s18 0) p18).1 a18 = true := by
  simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : ReplayFast.Good4 f s18) : ReplayFast.Good4 f s19 := ReplayFast.splice4 h ok18

def p19 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 61435283078587933 156434487968335574 47080806734306730 167126684462551398) (.w4 102952825056072338 61618386310466122 118994059851533585 13160336102720106)) (.seq (.w4 224829424319660722 77899739875050630 333901802190212070 46655153887061142) (.w4 95349659141081406 36100022697659038 235393042235201658 326731564734945978))) (.seq (.seq (.w4 102951351880583510 156295803519831026 156712630075855446 167267422081583042) (.w4 61618386142956590 44268702828661865 240170931311414194 275924047388147718)) (.seq (.w4 286760180975999222 252985357018931974 36100391976371058 246227698613423254) (.w4 156434487968334106 156715310163626902 68716306298375214 108585253944494886)))) (.seq (.seq (.seq (.w4 107315171927721774 104505923992230758 240310208703694074 110412199625294118) (.w4 267193405202433142 165161543731583186 156712630075855450 30050677332576194)) (.seq (.w4 47887810856817298 45817441995656114 67203093591821246 265086405946840706) (.w4 108581783382985050 104360174213467122 92678777996513018 308709087397746810))) (.seq (.seq (.w4 48767672322164906 303747911851910754 292108128277826538 273280241532608610) (.w4 258605416213054281 105624427793814770 15413849613306051 78890833544547306)) (.seq (.w4 124905365100237174 105773429015907442 46374426470320898 90427051102635286) (.seq (.w4 297597740910584114 220474760981325626 107596951702546098 199922380505551194) (.w4 105628267582394970 30332276823229270 95070696741342134 308709087404165806)))))) (.seq (.seq (.seq (.seq (.w4 210193571465726122 345723076868769130 57494478948041847 30895106405374690) (.w4 299426353206331266 92114677150195054 156573739448994830 105484880119533306)) (.seq (.w4 345872928265799850 30329738415349103 24282785283737795 244257382257855466) (.w4 105346878528358594 57075126974094918 353330773900330870 156575229797010418))) (.seq (.seq (.w4 105628267582394970 308709087373233078 48767672322164906 353367199630957934) (.w4 130537866882780613 195414949741923478 9359268763213374 360990142824874)) (.seq (.w4 81560615115227150 28218723357624578 212871526637051318 310820429026629026) (.w4 322369999693744470 107597037572138018 165160465694921050 105485971041226490)))) (.seq (.seq (.seq (.w4 73115038658135370 308709087398791822 48767672322164906 73158860315499886) (.w4 215540337753656545 133771826972793346 109709641839742590 113409781902148446)) (.seq (.w4 204713188754918489 72128420301702002 106188417134690318 109989506160984866) (.w4 240738657432968630 194857548951389102 107877851118768662 311109527628218370))) (.seq (.seq (.w4 73122155411999230 95069399844070118 78040425786705182 156292264378436534) (.w4 165301220363276638 69880945458351866 167271605211961174 168534603725514338)) (.seq (.w4 104359310840373690 167275629611517278 275883126108000910 106193515453682582) (.seq (.w4 80723126559116266 15840125046430818 106047645302721034 55949317224472842) (.w4 95070224409892998 46092925491415342 298443153677550026 244538925933592578))))))) (.seq (.seq (.seq (.seq (.seq (.w4 164595677495497050 105628267582394966 109709976897258326 262126400612535202) (.w4 333768503676177342 69879489499827186 49470711263857518 345872928264226518)) (.seq (.w4 242142063695926167 240741831174196506 156575225457609274 345723772742078202) (.w4 71427862937314918 255658549247150326 234540405219593498 63828082423302666))) (.seq (.seq (.w4 199360474398531850 192183781352478318 82686175707990010 298998200655349030) (.w4 176421831422583262 195140527079753414 92685821868450494 134900209186311022)) (.seq (.w4 30050677201899878 48628150309556878 61582965598651774 345724923843118394) (.w4 40639189130843031 156296027041762813 283800956095660314 81286140992097918)))) (.seq (.seq (.seq (.w4 156295803622983830 61574160934836054 156715310047630230 46094428734948682) (.w4 9929455535857954 167267941674058582 182433451019932302 232009595796916014)) (.seq (.w4 345721943086010106 247352907024077891 114913106324167218 165160220881653374) (.w4 247064662986132526 244781184545788254 168677154751056818 105626669911057670))) (.seq (.seq (.w4 345724236498666854 219484998847079687 63685648674130542 114914141636724590) (.w4 262132769809962050 220888963366849282 68752786443405174 46092925491414462)) (.seq (.w4 156438826069205298 105625617607497938 48628150309556878 176420856266294654) (.seq (.w4 9929455472544782 47080806608997270 345723519249879398 64675418283943526) (.w4 126033695835490898 156440509628358766 345721943086010106 114914519517009871)))))) (.seq (.seq (.seq (.seq (.w4 81278466057639886 49471359708366534 176420856244406642 104357150638408834) (.w4 156712630075851606 130501317816952418 309976678444114782 51724873156732054)) (.seq (.w4 108581452791488958 156295803383388966 156715310163626902 48629906823382978) (.w4 61575247507031422 81321634648758102 332388131341935845 206119472800663457))) (.seq (.seq (.w4 117314839219341462 134901922940920670 167267421950906726 156291461273290086) (.w4 47078569217823638 117350431603627862 24558904327476457 117589772851158486)) (.seq (.w4 107173974719011314 195134106048078406 44832090663095230 337986462102523198) (.seq (.w4 109706751266456958 156575229797010418 47080806734303818 30053868362600806) (.w4 130359979033039506 125891631430834698 95074914659800366 45818051900279086))))) (.seq (.seq (.seq (.w4 298443153690527006 109004326586098958 48629906951047106 269726851813410174) (.w4 107596994793638926 156715310019058570 125859884098982234 9361141304727266)) (.seq (.w4 28086549937980702 315467059654887574 48630186092994070 244534699835853970) (.w4 156292264330337162 134901922829898078 345726744778576230 24280431752287127))) (.seq (.seq (.w4 348543118095490630 308709087373232782 269727032195482986 107604167432932366) (.w4 156715310155501914 176419546320406466 265087289665627746 156292264423918738)) (.seq (.w4 119102470160585358 255132432675965102 249636403705224689 64960411931713573) (.seq (.w4 249601571409436014 167130537083342330 133880379041977238 108587886721958770) (.w4 156292264637177954 45817084519616862 103379916794956518 118046851971484954))))))))
def a19 : List (Nat × Nat) := [(1883,40047760269176239040050658426510483487),(288,309517352166097980254226456583),(2361,314474552489364706894788419591),(437,62569290731949997681123392),(1253,40047192327042898080706812765821722653),(784,328066599543135422588861008626297449209872),(1812,7379566928124074065948),(1773,631425893485897564108839018573),(894,347128061451684275630722806393169397415967),(951,2832522706812932274391578902798702795005616135),(838,2687521583457365490791811328037374473020063772)]
noncomputable def s20 := ReplayFast.carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s19,ReplayFast.get4 s19 0) p19).1 a19 = true := by
  simp only [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : ReplayFast.Good4 f s19) : ReplayFast.Good4 f s20 := ReplayFast.splice4 h ok19

def p20 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 118048338156784921 55107048371726017 46095506812110646 48773629573537266) (.w4 167127899973422362 156294364797670034 337984532622714466 249601777557373222)) (.seq (.w4 125930251592993778 195141948708947389 10347574841247102 118012225958906814) (.w4 167268384122805330 156712630075855194 345722557316138946 125468851972900567))) (.seq (.seq (.w4 22880633001018542 246223674027215918 36102479579255130 71663774014246) (.w4 156434500878670702 292637342558126362 327715236808950574 234548892324531166)) (.seq (.w4 83952568331602770 244534699792861486 247064662960180118 156434500796878586) (.w4 210194580655243546 156297134921550026 282256189615998678 214274224152578346)))) (.seq (.seq (.seq (.w4 325886426874317642 267194891379477506 79167979066823238 101690955253585139) (.w4 264800481338657266 188661818154485154 228211019404088022 77063196070709102)) (.seq (.w4 46093582662174442 267191983618464622 156715310155372754 292524353556121538) (.w4 30047756786797582 102951351880321942 47078672054294358 247110400383977674))) (.seq (.seq (.w4 228211015199039877 308710414548801050 45812107685464206 196260950881666334) (.w4 129832693166054254 69882985619857522 112661843438016342 61580805296429910)) (.seq (.w4 235384306120589578 104357150638408834 134901922878391126 292287129675040058) (.seq (.w4 24984785000926789 268746654395993066 318566758816222826 31040336427817522) (.w4 352129608388286 244532625334666014 156433001907683610 156295803622986082)))))) (.seq (.seq (.seq (.seq (.w4 165160465702652822 105628267500605178 345724988129215318 354313926468477043) (.w4 156297757856039818 164739331369800034 353151566679086 38069651664864030)) (.seq (.w4 156436901665636354 287637024397922902 162770986554303441 85641663002380666) (.w4 287598910922097950 157840407029817466 10351539366862946 156433001914368786))) (.seq (.seq (.w4 156715310196005074 78039854464305090 156297899428611434 345723076868775338) (.w4 107740102901407727 343751386200215970 36099567342649738 339396379767016462)) (.seq (.w4 104363262294821874 134901922886259270 30329845862040890 104787978690562218) (.w4 267194891320631278 259776770041120470 22735922669754865 74524543914280198)))) (.seq (.seq (.seq (.w4 259731346252438554 79449574321098310 185849074085071850 60875176426801454) (.w4 134901914242981870 78039854333628774 156297899428611434 102950909455834538)) (.seq (.w4 47894708574295894 200490020673364910 84374871110654294 82686175703926922) (.w4 46092925495084962 55108255149793318 107602586734233398 134901905650030422))) (.seq (.seq (.w4 48766456789012838 267194891475946794 287642792457209558 353886327941441057) (.w4 115482674840667422 125470793215577218 287881760108380450 156292264630625806)) (.seq (.w4 44826378320027050 156715310155504178 172025181893628258 108582801485273990) (.seq (.w4 10351736915961406 267194891303977746 134901927181486998 345723008120852838) (.w4 207385070880463719 318569816941599622 134901922829899986 68751944570179942))))))) (.seq (.seq (.seq (.seq (.seq (.w4 84373591291135262 129832315404879126 118580110828707830 61579065754190678) (.w4 47085608603291994 202703497633795058 345723772747319866 170788984946009702)) (.seq (.w4 208787893217862982 202740733885226442 128564458238446586 207377000584258402) (.w4 98875616899696322 48064001976109406 289568788935543086 129832315186520746))) (.seq (.seq (.w4 31033984349183990 118573715766578878 156433001911623794 156295803622986082) (.w4 156712630075853718 61573568326731714 328276493651781218 292103489672645634)) (.seq (.w4 291682497034914794 156436764530121154 134897185614793858 345729794285834598) (.w4 211186928735656355 46657030830361390 67485689655657766 129840566034566846)))) (.seq (.seq (.seq (.w4 112663673041000866 105483050548534054 134900067515042802 30049586361075002) (.w4 292245442672790082 210196208668706518 108587898509698658 27655232229680558)) (.seq (.w4 134903705244339330 30049586361075002 292245442672790082 210196208668706518) (.w4 100846065217021538 292530035948199858 112662217200576038 95077985386435038))) (.seq (.seq (.w4 308709087386208594 69882985624183010 292245442672789678 244535004572751702) (.w4 47078569151893850 298155419857167970 83671510184695666 46374426286820482)) (.seq (.w4 67485689440830750 108584502099117946 24569152369004014 107039898776574530) (.seq (.w4 165160220881783794 30052236335583834 132648237514426542 118572822341296242) (.w4 61580805296429862 103417424773186874 274657358494243245 83675525971386490)))))) (.seq (.seq (.seq (.seq (.w4 95069588653279582 67766498733132386 286902206950475646 64952032646473178) (.w4 118572822241807978 292245442662570790 156292264386168534 345723077007187370)) (.seq (.w4 131520340400834263 228072704219221526 42856616314609226 354745013965190) (.w4 40885647013780142 47924342552069074 351077024353035206 92114676924360382))) (.seq (.seq (.w4 104360131269168142 109709654744700466 131244122511312270 54678002536881578) (.w4 351115399807175970 21750760251261553 80294651985068598 107039014035196906)) (.seq (.w4 156299054780973430 774233660820530 28640716916333846 322084508944631046) (.w4 164877483346429566 50037277529935610 131240433243851338 246223845848587690)))) (.seq (.seq (.seq (.w4 47081459473386874 40746614637790698 18789066951533735 212285218953422) (.w4 21744627018694678 128285495560700382 345305137893412326 126876089452791462)) (.seq (.w4 109004455421747814 165301220371010122 50035443588731534 89304350981426226) (.w4 118291527806291602 30332633379186426 199918446393627014 156712630075853810))) (.seq (.seq (.w4 59184883471944826 273387812371539554 305048508258124718 109988398039245450) (.w4 330108100608071194 156575229751659150 134901927181487130 92678988459741542)) (.seq (.w4 48773693832763222 246230949783733778 156292685332546322 345723076868768606) (.seq (.w4 200903183406638247 35818367250662386 28218723261677578 309840764172829830) (.w4 107174838035877350 308717140650824474 330101185584111550 330138148129280350))))))))
def a20 : List (Nat × Nat) := [(1440,4888642607961113068164259188547723),(437,900826034856370240),(2494,190835121805556865769469230667172192680600677068005404),(2345,643114936659273191079777730630331603642187798508330093385779476027278372460381771491646037517486152040032869946071678993)]
noncomputable def s21 := ReplayFast.carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s20,ReplayFast.get4 s20 0) p20).1 a20 = true := by
  simp only [s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : ReplayFast.Good4 f s20) : ReplayFast.Good4 f s21 := ReplayFast.splice4 h ok20

def p21 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 167271605337793701 210194267141245922 54678002681056914 121393598078717218) (.w4 240314078319018846 134900166277268242 61576080832791866 187789069079613786)) (.seq (.w4 115197647892447830 59183225736992926 298434576392326718 125189756236405458) (.w4 69315337102103826 164598593940032466 167271605329923834 131240433243851338))) (.seq (.seq (.w4 351073274673307050 121389513263618902 47078568931299674 251572273315817058) (.w4 40889559783115830 297312907160917106 187965054018724158 45812103359694414)) (.seq (.w4 223566274397413854 156715310163627034 92678902506787470 167276097765185366) (.w4 171350853541104626 16821400530652138 216810015747018262 131240433094690450)))) (.seq (.seq (.seq (.w4 121389693677411754 184125049659265370 107884770589609014 107596200115114758) (.w4 210194267196820506 351073274871221906 30332633175628630 10910670876771642)) (.seq (.w4 156290859971454118 259138130952653454 305052266354508214 162627139261899842) (.w4 107599039224291546 48770644429704954 47640565399496442 125187784845887266))) (.seq (.seq (.w4 62701276420972266 54678041142039574 47080119615556898 131241412608068542) (.w4 345729794285831894 19492655403537159 11470120546140482 123215673216540914)) (.seq (.w4 106470034022800578 107316155363824390 59181902875793426 164739644755087714) (.seq (.w4 156715310163366470 131240433150395790 246223845848587690 156290859979836538) (.w4 345872451577513274 95920236008285794 21603717811080766 22166380088858582)))))) (.seq (.seq (.seq (.seq (.w4 28078509759205018 235384143241479302 107879156836276922 298440885933515718) (.w4 46093273424535486 105764555466282006 48767208636884134 112379728642116898)) (.seq (.w4 165158627511439710 167271605329923834 50035443461196846 210194267138493818) (.w4 267194891261120146 45812635135747682 65234396622034870 345723776936380986))) (.seq (.seq (.w4 33289224528239511 252553622569816970 131520563875224050 45812949620826042) (.w4 248481482755998722 22873069581700298 316175441386866098 48626939052237446)) (.seq (.w4 92678361565694882 165302594752810034 167271605329923834 50035443461196846) (.w4 156290859989011834 351115399705468330 348965949017106065 64679528816937998)))) (.seq (.seq (.seq (.w4 258183650484620774 107601143725625734 267194126885787858 235949747421643614) (.w4 156575238367023454 47084204010308370 157882828207100250 29063307207055325)) (.seq (.w4 199214853217520514 299428079812022802 57078081871875046 156433002093544726) (.w4 156715310163629910 105765710733447822 286612739321696646 118291527765658670))) (.seq (.seq (.w4 131239234874973014 47084843995825878 157882828246551182 275785856648154597) (.w4 267194891326000122 157807646142956906 167131503628716838 118300508380664466)) (.seq (.w4 109713618899639126 131241412627599010 223562937167840982 199643099184730458) (.seq (.w4 28922565361338574 287043163439300934 125189756463940278 156292230025906106) (.w4 109706751416929306 134901656664474462 345867155930285370 105765220272547426))))))) (.seq (.seq (.seq (.seq (.seq (.w4 337564335489749370 156433032165792442 109709641942372706 210194035211699038) (.w4 134904014381974450 233740334519223610 314621818740348649 262130592475978254)) (.seq (.w4 96197034767620230 51723125143177870 60166682916357450 233703874684592606) (.w4 92959084885778526 107594508055940582 50037281834604754 48628150420704634))) (.seq (.seq (.w4 157840522801120570 210202152777359326 267194891261120146 187964563540387426) (.w4 112381481030978850 351073687206564230 47083104501564814 267194891261120146)) (.seq (.w4 105352603885414139 24284065294650422 92678859483188174 36106735753172822) (.w4 199918446393625498 33426461573975042 291685627975368714 223570964366692702)))) (.seq (.seq (.seq (.w4 305049904075181042 298435250754226418 298998209294967166 61576656368243342) (.w4 109708138744451418 351069980698545166 80612178945445626 234682998390065045)) (.seq (.w4 125186483601737518 46093440908331250 167129093974335778 131244122511315602) (.w4 106478267355569578 28217881463036650 112379200403479074 156440432248424150))) (.seq (.seq (.w4 156712630075855446 71389597022758498 46374598063097858 15412814519012782) (.w4 125189867990483758 354317220689546906 275778465044825902 109711286887978526)) (.seq (.w4 36106735753167710 199918446393625498 167276862325072614 33426461527706578) (.seq (.w4 291685627975368714 156440432207528230 156712630075855446 16546140468744722) (.w4 156290859989011442 230141999283510698 16822143624874662 214698910501504262)))))) (.seq (.seq (.seq (.seq (.w4 107173987855174602 308717140454083282 95071083267294510 310820428958860214) (.w4 22167462240387542 314338037186756618 40750686437444506 240312871387857922)) (.seq (.w4 10351775590064226 156433001914106642 199920787122755794 156712630075855446) (.w4 156290859989013138 345732353969036714 107314308639916663 9932784250457574))) (.seq (.seq (.w4 156715310218022178 70018384465562554 210194035210257790 267194891261120146) (.w4 101831906144659042 51302089534670266 30895106588744454 108580963207685550)) (.seq (.w4 104783842652262754 47078199601071462 61576656408217970 30937613902090586) (.w4 28645668967612557 105767738052248838 285767635465209014 211108427798834)))) (.seq (.seq (.seq (.w4 340234452292933766 309553503687353882 199922380505555422 134901927181488714) (.w4 109709976897261926 70018384465560414 105485343873893758 92676312568103194)) (.seq (.w4 156290859989014358 30937613980212650 175854075217644169 30894445226433874) (.w4 92676312585406834 131239144753662962 22209492929021654 112382198098239933))) (.seq (.seq (.w4 105764538437275110 131810800432915982 134903297449198198 131242812605924666) (.w4 345729794285831894 178528070497117947 345723128411522446 92678206782079607)) (.seq (.w4 349105282206572991 10349743853609406 70452516687226 48064646439307918) (.seq (.w4 312228486633424158 118298695903282718 156433001835207510 165301220413215074) (.w4 131242812605927162 351073618280258986 312262739012292954 0))))))))
def a21 : List (Nat × Nat) := [(1765,2843688057486271008359635541537662150334570556),(2479,21468303263546905776632025793310090528739675471949),(2494,7379260632768723812411),(157,975559320395158556305827913756),(2159,148102821827766382478450827),(2218,631409872709661124445696688145)]
noncomputable def s22 := ReplayFast.carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s21,ReplayFast.get4 s21 0) p21).1 a21 = true := by
  simp only [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : ReplayFast.Good4 f s21) : ReplayFast.Good4 f s22 := ReplayFast.splice4 h ok21

def p22 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 5533476167427681 23011217461809534 45248500787645974 322080312761590238) (.w4 216390328848687034 59182701659753674 46093363579258346 316177107771788578)) (.seq (.w4 55382927114182542 165162265240735098 167130549993673306 92686349998555998) (.w4 47078199601071462 210200967348291954 267194891261120146 295763440914638434))) (.seq (.seq (.w4 107597123719208298 131242490381274874 345729794285831894 299428457608552335) (.w4 175854719412019842 61716289942002970 284228817441981886 49471823754234810)) (.seq (.w4 312229547492968390 210198261514439242 267194126855377550 156299694735165238) (.w4 312271852919391958 74073184346953 45811519480726134 27662430617280550)))) (.seq (.seq (.seq (.w4 223566278549244914 156715310163759702 64951276690280082 286613332029148770) (.w4 61575999373250210 48027345754329434 84237822955422998 345723622358059590)) (.seq (.w4 23016160774231915 178571239260097510 261844461564533813 42439604791480702) (.w4 36104614159385774 45812103472947462 30334029168189918 156715310155504178))) (.seq (.seq (.w4 309133713597469026 316733233022176190 51722536695961606 85082248007976222) (.w4 109714400680681426 129550840203778258 167268641700390650 22169584196193938)) (.seq (.w4 61577420826810198 271280993454368354 345723149926074710 271277283676298783) (.seq (.w4 210904586008855998 64955455652824614 131809404872625762 47078173868237482) (.w4 22169584026585030 156290859989014358 295734177187306922 47360035388071582)))))) (.seq (.seq (.seq (.seq (.w4 61714954403515326 284228817441981886 49471823755414906 22169583992637382) (.w4 107604523764221750 167267941772630226 267194891261120146 107877974874629730)) (.seq (.w4 27805148194604310 284500916561969154 107597419930648882 165162265286349150) (.w4 156712630075855450 131662740251283090 210196208477218554 261947980162073362))) (.seq (.seq (.w4 115197647885370158 128282394631411858 23995756851431042 189791875361475562) (.w4 27659699033543238 125188721135125902 46376118467110570 106473010524922162)) (.seq (.w4 67208225985727918 349529874136106262 78605170861999634 267194126855375798) (.w4 131663044955145578 210192875629913850 102150782906599126 16818144909001245)))) (.seq (.seq (.seq (.w4 311385564913140274 58621078977580010 102108275671639094 53275214638550446) (.w4 106188485864130198 349100737920435486 299000614668672582 333347369391694986)) (.seq (.w4 105484235801691666 107596934519521586 164878990725945174 167271605329923834) (.w4 50035606968667806 156290859989011834 89343671364558250 118290187630090865))) (.seq (.seq (.w4 156712630075855194 45811518127310550 65234396644705618 345723128449272726) (.w4 267474953176784459 301531428257601942 67205176494593562 106187833019145514)) (.seq (.w4 272689537638932786 24421246350728778 54687142239217434 10769636982589626) (.seq (.w4 107033585173731906 164597270928362482 156715310163759702 351073682800054926) (.w4 131241412347235450 47084843995825878 102397248468788834 45813344634185479))))))) (.seq (.seq (.seq (.seq (.seq (.w4 71217289959970 175014336004557878 156575229751659810 134901927181490386) (.w4 267194126845543738 61583365073996354 175052801924862298 175010286156325077)) (.seq (.w4 129551231327866530 107597514303539690 267194126743443286 61576081013804702) (.w4 297274288035139930 265505225449873506 67203892392171930 329123505246504214))) (.seq (.seq (.w4 156433001904809678 131242812615627350 78608301866163626 50032493021433122) (.w4 156712630075853946 156290860193746590 231170238080067170 305022211292336474)) (.seq (.w4 64959187813868274 31043128386063970 248053433471798946 107597239425630502) (.w4 156712630075856726 351073682893115026 112424619556538070 90144992238838393)))) (.seq (.seq (.seq (.w4 333201486295532830 167129093960436574 345724236538647186 262125515622622463) (.w4 51583186620712806 85077948558542710 345872928306565638 306175812806280635)) (.seq (.w4 57915042141898174 98877949173896442 51581687538846054 109003175534725466) (.w4 70018384465564306 48107587311830398 131522698611592725 220894014471476222))) (.seq (.seq (.w4 45811630948681590 48070960035595550 167130549993673290 70018384454029970) (.w4 333200025997346174 131248421809884282 107600224425156010 345872928277729626)) (.seq (.w4 352205677226268607 210194722461649238 84133987805367954 84100298135506209) (.seq (.w4 85077321457011682 131663350198111906 47084843972503290 61576355664959318) (.w4 305015889276768602 271273559694451442 64952723896997682 131241412378955362)))))) (.seq (.seq (.seq (.seq (.w4 351073682730327466 47078173911615190 345728054783182790 248334362950798715) (.w4 277186303790352174 167269831385359886 70018384465562178 112389052909554034)) (.seq (.w4 267194127026556574 156292264516846906 131846392917067478 280843708954780125) (.w4 64952724110120754 49472931688943202 92397590681946054 61576656539422366))) (.seq (.seq (.w4 210199592999652338 186654974375167290 117173758122198870 14008179731667734) (.w4 246223820040115978 164600646727172882 345726422716584526 113652026679135491)) (.seq (.w4 42011521128401950 13159653298215042 345863621129997382 117166396558579843) (.seq (.w4 164600646832560982 42437474642891430 64248577115750402 173043551693900078) (.w4 165300958379974918 69882959855423950 109004326664211478 35818148226596874))))) (.seq (.seq (.seq (.w4 107882468183441422 46094428869697930 156431597550902954 156712630075855446) (.w4 120090999991108446 107453542847685542 321374456432099726 55246492996668766)) (.seq (.w4 164600646832556202 167834542408929870 82685235119719830 166994107508136122) (.w4 108865341512028514 83247704079930266 14990675056992018 235384310415688698))) (.seq (.seq (.w4 95074167292234746 61579065946342686 47080806734827870 119668787526046054) (.w4 79869368764139802 102956209502227618 156712630075858346 293789509091791490)) (.seq (.w4 46094428894595374 210193571367296682 30761892788151906 240734796098374650) (.seq (.w4 95071487162258738 267193779064472862 243940281801577090 253965597469507894) (.w4 24137125755295498 164174770691575882 148693677038047326 138907790))))))))
def a22 : List (Nat × Nat) := [(1498,190088386269956923497963419612327671701606966976667776),(1268,4772631730284010429997578148767028658592784413),(1927,4888602994786550273676039433576525),(1938,4766878825697003041800035964665995),(2497,631425893485884053309554417803),(2069,314465182576311850933535514631),(2367,5172640919436472863197856443490428),(366,89727778360575032046033856982332588172),(341,345766932572277063643813198985117842940043),(437,109957672968256),(1568,631407756019439530783931850782),(1636,23204026052323332095738672990147867047055302549532),(1059,18374772427271305389887597744625375835877662053304768265632426606150615917399222977715695723356167)]
noncomputable def s23 := ReplayFast.carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s22,ReplayFast.get4 s22 0) p22).1 a22 = true := by
  simp only [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : ReplayFast.Good4 f s22) : ReplayFast.Good4 f s23 := ReplayFast.splice4 h ok22

def p23 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 145597499540181049 144471629694308530 143345755556221130 142219864238264534) (.w4 141375452192116962 140671773339488490 277890850255081722 139545920676368658)) (.seq (.w4 138560771141996834 137439260690551082 255795116119888174 170085470315155770) (.w4 155310443488546598 7390799177126110 49897820078539770 492592020784942))) (.seq (.seq (.w4 28080713159478018 352196979840189218 55523694411323938 302102195229363194) (.w4 138698162941008274 27662430646897998 104361617384868850 166848911838614086)) (.seq (.w4 156434608267792982 149538359678013682 166989700959376002 71663802454618) (.w4 136024880637616286 167974326384529174 135041745436874290 95074983200625206)))) (.seq (.seq (.seq (.w4 69878042273842462 345722565810001750 36104992163271223 235955446781119582) (.w4 156438319081915642 134901927276515682 166990117471719782 95077139128321206)) (.seq (.w4 135083355293418782 135045134274989305 223144375219985834 61581080071703182) (.w4 164075277842978646 171778408867106033 27663070711844402 21040587549347379))) (.seq (.seq (.w4 282398074818596026 239187263713381846 345584259194625090 104925069856677686) (.w4 48345051732447734 300688399135868510 240734787432678534 54678346355772410)) (.seq (.w4 267194899939396594 199920928806475986 156715310163628618 33144393624654466) (.seq (.w4 293789509128750138 46094428894595682 210193571367296682 48767921372726110) (.w4 56974053615928634 120404213409064733 226522813855239190 276198727587662862)))))) (.seq (.seq (.seq (.seq (.w4 345729794295532958 39196582372084647 10915459773400151 120120638195043262) (.w4 67485375925788334 120404604435241614 254532782484292902 107876970683106306)) (.seq (.w4 104929016996241670 56932057145481778 267194899939394322 164880068754872530) (.w4 160375150552617562 12737092891513474 42433514558653082 95074983328284674))) (.seq (.seq (.w4 69878042273842462 78042156399269718 345872928264226154 68470998145467987) (.w4 49896686189877386 111397130163914542 240740508625472526 54678346355772410)) (.seq (.w4 56936914814960890 30333934623197354 156295803622984690 166708449227507002) (.w4 293789509128749722 82685372555396586 276198727587666118 220753165084067542)))) (.seq (.seq (.seq (.w4 352306210805065314 108864302076461930 226522813855239222 166711709053425046) (.w4 223145870045022146 156438147223194254 134901927181488482 56478136290840934)) (.seq (.w4 57352955355272694 90293846978792966 236518568608467962 78040425550120618) (.w4 113787103457774922 220751842369932698 156712630075858346 293789509091791490))) (.seq (.seq (.w4 46094428894594706 345728054735871658 246222737806104707 130959933133490398) (.w4 196402307049789782 294779756792847786 46094428894595374 210193571367296682)) (.seq (.w4 42118132179998850 107876386733752982 77344645373567238 118155170977487410) (.seq (.w4 156575229760310606 47080806734962090 166990117471719782 71663698649274) (.w4 46094428894601374 30335343331581610 111082155763902054 18932454230401610))))))) (.seq (.seq (.seq (.seq (.seq (.w4 231443385967641666 42295023530082310 107876386733760470 307866509496361222) (.w4 283095817962850438 44832090627446274 156438319082179702 164878995116331362)) (.seq (.w4 156715310163759702 294779765494190542 293789509128750138 276198727587666118) (.w4 110876511656018782 198232753386229217 56511038790374190 90284514025080158))) (.seq (.seq (.w4 107882631467049314 107595478498354914 166708324726283690 71663698649274) (.w4 46094428894601374 30335343331581610 345863814345197738 107885971821799010)) (.seq (.w4 226521972041652318 223564783856063894 223148283640222042 69884591884667534) (.w4 61582016595302230 23293339877615202 297451973765045718 44832090839654794)))) (.seq (.seq (.seq (.w4 78040412728528246 30332311256633990 165304334214566238 160375150470827770) (.w4 42433068006707842 95074983328284674 210193318164104478 345732195101382786)) (.seq (.w4 161920222159472863 48767371800020246 198232405504893518 113790255828112190) (.w4 267196858373180826 166708337446817530 293789509091795130 276198727587666118))) (.seq (.seq (.w4 220792485640341206 164878990584779845 193584572116538439 71287036412498778) (.w4 271559123493920482 278031845410281102 106048938090890578 55244263820302090)) (.seq (.w4 240315053202802026 27662430516743434 14989635749088350 48485973877653518) (.seq (.w4 235385517350127206 321377346853210430 302102096332529426 107599803570393910) (.w4 109009338872435038 164597520076966806 47080806734959190 166708449221349734)))))) (.seq (.seq (.seq (.seq (.w4 2749502927606410 70860522848362 97041399518273694 69878042273842462) (.w4 345728376899442518 332355234888918630 267194242893021478 321414326566194938)) (.seq (.w4 15416168974061005 281126992120316594 42433068006448554 223141248713555970) (.w4 69884591884667534 332353458071213910 156712630075851046 39061951359592034))) (.seq (.seq (.w4 156575229869628482 116571239709082462 134621830792029418 177402960630973322) (.w4 105913444794701398 64669363440389062 67485522012212174 90285845454718230)) (.seq (.w4 177123920959709538 291970062474485870 267194895524495654 164878990758710298) (.w4 166708449218072314 12736903760904270 42433514558652874 69878686535319554)))) (.seq (.seq (.seq (.w4 321375542938241974 95074983260259734 210193318164104478 177163868671378746) (.w4 345167480171990117 24561919395438278 177126729808946406 267191047254909870)) (.seq (.w4 166708337446817530 276198727587666118 220749974054045398 108866018936071778) (.w4 173037199511326214 28224448453086062 339397367592715122 50317124577730666))) (.seq (.seq (.w4 165158769285992798 166708337446817530 276198727587666118 345728376996824790) (.w4 123082628119954839 189793490280579774 27662430516743454 302099983148715490)) (.seq (.w4 267196115365335862 2753376987186490 95070696950923266 69878042273842462) (.seq (.w4 345723175801263958 317892170065679823 271554837126257805 52426456083928970) (.w4 308994097086662518 201615817435324810 51349022 0))))))))
def a23 : List (Nat × Nat) := [(959,2832537684886315968577950674515662417045184528),(277,6004009227108417315559442431115272),(2180,4766844158236381487936520388608058),(1568,7121091784129710129182),(1297,91277958146518317667704839),(1260,1280750516291619319770272362182888607880861459261566653272319154446344),(357,7121091784129710129211),(1395,77076142092232134102720576),(2258,7139962816010994735275237703933969),(391,99966992895252015377994171488122421511838124505391929144409511436190403100700)]
noncomputable def s24 := ReplayFast.carry4 6 s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s23,ReplayFast.get4 s23 0) p23).1 a23 = true := by
  simp only [s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : ReplayFast.Good4 f s23) : ReplayFast.Good4 f s24 := ReplayFast.splice4 h ok23

def p24 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 119846610733303325 104500860312424078 246220551781556402 223569654348055314) (.w4 47080806767202650 294779756898226534 61581616899752878 50320388938991554)) (.seq (.w4 345872928403293022 19211244937845423 208361858017856470 55805822225941582) (.w4 240171923612042418 283798247198236118 264947949197926414 164878994964681050))) (.seq (.seq (.w4 42433364478464598 112239072802439170 235947767423636098 156575238367023454) (.w4 23293339885610594 297451973765045718 315466454131089802 112239515130202262)) (.seq (.w4 30334922591248202 223569654393672030 47080806734958938 166990117471719782) (.w4 293789509128749722 276198727587666118 50320388938991318 344425813400168038)))) (.seq (.seq (.seq (.w4 306884675677520754 283097110924042778 130957077037121830 220748286119054498) (.w4 156712630075858346 70452770574978 46094428894601374 345728054735871658)) (.seq (.w4 3451330672629891 109145656916383638 40750213804393734 222720217367907346) (.w4 160375146277705958 5282777718002314 293789509128750138 22870771783240390))) (.seq (.seq (.w4 116885385537326490 51726363622710698 108765444970972446 108723452860244201) (.w4 134901927181096498 174869896350339430 120403822746209690 176838516093424590)) (.seq (.w4 51728021480081346 345729794397504798 182889008327200095 45813735398639478) (.seq (.w4 122380675909747502 44832090650253406 77344250069458742 114490876749614454) (.w4 156575229760310682 134901910033997226 5286651777585510 223148253531669686)))))) (.seq (.seq (.seq (.seq (.w4 218918647210773134 105769666574621042 46093106001544902 345732195092078250) (.w4 45250433472695547 6128791668987914 182610475398005386 87336873799126038)) (.seq (.w4 87611785980483382 495336444724518 40746803587522914 290559728143500290) (.w4 107039770119970926 267194899939396594 165158769182709970 160234743797059322))) (.seq (.seq (.w4 38069737717043842 223148253531669686 178391468949703310 61012929119982014) (.w4 276198727547294626 61579387920517058 345722565906072890 15837818618552427)) (.seq (.w4 164739331422363094 16114603631514182 104785870024802306 165300958379974918) (.w4 167553801816576462 178388582670340770 228209348666789150 176838516258709690)))) (.seq (.seq (.seq (.w4 166711709017376190 235384310415688106 210198283170417658 276198727587666050) (.w4 134901922878392022 345732195172943162 109424039478727983 12596621654920231)) (.seq (.w4 109427389572127046 228489689779604906 156575225534156306 164878990758710298) (.w4 12737092881944314 97047463965295590 107878851998582118 228209348666789150))) (.seq (.seq (.w4 294777570819514762 51726423653818474 220748187409122590 83248292544191914) (.w4 61574783702605586 279902230875936598 18795174187571717 239753258642244286)) (.seq (.w4 17530357884849798 211125577778246 235387265378747174 224274406941989206) (.seq (.w4 164741384261012530 134901927181488718 95077169348284774 46093106002987718) (.w4 61579387920522922 345730550250276154 318566076014960747 42298214690784114))))))) (.seq (.seq (.seq (.seq (.seq (.w4 209074607877332438 90425251503475154 40611984817850886 344885300591789058) (.w4 291968498892737406 156575229751657310 165160212354375082 166708444923105018)) (.seq (.w4 71663712273326 174869230739726494 159812862103066994 176838516085300686) (.w4 69884591884666302 47078569108638970 268849185152898902 31033382936452114))) (.seq (.seq (.w4 228213020901842742 108582969014553594 119701088826107714 174871773261403042) (.w4 156295790554323074 165161857367478622 166708337446817530 46094428734955706)) (.seq (.w4 223185022803975850 245238898226698957 156573769540376758 134903297223761322) (.w4 95073260918736186 223141167092794654 222622073115315250 105764555573890253)))) (.seq (.seq (.seq (.w4 33154491247824410 30332276941193218 46374752893602810 48766383956232710) (.w4 61577738773531942 345723077019245994 10913046002570003 157274875756219970)) (.seq (.w4 108860849015554442 109991859904646634 210194765411062546 95069979571327558) (.w4 166994107604206878 14993436779024738 235384310415688698 279295240088785246))) (.seq (.seq (.w4 222585557081726554 156715310163627058 47084204010439442 223147441840132738) (.w4 77619058323596898 129698235132348646 267197635798179418 222585557032968378)) (.seq (.w4 223141166990827266 177225377971766586 279295240110540154 166704991819210154) (.seq (.w4 61581080071701950 115300883095427270 177400478212625454 354310503355325070) (.w4 199922376283069506 33144067212907086 46093488128459834 107876210491989674)))))) (.seq (.seq (.seq (.seq (.w4 222585415280959882 134901927173493386 189787752339280230 27656353180090662) (.w4 223144375424978046 61581616899752014 182577499928208994 180641954457259030)) (.seq (.w4 109009338903366710 46094428842039126 166994107554799274 14993436779024738) (.w4 107882468183441422 156431597562438026 156712630075855446 76461433708152362))) (.seq (.seq (.w4 283102835960122346 55245256063656114 112527135995006246 294779756792847786) (.w4 61579443927587014 332462925026493994 115335065373972054 158824104914256642)) (.seq (.w4 182610505525562390 107602724381590662 3729614405569562 71663702179990) (.w4 36100091417141406 165300958379974918 28217881461592526 222585557081725474)))) (.seq (.seq (.seq (.w4 156715310163628382 223144731775141418 51020567351991722 276198727547294374) (.w4 48631216825633698 61577764357870866 172298732655683174 156296082586010678)) (.seq (.w4 232745547035251038 109987728253980329 128426228860131798 107313088708945478) (.w4 87330822113263866 223564783949645518 160234653610217818 28930549822329502))) (.seq (.seq (.w4 293789509128749998 36102513780524762 165300958379974918 46375701881622990) (.w4 352129616251398 302096311066362654 134901922878396598 125328427843391846)) (.seq (.w4 159812290816447438 167971749376234414 104787488996787646 189785987154118598) (.seq (.w4 129698973736568122 223144375424975650 294462888342521558 159810637316557802) (.w4 28253912049066526 0 0 0))))))))
def a24 : List (Nat × Nat) := [(1585,106109382271040),(1581,1148547104105930816),(394,9408402480876774490142),(1348,9408488064664199602240),(1653,34714589286013692763722934267861534051090712231960),(200,22197395045673061053265252759971316258557350372301557987541023)]
noncomputable def s25 := ReplayFast.carry4 6 s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s24,ReplayFast.get4 s24 0) p24).1 a24 = true := by
  simp only [s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : ReplayFast.Good4 f s24) : ReplayFast.Good4 f s25 := ReplayFast.splice4 h ok24

def p25 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 51022212267705121 104780544056955822 222585557032965394 167971629214408106) (.w4 51730022934844058 223141167092794654 230742630966601314 28643306601647642)) (.seq (.w4 347411905227593258 108581607257213134 223570719681224770 42433364230869338) (.w4 30332276941193218 167554033863165178 156715310155500530 166707169217286498))) (.seq (.seq (.w4 47083499774346966 2463899337860706 107454264383177474 48492498067590578) (.w4 69315186630002566 127022556342854154 268739335910657514 86345741422634778)) (.seq (.w4 246223850138043922 156295803622982418 164880068805069850 33144509595713862) (.w4 293789509128750138 235947767203040302 107600619674342918 134901656502080130)))) (.seq (.seq (.seq (.w4 345726418441930042 49333898141607526 335733196601534050 30753561536438222) (.w4 290555355943477050 294779563756822926 293789509120099126 198376690391255694)) (.seq (.w4 134901656544940698 54678002578035046 283100971982325918 49331923530354278) (.w4 47085118771103166 223144375424980822 42124334112769750 240739675105460886))) (.seq (.seq (.w4 129691964457552890 112527136020827430 23439206593660282 51729992714880182) (.w4 30332276924810526 167554033863165178 61577738644428998 156712630075855198)) (.seq (.w4 44870625322537314 30365038703878985 164455579910087517 112521105916498894) (.seq (.w4 198370858044031838 223569654348059290 134901922928464218 33148766042391866) (.w4 46093106110464002 345728449872862890 90286068843447215 308013212692976362)))))) (.seq (.seq (.seq (.seq (.w4 345724459969088350 15417728024745279 281971322575457242 302102242483967282) (.w4 210194765456675162 11474999569749554 48773968631368334 2749670385453242)) (.seq (.w4 134897726823268354 33147713775404346 61577738793064646 306983997910623846) (.w4 345724038929516334 242423551553734843 352198813805383270 90286923657053478))) (.seq (.seq (.w4 108588148536973742 11473397475252922 118432084835374598 49331923520656190) (.w4 47080806776769522 293789509091791206 46094428773877182 223140299375320746)) (.seq (.w4 345723519348317610 198378837949841735 10347819787290810 210194722386940734) (.w4 2749163512860410 46094428960391170 267191133230538410 61577738554908418)))) (.seq (.seq (.seq (.w4 243274095818414278 231308115891784718 224131247108328382 48626939139134018) (.w4 11478628937174142 223140299375315522 46093105923951246 47078569058311850)) (.seq (.w4 345728054927363058 158686365016425787 499902201529098 183171136067141634) (.w4 30612781105483298 109989506198470718 40465650969282398 162767876905833834))) (.seq (.seq (.w4 129974362771099334 250451481192243514 59323615233775526 46656536890772114) (.w4 46796634408027446 69879446769829154 92960459141485198 202459439063177046)) (.seq (.w4 166708324726279302 59366590917969210 109852337992442121 345726744868751298) (.seq (.w4 326731165387626407 179837876488440378 303505292243181121 107599296945529122) (.w4 172760371680450390 47082868426612670 48207359531094658 106051694606526050))))))) (.seq (.seq (.seq (.seq (.seq (.w4 2608911412298182 223564942864485402 345723076966682970 279156335555487334) (.w4 172617757145503350 34410326643114450 163047693889116870 77341299596531226)) (.seq (.w4 213010249737118130 172756729503091610 62278690358102314 95634153499592026) (.w4 87752532050905654 68612066089305366 270854319608760226 199921718995130074))) (.seq (.seq (.w4 156714635755195286 167268637507391838 210194275783609390 202459439063173334) (.w4 156295803529397562 306703704050050658 46242716770830994 270683827511305122)) (.seq (.w4 50174759606093158 223564783943491366 166704991819207002 165021775875122786) (.w4 6122379470904414 267194891303977022 255544835509002082 243975507881304105)))) (.seq (.seq (.seq (.w4 193730785669221274 24285014364981418 168116244983520378 166570301537061878) (.w4 220468589161686086 109848751516230622 223569654393670642 69877599736500570)) (.seq (.w4 57353750033012566 46375908010560050 45670713060820258 156717371857380258) (.w4 70614859490914 9781953637974234 118712138005414758 47081459624251742))) (.seq (.seq (.w4 231689157996650338 246932764729741906 193728380639845078 107038687474157738) (.w4 105631639151907166 46233680168552030 133068062037581666 156295803417991994)) (.seq (.w4 166572788336236154 45812597383041542 345724923946272018 258605141322925623) (.seq (.w4 30189421789388258 267194891228610754 156719703784754106 4299754252698359) (.w4 179092338927796350 2609332419235258 18366326103280774 5138126301668962)))))) (.seq (.seq (.seq (.seq (.w4 341922885696689738 132929914435341858 107740979137549778 9218840219025930) (.w4 215862909403254 235390740225786662 166145671072252662 278880174403293778)) (.seq (.w4 156437576174731266 105626811711689058 95210970351731990 112809723401667878) (.w4 108583926534312294 65097502984178234 156295803529399918 115588521350202682))) (.seq (.seq (.w4 257482462623376918 249881448634190786 129973430641301054 162343504029091382) (.w4 167132182020688882 45952196738354106 83388372790478718 133077089955415318)) (.seq (.w4 47081777348680506 345732195172554962 36802859869832759 156434488126414306) (.seq (.w4 25124865293226338 156716233687503462 127303124973818471 323493614788748354) (.w4 105764529696875362 165578868459115110 332777848078401538 178951073057147850))))) (.seq (.seq (.seq (.w4 280988891711473514 160795872689984022 285354391172614890 245239134374135350) (.w4 69884317064039922 67486849194989398 46375908004268338 64107581699982626)) (.seq (.w4 90565967516207526 53270567462831870 282681040077391134 166708324726279302) (.w4 345867160267851066 168397735988143714 102959331915142978 46375908022619162))) (.seq (.seq (.w4 209533486675068194 326865284222879593 209779708455225982 69879489577816746) (.w4 68893060142535298 62981436978956946 106336967168951606 64812424594917970)) (.seq (.w4 196506641509721702 66785077457389318 297732516893762090 64811535470627882) (.seq (.w4 162344006470935622 167271592364149746 68893060029285654 46233680208792114) (.w4 320953270314666510 86608466 0 0))))))))
def a25 : List (Nat × Nat) := [(350,14758480736989427671179),(1359,18300318678129250476189),(558,9335137979319893336203),(334,6510190656),(1513,675200307130499151291821421241701751062574),(1277,5642755530875513324346255088170838470134022221),(2433,72845418453118869551849610),(1438,7637821309968481517598),(189,314474552268003771413204033542),(1177,2596462893241433322456066413551630),(326,512565513355059371537873870912),(1488,9408924958914474533002),(447,596758130965326544418513477770),(660,345768760362183312596334168468128967270444)]
noncomputable def s26 := ReplayFast.carry4 6 s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s25,ReplayFast.get4 s25 0) p25).1 a25 = true := by
  simp only [s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : ReplayFast.Good4 f s25) : ReplayFast.Good4 f s26 := ReplayFast.splice4 h ok25

def p26 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.w4 345872928415484497 258186193296329299 345724988172077978 22730262103231387) (.seq (.w4 115618228523699746 223702536250395950 132926559938612122 107735296845489394) (.w4 192884694295710590 280704212768855970 133070132331618618 282672647767529282))) (.seq (.w4 156295803520093318 210193571353791514 46375908147006510 45812597424456994) (.seq (.w4 107598897535321362 244643385127937634 241725146752815718 25126424378678698) (.w4 9650274078203639 16114925860228030 300972047421603842 326727162493738626)))) (.seq (.seq (.w4 223564783906130958 166708655274398042 45670713060821946 104780479610685850) (.seq (.w4 109011039636097394 345732195050395478 182328656999253291 240038074999179414) (.w4 108865603508174850 107880651580712178 46522448226357722 156434501014192842))) (.seq (.w4 202454100474267586 109989544835222162 67486909371321646 83388372790478430) (.seq (.w4 102953533666034966 109010979600802778 223562937074259798 322967906607501658) (.w4 322926000376193549 46233680205125490 210196208628081570 320990374648677690))))) (.seq (.seq (.seq (.w4 73677499012946441 24703395728531962 162345797541757618 345724210768972346) (.seq (.w4 9787442451614279 156295803474348990 345723630906054486 133070119296075583) (.w4 246086917968691638 202457291633919806 156720988082213446 166708324726279302))) (.seq (.w4 100419098344654138 297451973936750882 167127900019038906 156715310163759762) (.seq (.w4 72981481385731682 108162487425370942 6966976246648250 40750875218346738) (.w4 129980276781160870 105626833186525534 165160465702655610 223564942814678778)))) (.seq (.seq (.w4 102952824997744986 210201233685547594 101967271782981926 46376028495480094) (.seq (.w4 166706838748864818 102004599409810174 77337665985126073 45812103359695698) (.w4 310827850794992926 69880932737813490 105628589734564494 102956892586841722))) (.seq (.seq (.w4 333586144873748310 46100635014994342 156432830216080014 47081459624254890) (.w4 166708655426308034 164739408528741010 320955959074296390 345724992593269094)) (.seq (.w4 90008352146623315 295901975911533198 118714453032509910 107596921649955094) (.w4 202455981763528642 156295803479204770 345729059744715394 156296035630353235)))))) (.seq (.seq (.seq (.seq (.w4 71396146671718138 299985214219814978 105348239955134654 301392954308762398) (.seq (.w4 77197538233358746 83248275262212090 161499036036826406 298583663538282802) (.w4 109709972592337538 314341962813347450 77339310843040402 223566587762247478))) (.seq (.w4 345731434861629786 23013936104514279 30614288603748258 182749331694494442) (.seq (.w4 278450518796214750 325738967944078386 162627139404637214 62700511791882982) (.w4 64959651670590794 123644938124986518 107601186678964662 199922706973132738)))) (.seq (.seq (.w4 156720988082213446 133068062118055046 166710377629420370 345727818600875322) (.seq (.w4 285207761029994035 297592711271224738 45812953793896926 48774840742380830) (.w4 105764521109817514 101968371228415538 267193405250149118 202455981763528642))) (.seq (.seq (.w4 320955959074296390 166710377629421926 112846832021603642 244111997594051861) (.w4 202454190644861778 118715904831983354 47081459624256902 312931370972154442)) (.seq (.w4 107598897547250542 48627398580571162 69879605482300322 9185693048837974) (.w4 231028535206019078 63831608653185714 82686175864886710 298443153442014486))))) (.seq (.seq (.seq (.w4 51306813980608858 102952301278732990 109009338872302642 105628589734954946) (.seq (.w4 165160465702655610 104782893484805882 118713555418154366 210201233636664710) (.w4 166708324726279154 15802811722827066 51728936354384838 280843064805754186))) (.seq (.w4 270994000302514646 104784164714253338 108580456256570750 242842538319616770) (.seq (.w4 210194881589742894 133068062037314546 166710377629422154 320955959066035514) (.w4 345732195215544678 107878525642778215 51722433850319466 108589527246771626)))) (.seq (.seq (.w4 164737291034893058 49470711382871342 267193405262072966 69877599780542674) (.seq (.w4 167271592454723414 134901922885998202 165201177690186658 129978520392371501) (.w4 240738983604978550 108588943297546046 47083104534075602 106331955024172666))) (.seq (.seq (.w4 166713349783624582 212981556236585970 46092925532179082 107604446398187422) (.w4 166704991819207002 106367397067695010 62735648906355737 244253533851291245)) (.seq (.w4 329540121149114518 210193571455639842 134903061054821006 106331233489986466) (.w4 5088506352258 0 0 0)))))))
def a26 : List (Nat × Nat) := [(1981,2596462903820235220359423417647135),(2280,7637821317118528430144),(1173,7637821336909737730112),(2456,71032029723669432495505425),(755,9408771828825998336064),(445,11034220153365564415421539209773198),(1184,737771055947243614309170840514229843787808)]
noncomputable def s27 := ReplayFast.carry4 6 s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s26,ReplayFast.get4 s26 0) p26).1 a26 = true := by
  simp only [s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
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
  let v : Nat := (if page < 45 then (if page < 22 then (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0x2808500ca01140128004ffc9ff13fd27f84fec9fd13f927f04fdc9fb13f527e84fcc9f913f127e04fbc9f713ed27d84fac9f513e927d04f9c9f313e527c84f8c9f113e127c042848250ff01abe2c705468a8414ee29905308a2f142022303eb07250e281c4835c05830ace159429f053a079c04cc0970018 else 0x2888510ca211441288050fca1f143d287850eca1d1439287050dca1b1435286850cca191431286050bca17142d285850aca1514292850509ca1314252848508ca1114212840507ca0f141d2838506ca0d14192830505ca0b14152828504ca0914112820503ca07140d2818502ca0514092810501ca031405) else (if page < 3 then 0x2908520ca411481290051fca3f147d28f851eca3d147928f051dca3b147528e851cca39147128e051bca37146d28d851aca35146928d0519ca33146528c8518ca31146128c0517ca2f145d28b8516ca2d145928b0515ca2b145528a8514ca29145128a0513ca27144d2898512ca2514492890511ca231445 else (if page < 4 then 0x298a5310a6194c229825300a5f94be297a52f0a5d94ba297252e0a5b94b6296a52d0a5994b1296052bca5714ad295852aca5514a92950529ca5314a52948528ca5114a12940527ca4f149d2938526ca4d14992930525ca4b14952928524ca4914912920523ca47148d2918522ca4514892910521ca431485 else 0x2a0c5414a8215032a045404a8014ff29fa53f0a7d94fa29f253e0a7b94f629ea53d0a7994f229e253c0a7794ee29da53b0a7594ea29d253a0a7394e629ca5390a7194e229c25380a6f94de29ba5370a6d94da29b25360a6b94d629aa5350a6994d229a25340a6794ce299a5330a6594ca29925320a6394c6))) else (if page < 8 then (if page < 6 then 0x2a94551caa315452a865508aa095402a7e54f8a9e953c2a7654e8a9c95382a6e54d8a9a95332a6454c4a98152f2a5c54b4a96152b2a5454a4a9415272a4c5494a9215232a445484a90151f2a3c5474a8e151b2a345464a8c15172a2c5454a8a15132a245444a88150f2a1c5434a86150b2a145424a841507 else (if page < 7 then 0x2b18562cac515892b10561cac315852b08560cac115812b0055fcabf157d2af855ecabd15792af055dcabb15752ae855c4ab8156f2adc55b4ab6156b2ad455a4ab415672acc5594ab215632ac45584ab0155f2abc5574aae155b2ab45564aac15572aac5554aaa15532aa45544aa8154f2a9c5534aa6154b else 0x2b9c5734ae615cb2b945724ae415c72b8c5714ae215c32b845704ae015be2b7a56f0add95ba2b7256e0adb95b62b6a56d0ad995b22b6256c0ad795ae2b5a56b0ad595aa2b50569cad315a52b48568cad115a12b40567cacf159d2b38566cacd15992b30565cacb15952b28564cac915912b20563cac7158d)) else (if page < 9 then 0x2c1c5834b06160b2c145824b0416072c0c5814b0216032c045804b0015ff2bfc57f4afe15fb2bf457e4afc15f72bec57d4afa15f32be457c4af815ef2bdc57b4af615eb2bd457a4af415e72bcc5794af215e32bc45784af015df2bbc5774aee15db2bb45764aec15d72bac5754aea15d32ba45744ae815cf else (if page < 10 then 0x2c9c5934b26164b2c945924b2416472c8c5914b2216432c845904b20163f2c7c58f4b1e163b2c7458e4b1c16372c6c58d4b1a16332c6458c4b18162f2c5c58b4b16162b2c5458a4b1416272c4c5894b1216232c445884b10161f2c3c5874b0e161b2c345864b0c16172c2c5854b0a16132c245844b08160f else 0x2d205a3cb47168d2d185a2cb4516882d0e5a18b4296842d065a08b4096802cfe59f8b3e967c2cf659e8b3c96782cee59d8b3a96732ce459c4b38166f2cdc59b4b36166b2cd459a4b3416672ccc5994b3216632cc45984b30165f2cbc5974b2e165b2cb45964b2c16572cac5954b2a16532ca45944b28164f)))) else (if page < 16 then (if page < 13 then (if page < 12 then 0x2da05b3cb6716cd2d985b2cb6516c92d905b1cb6316c52d885b0cb6116c12d805afcb5f16bd2d785aecb5d16b92d705adcb5b16b52d685accb5916b12d605abcb5716ad2d585aacb5516a92d505a9cb5316a52d485a8cb5116a12d405a7cb4f169d2d385a6cb4d16992d305a5cb4b16952d285a4cb491691 else 0x2e285c4cb8917112e205c3cb86970c2e165c28b8497082e0e5c18b8297042e065c08b8097002dfe5bf8b7e96fc2df65be8b7c96f82dee5bd8b7a96f42de65bc8b7896ef2ddc5bb4b7596ea2dd25ba0b7396e62dca5b90b7196e22dc25b80b6f96de2dba5b70b6d96da2db25b60b6b96d62daa5b50b6996d1) else (if page < 14 then 0x2eb25d60bab17552ea65d48ba897502e9e5d38ba6974c2e965d28ba497482e8e5d18ba297442e865d08ba097402e7e5cf8b9e173b2e745ce0b9b97362e6a5cd0b9997322e605cbcb97172d2e585cacb9517292e505c9cb9317252e485c8cb9117212e405c7cb8f171d2e385c6cb8d17192e305c5cb8b1715 else (if page < 15 then 0x2f325e60bcb97962f2a5e50bc997922f225e40bc7978e2f1a5e30bc5978a2f125e20bc397862f0a5e10bc197822f025e00bbf977e2efa5df0bbd977a2ef25de0bbb97762eea5dd0bb997722ee25dc0bb7976e2eda5db0bb5976a2ed25da0bb397662eca5d90bb197622ec25d80baf975e2eba5d70bad975a else 0x2fba5f70bed97da2fb25f60beb97d62faa5f50be997d22fa25f40be797ce2f9a5f30be597ca2f925f20be397c62f8a5f10be197c22f825f00bdf97bd2f785eecbdd17b92f705edcbdb17b52f685eccbd917b12f605ebcbd717ad2f585eacbd517a92f4e5e98bd297a42f465e88bd0979e2f3a5e70bcd979a))) else (if page < 19 then (if page < 17 then 0x3040607cc0f181d3038606cc0d18193030605cc0b18153028604cc0918113020603cc07180d30166028c049808300e6018c02980330046004c0017ff2ffc5ff4bfe17fb2ff45fe4bfc17f72fec5fd4bfa17f32fe45fc4bf817ef2fdc5fb4bf617eb2fd45fa4bf417e72fcc5f94bf197e22fc25f80bef97de else (if page < 18 then 0x30ca6190c31986130c0617cc2f185d30b8616cc2d185930b0615cc2b185530a66148c289850309e6138c26984c30966128c249848308e6118c22984430866108c209840307e60f8c1e983c307460e4c1c1837306c60d4c1a1833306460c4c17982e305a60b0c15982a305260a0c1398253048608cc111821 else 0x314e6298c5298a431466288c5098a0313e6278c4e989c31366268c4c9898312e6258c4a989431266248c489890311e6238c46988c31166228c449888310e6218c42988431066208c40988030fe61f8c3e987c30f661e8c3c987830ee61d8c3a987430e661c4c38186f30dc61b4c36186b30d461a4c341867)) else (if page < 20 then 0x31d463a4c7418e731cc6394c7218e331c46384c7018df31bc6374c6e18db31b46364c6c18d731ac6354c6a18d331a46344c6818ce319a6330c6598ca31926320c6398c6318a6310c6198c2318062fcc5e98bc317662e8c5c98b8316e62d8c5a98b4316662c8c5898b0315e62b8c5698ac315662a8c5498a8 else (if page < 21 then 0x325a64b0c95992a325264a0c939926324a6490c91992232426480c8f991e323a6470c8d991a32326460c8b9916322a6450c89991232226440c86990c32166428c849908320e6418c82190332046404c8018ff31fc63f4c7e18fb31f463e4c7c18f731ec63d4c7a18f331e463c4c7818ef31dc63b4c7618eb else 0x32e065b8cb6996c32d665a8cb4996832ce6598cb2996432c66588cb0996032be6578cae995c32b66568cac995832ae6558caa995432a66548ca8194f329c6530ca5994a32926520ca39946328a6510ca1994232826500c9f993e327a64f0c9d993a327264e0c9b9936326a64d0c999932326264c0c97992e))))) else (if page < 33 then (if page < 27 then (if page < 24 then (if page < 23 then 0x336266c0cd799ae335a66b0cd599aa335266a0cd399a6334a6690cd199a233426680ccf999e333a6670ccd999a33326660ccb9996332a6650cc9999233226640cc7998e331a6630cc519893310661ccc319853308660ccc11981330065fccbf197d32f865eccbd197932f065dccbb197532e865cccb91971 else 0x33e467c4cf819ef33dc67b4cf619eb33d467a4cf419e733cc6794cf219e333c46784cf019df33bc6774cee19db33b46764cec19d733ac6754cea19d333a46744ce819cf339c6734ce619cb33946724ce419c7338c6714ce219c233826700cdf99be337a66f0cdd99ba337266e0cdb99b6336a66d0cd999b2) else (if page < 25 then 0x346a68d0d199a32346268c0d179a2e345868acd151a293450689cd131a253448688cd111a213440687cd0f1a1d3438686cd0d1a193430685cd0b1a153428684cd091a113420683cd071a0d3418682cd051a093410681cd031a053408680cd011a01340067fccff19fd33f867eccfc99f833ee67d4cfa19f3 else (if page < 26 then 0x34f069dcd3b1a7534e869ccd391a7034de69b8d369a6c34d669a8d349a6834ce6998d321a6334c46984d301a5f34bc6974d2e1a5b34b46964d2c1a5734ac6954d2a1a5334a46940d279a4e349a6930d259a4a34926920d239a46348a6910d219a4234826900d1f9a3e347a68f0d1d9a3a347268e0d1b9a36 else 0x35766ae8d5c9ab7356c6ad4d5a1ab335646ac4d581aaf355c6ab4d561aab35546aa4d541aa7354c6a94d521aa335446a84d501a9f353c6a70d4d9a9a35326a60d4b9a96352a6a4cd491a9135206a3cd471a8d35186a2cd451a8935106a1cd431a8535086a0cd411a81350069fcd3f1a7d34f869ecd3d1a79))) else (if page < 30 then (if page < 28 then 0x35f66be8d7c9af835ee6bd8d7a9af435e66bc8d789af035de6bb8d769aec35d66ba8d749ae835ce6b98d729ae435c66b88d709ae035be6b78d6e9adc35b66b68d6c9ad835ae6b58d6a9ad435a66b48d689ad0359e6b38d669acc35966b28d649ac8358e6b18d629ac435866b08d609ac0357e6af8d5e9abc else (if page < 29 then 0x36766ce8d9c9b38366e6cd8d9a9b3436666cc8d989b30365e6cb8d969b2c36566ca8d949b28364e6c98d929b2436466c88d909b20363e6c78d8e9b1c36366c68d8c9b18362e6c58d8a9b1436266c48d889b10361e6c38d869b0c36166c28d849b08360e6c18d829b0436066c08d809b0035fe6bf8d7e9afc else 0x36f66de8dbc9b7836ee6dd8dba9b7436e66dc8db89b7036de6db8db69b6c36d66da8db49b6836ce6d98db29b6436c66d88db09b6036be6d78dae9b5c36b66d68dac9b5836ae6d58daa9b5436a66d48da89b50369e6d38da69b4c36966d28da49b48368e6d18da29b4436866d08da09b40367e6cf8d9e9b3c)) else (if page < 31 then 0x377c6ef4dde1bbb37746ee4ddc1bb7376c6ed4dda1bb337646ec4dd81baf375c6eb4dd61baa37526ea0dd39ba637486e8cdd11ba137406e7cdce9b9c37366e68dcc9b98372e6e58dca9b9437266e48dc89b90371e6e38dc69b8c37166e28dc49b88370e6e18dc29b8437066e08dc09b8036fe6df8dbe9b7c else (if page < 32 then 0x38006ffcdff1bfd37f86fecdfd1bf937f06fdcdfb1bf537e86fccdf91bf137e06fbcdf71bed37d86facdf51be937d06f9cdf31be537c86f8cdf09be037be6f78dee9bdc37b66f68dec9bd837ae6f58dea9bd437a66f48de89bd0379e6f38de69bcc37966f28de41bc7378c6f14de21bc337846f04de01bbf else 0x38847104e201c3f387c70f4e1e1c3b387470e4e1c1c37386c70d4e1a1c33386470c4e181c2f385c70b4e161c2b385470a4e141c27384c7094e121c2338447084e101c1d3838706ce0d1c193830705ce0b1c153828704ce091c113820703ce071c0d3818702ce051c093810701ce031c053808700ce011c01)))) else (if page < 39 then (if page < 36 then (if page < 34 then 0x39067208e409c8038fe71f8e3e9c7c38f671e8e3c9c7838ee71d8e3a9c7438e671c8e389c7038de71b8e369c6c38d671a8e349c6838ce7198e329c6438c67188e309c6038be7178e2e9c5b38b47164e2c1c5738ac7154e2a1c5338a47144e281c4f389c7134e261c4b38947124e241c47388c7114e221c43 else (if page < 35 then 0x398a7310e619cc239827300e5f9cbe397a72f0e5d9cba397272e0e5b9cb6396a72d0e599cb2396272c0e579cae395a72b0e559caa395272a0e539ca53948728ce511ca13940727ce4f1c9d3938726ce4d1c993930725ce4b1c953928724ce491c9139207238e469c8c39167228e449c88390e7218e429c84 else 0x3a0e7418e829d043a067408e809d0039fe73f8e7e9cfc39f673e8e7c9cf839ee73d8e7a9cf439e673c8e789cf039de73b8e769cec39d673a8e749ce839ce7398e729ce439c67388e709ce039be7378e6e9cdb39b47364e6c1cd739ac7354e6a1cd339a47344e681cce399a7330e659cca39927320e639cc6)) else (if page < 37 then 0x3a927520ea39d453a88750cea11d413a8074fce9f1d3d3a7874ece9d1d393a7074dce9b1d353a6874cce991d313a6074bce971d2d3a5874ace951d293a50749ce931d253a48748ce911d213a40747ce8f1d1d3a38746ce8d1d193a30745ce8b1d153a28744ce891d103a1e7438e869d0c3a167428e849d08 else (if page < 38 then 0x3b167628ec49d883b0e7618ec29d843b067608ec09d803afe75f8ebe9d7c3af675e8ebc9d783aee75d8eba9d743ae675c8eb89d703ade75b8eb69d6c3ad675a8eb49d683ace7598eb29d643ac67588eb09d603abe7578eae9d5c3ab67560eab9d563aaa7550ea99d523aa27540ea79d4e3a9a7530ea59d4a else 0x3b9c7734ee61dca3b927720ee39dc63b8a7710ee19dc23b827700edf9dbe3b7a76f0edd9dba3b7276e0edb9db63b6a76d0ed99db23b6276c0ed71dad3b5876aced51da93b50769ced31da53b467688ed09da03b3e7678ece9d9c3b367668ecc9d983b2e7658eca9d943b267648ec89d903b1e7638ec69d8c))) else (if page < 42 then (if page < 40 then 0x3c1e7838f069e0c3c167828f049e083c0e7818f029e043c067808f009e003bfe77f8efe9dfc3bf677e8efc9df83bee77d8efa9df43be677c8ef89df03bde77b8ef69dec3bd677a8ef49de83bce7798ef21de33bc47784ef01ddf3bbc7774eee1ddb3bb47764eec1dd73bac7754eea1dd33ba47744ee81dcf else (if page < 41 then 0x3ca27940f279e4e3c9a7930f259e4a3c927920f231e453c88790cf211e413c8078fcf1f1e3d3c7878ecf1d1e393c7078dcf1b1e353c6878ccf191e313c6078bcf171e2d3c5878acf151e293c50789cf131e253c48788cf111e213c40787cf0f1e1d3c38786cf0d1e193c30785cf0b1e153c28784cf091e10 else 0x3d287a4cf491e913d1e7a38f469e8c3d167a28f449e883d0e7a18f429e843d067a08f409e803cfe79f4f3e1e7b3cf479e4f3c1e773cec79d4f3a1e733ce479c4f381e6f3cdc79b4f361e6b3cd479a4f341e673ccc7994f321e633cc47984f301e5f3cbc7974f2e1e5b3cb47964f2b9e563caa7950f299e52)) else (if page < 43 then 0x3dc07b7cf6f1edd3db87b6cf6d1ed93db07b5cf6b1ed53da87b4cf691ed13da07b3cf671ecd3d987b2cf651ec93d907b1cf631ec53d887b0cf611ec13d807afcf5f1ebd3d787aecf5d1eb93d6e7ad8f5a9eb43d667ac8f581eaf3d5a7aacf551ea83d4e7a94f521ea33d447a84f4f9e9e3d3a7a70f4d9e9a else (if page < 44 then 0x3e407c7cf8f1f1d3e387c6cf8d1f193e307c5cf8b1f153e287c4cf891f113e207c3cf871f0d3e187c2cf851f093e107c1cf831f053e087c0cf811f013e007bfcf7f1efd3df87becf7d1ef93df07bdcf7b1ef53de87bccf791ef13de07bbcf771eed3dd87bacf751ee93dd07b9cf731ee53dc87b8cf711ee1 else 0x3ec27d80faf9f5e3eba7d70fad9f5a3eb07d5cfab1f553ea87d4cfa91f513ea07d3cfa71f4d3e987d2cfa51f493e907d1cfa31f453e887d0cfa11f413e807cfcf9f1f3d3e787cecf9d1f393e707cdcf9b1f353e687cccf991f313e607cbcf971f2d3e587cacf951f293e507c9cf931f253e487c8cf911f21)))))) else (if page < 67 then (if page < 56 then (if page < 50 then (if page < 47 then (if page < 46 then 0x3f487e8cfd11fa13f407e7cfcf1f9d3f387e6cfcd1f993f307e5cfcb1f953f287e4cfc91f913f207e3cfc71f8d3f187e2cfc51f893f107e1cfc31f853f087e0cfc11f813f007dfcfbf1f7d3ef87decfbd1f773eec7dd4fba1f733ee47dc4fb81f6f3edc7db4fb61f6b3ed47da4fb41f673ecc7d90fb19f62 else 0x3fd07f9cff31fe43fc67f88fef9fde3fba7f70fed9fda3fb27f60feb9fd53fa87f4cfe91fd13fa07f3cfe71fcd3f987f2cfe51fc93f907f1cfe31fc53f887f0cfe11fc13f807efcfdf1fbd3f787eecfdd1fb93f707edcfdb1fb53f687eccfd91fb13f607ebcfd71fad3f587eacfd51fa93f507e9cfd31fa5) else (if page < 48 then 0x405880ad01520294050809d01320254048808d01120214040807d00f201d4038806500c2017402c8051009a01240228041007a00e401a8031005a00a40128021003a006400a8011001a00240028000fff9ffe3ffa7ff0ffd9ffa3ff27fe0ffb9ff63fea7fd0ff99ff23fe27fc0ff79fee3fda7fb0ff51fe9 else (if page < 49 then 0x40de81b9036206b40d481a5034206740cc8195032206340c48185030205f40bc817502e205b40b4816502c205740ac815502a205340a48145028204f409c8135026204b409481250242047408c8115022204340848105020203f407c80f101da03a407280dd01b2035406880cd0192031406080bd017202d else 0x415e82b9056a0ac415682a9054a0a8414e8299052a0a441468289050a0a0413e827904ea09c4136826904ca098412e825904aa09441268249048a090411e8239046a08c41168229044a088410e8219042a08441068209040a08040fe81f903ea07c40f681e903ca07840ee81d903aa07440e681c9038a070))) else (if page < 53 then (if page < 51 then 0x41e083bd07720ed41d883ad07520e941d0839d07320e541c8838d07120e041be837906ea0dc41b6836906ca0d841ae835906aa0d441a68349068a0d0419e8339066a0cc41968329064a0c8418e8319062a0c441868309060a0c0417e82f905ea0bc417682e905ca0b8416e82d905aa0b4416682c9058a0b0 else (if page < 52 then 0x426284c1097a12e425a84b1095a12a425284a1093a126424a8491091a1224242848108fa11e423a847108da11a4232846108ba116422a8451089a11242228441087a10e421a8431085a10a42128421083a106420a840d0812101420083fd07f20fd41f883ed07d20f941f083dd07b20f541e883cd07920f1 else 0x42e285c10b7a16e42da85b10b5a16a42d285a10b3a16642ca85910b1a16242c285810afa15e42ba85710ada15a42b285610aba15642aa85510a9a15242a285410a7a14e429a85310a5a14a429285210a3a146428a85110a1a1424282850109fa13e427a84f109da13a427284e109ba136426a84d1099a132)) else (if page < 54 then 0x436486c50d821af435c86b50d621ab435486a50d421a6434a86910d1a1a2434286810cfa19e433a86710cda19a433286610cba196432a86510c9a192432286410c7a18e431a86310c5a18a431286210c3a186430a86110c1a182430286010bfa17e42fa85f10bda17a42f285e10bba17642ea85d10b9a172 else (if page < 55 then 0x43e687c90f8a1f043de87b90f6a1ec43d687a90f4a1e843ce87990f2a1e443c687890f0a1e043be87790eea1dc43b687690eca1d843ae87590eaa1d443a687490e8a1d0439e87390e6a1cc439687290e4a1c8438e87190e2a1c4438687090e0a1c0437e86f90dea1bc437686e90dc21b7436c86d50da21b3 else 0x446888cd1192231446088bd117222d445888ad11522294450889d11322254448888d11122214440887d10f221d4438886d10d22194430885d10b22154428884d10922114420883d107220d4418882d10522094410881d10322054408880d1012201440087fd0ff21fd43f887e90fca1f843ee87d90faa1f4)))) else (if page < 61 then (if page < 58 then (if page < 57 then 0x45028a0113fa27e44fa89f113da27a44f289d913aa27444e289bd136a26c44d689a9133a26544c8898d131226144c0897d12f225d44b8896d12d225944b0895d12b225544a88945128224f449c8935126224b449489251242247448c8915122224344848905120223f447a88f111da23a447288e111b2235 else 0x458c8b1516222c345848b0516022bf457c8af515e22bb45748ae515ba2b6456a8ad1159a2b245628ac1157a2ae455a8ab1155a2aa45528aa1153a2a545488a89150a2a0453e8a7914ea29c45368a6914ca298452c8a5514a229345248a41147a28e451a8a31145a28a45128a21143a286450a8a11141a282) else (if page < 59 then 0x46148c251842307460c8c15182230346048c0518022ff45fc8bf517e22fb45f48be517c22f745ec8bd517a22f345e48bc517822ef45dc8bb517622eb45d48ba517422e745cc8b9517222e345c48b8517022df45bc8b7116da2da45b08b5d16b22d545a88b4d16922d145a08b39166a2cc45968b2916422c7 else (if page < 60 then 0x46968d291a4a348468e8d191a2a34446868d091a0a340467e8cf919ea33c46768ce919ca338466e8cd919aa33446668cc9198a32f465c8cb5196232b46548ca51942327464c8c95192232346448c85190231f463c8c7518e231b46348c6518c2317462c8c5518a231346248c45188230f461c8c35186230b else 0x471a8e311c5a38a47128e211c3a386470a8e111c1a38247028e011bfa37e46fa8df11bda37a46f28de11bba37646ea8dd11b9a37246e28dc11b7a36e46da8db11b5a36a46d08d9d1b3236546c88d8d1b0a36046be8d791aea35c46b68d691aca35846ae8d591aaa35446a68d491a8a350469e8d391a6a34c))) else (if page < 64 then (if page < 62 then 0x47a08f3d1e723cd47988f2d1e523c9478c8f151e223c347848f051dfa3be477a8ef11dda3ba47728ee11dba3b6476a8ed11d9a3b247628ec11d7a3ae475a8eb11d5a3aa47528ea11d3a3a6474a8e911d1a3a247428e811cfa39e473a8e711cda39a47328e611cba396472a8e511c9a39247228e411c7a38e else (if page < 63 then 0x48249045208240f481c9035206240b481490252042407480c901520224034804900520023ff47fc8ff51fe23fb47f48fe51fc23f747ec8fd51fa23f347e48fc51f823ef47dc8fb51f623eb47d48fa51f423e747cc8f951f223e347c48f851f023df47bc8f751ee23db47b48f611eba3d647aa8f4d1e923d1 else 0x48a49145228244f489c9135226244b489491252242447488c9115222244348849105220243f487c90f521e243b487490e521c2437486c90d521a2433486490c5218242f485c90b5216242b485490a52142427484c9095212242348449085210241f483c907520e241b4834906520c2417482c905520a2413)) else (if page < 65 then 0x49249245248248f491c9235246248b491492252442487490c9215242248349049205240247f48fc91f523e247b48f491e523c247748ec91d523a247348e491c5238246f48dc91b5236246b48d491a5234246748cc9195232246348c49185230245f48bc917522e245b48b4916522c245748ac915522a2453 else (if page < 66 then 0x49aa9351269a4d249a29341267a4ce499a9331265a4ca49929321263a4c6498a9311261a4c24982930125fa4be497a92f125da4ba497292dd25b24b5496892cd25924b1496092bd25724ad495892ad25524a949509299252a4a349449285250249f493c927524e249b4934926524c2497492c925524a2493 else 0x4a2a9451289a5124a229441287a50e4a1a9431285a50a4a129421283a5064a0a9411281a5024a02940127fa4fe49fa93f127da4fa49f293e127ba4f649ea93d1279a4f249e293c1277a4ee49da93b1275a4ea49d293a1273a4e649ca9391271a4e249c2938126fa4de49ba937126da4da49b2936126ba4d6))))) else (if page < 78 then (if page < 72 then (if page < 69 then (if page < 68 then 0x4aac95552aa25534aa495452a8254f4a9c95352a6254b4a9495252a425474a8c95152a225434a8495052a0253f4a7c94f529e253b4a7494e529c25374a6c94d1299a5324a6294c1297a52e4a5a94b1295a52a4a5294a1293a5264a4a9491291a5224a42948128fa51e4a3a947128da51a4a32946128ba516 else 0x4b2c96552ca25934b2496452c8258f4b1c96352c6258b4b1496252c425874b0c96152c225834b0496052c0257f4afc95f52be257b4af495e52bc25774aec95d52ba25734ae495c52b8256f4adc95b52b6256b4ad495a52b425674acc95952b225634ac495852b0255f4abc95752ae255b4ab495652ac2557) else (if page < 70 then 0x4bb0975d2eb25d54ba8974d2e925d14ba0973d2e725cd4b9897292e4a5c84b8c97152e225c34b8497052e025bf4b7c96f52de25bb4b7496e52dc25b74b6c96d52da25b34b6496c52d825af4b5c96b52d625ab4b5496a52d425a74b4c96952d225a34b4496852d0259f4b3c96752ce259b4b3496652cc2597 else (if page < 71 then 0x4c32986130ba6164c2a9851309a6124c229841307a60e4c1a982d30526094c10981d30326054c08980d30126014c0097fd2ff25fd4bf897ed2fd25f94bf097dd2fb25f54be897cd2f925f14be097bd2f725ed4bd897ad2f525e94bd0979d2f325e54bc8978d2f125e14bc0977d2ef25dd4bb8976d2ed25d9 else 0x4cb4996532c26574cac995532a26534ca49945328264f4c9c9935326264b4c94992532426474c8c991532226434c849905320263f4c7c98f531e263b4c7498e131ba6364c6a98d1319a6324c6298c1317a62e4c5a98b1315a62a4c5298a1313a6264c4a9891311a6224c42988130fa61e4c3a987130da61a))) else (if page < 75 then (if page < 73 then 0x4d3e9a7934ea69c4d369a6934ca6984d2e9a5934aa6944d269a49348a6904d1c9a35346268b4d149a2534426874d0c9a1534226834d049a0133fa67e4cf899ed33d26794cf099dd33b26754ce899c9338a66f4cdc99b5336266b4cd499a533426674ccc999533226634cc49985330265f4cbc997532e265b else (if page < 74 then 0x4dbe9b7936ea6dc4db69b6936ca6d84dae9b5936aa6d44da69b49368a6d04d9e9b39366a6cc4d969b29364a6c84d8e9b19362a6c44d869b09360a6c04d7e9af935ea6bc4d769ae935ca6b84d6e9ad935aa6b44d669ac9358a6b04d5e9ab9356a6ac4d569aa9354a6a84d4e9a99352a6a44d469a89350a6a0 else 0x4e3e9c7938ea71c4e369c6938ca7184e2e9c5938aa7144e269c49388a7104e1e9c39386a70c4e169c29384a7084e0e9c19382a7044e069c09380a7004dfe9bf937ea6fc4df69be937ca6f84dee9bd937aa6f44de69bc9378a6f04dde9bb9376a6ec4dd69ba9374a6e84dce9b99372a6e44dc69b89370a6e0)) else (if page < 76 then 0x4ebe9d793aea75c4eb69d693aca7584eae9d593aaa7544ea69d493a8a7504e9e9d393a6a74c4e969d293a4a7484e8e9d193a2a7444e869d093a0a7404e7e9cf939ea73c4e769ce939ca7384e6e9cd939aa7344e669cc9398a7304e5e9cb9396a72c4e569ca9394a7284e4e9c99392a7244e469c89390a720 else (if page < 77 then 0x4f409e7d3cf279d4f389e6d3cca7984f2e9e593caa7944f269e493c8a7904f1e9e393c6a78c4f169e293c4a7884f0e9e193c2a7844f069e093c0a7804efe9df93bea77c4ef69de93bca7784eee9dd93baa7744ee69dc93b8a7704ede9db93b6a76c4ed69da93b4a7684ece9d993b2a7644ec69d893b0a760 else 0x4fc29f813efa7de4fba9f713eda7da4fb29f613eba7d64faa9f513e9a7d24fa29f413e7a7ce4f9a9f313e5a7ca4f929f213e3a7c64f8a9f113e1a7c24f829f013dfa7be4f7a9ef13dda7ba4f729ee13dba7b64f6a9ed13d9a7b24f629ec13d7a7ae4f5a9eb13d5a7aa4f529ea13d3a7a64f4a9e913d127a1)))) else (if page < 84 then (if page < 81 then (if page < 79 then 0x5042a08140fa81e503aa07140da81a5032a06140ba816502aa051409a8125022a041407a80e501aa031405a80a5012a021403a806500aa011401a8025002a0013ffa7fe4ffa9ff13fda7fa4ff29fe13fba7f64fea9fd13f9a7f24fe29fc13f7a7ee4fda9fb13f5a7ea4fd29fa13f3a7e64fca9f913f1a7e2 else (if page < 80 then 0x50c4a185430285f50bca17542e285b50b4a16542c285750aca15542a285350a4a145428284f509ca135426284b5094a1254242847508ca11542228435084a105420283e507aa0f141da83a5072a0e141ba836506aa0d1419a8325062a0c1417a82e505aa0b1415a82a5052a0a1413a826504aa091411a822 else 0x5144a285450289f513ca27544e289b5134a26544c2897512ca25544a28935124a245448288f511ca235446288b5114a2254442887510ca21544228835104a205440287f50fca1f543e287b50f4a1e543c287750eca1d543a287350e4a1c5438286f50dca1b5436286b50d4a1a5434286750cca1954322863)) else (if page < 82 then 0x51cca39547228e351c4a38547028df51bca37546e28da51b2a36146ba8d651aaa349468a8d0519ea339466a8cc5196a329464a8c8518ca31546228c35184a30546028bf517ca2f545e28bb5174a2e545c28b7516ca2d545a28b35164a2c545828af515ca2b545628ab5154a2a545428a7514ca29545228a3 else (if page < 83 then 0x525ca4b5496292b5254a4a54942927524ca491491a9225242a47d48f291d5238a46d48d2918522ea45948aa9145226a449488a910521ca435486290b5214a42548429055208a40d48129015200a3fd47f28fd51f8a3e947c28f751eca3d547a28f351e4a3c547828ef51dca3b547628eb51d4a3a547428e7 else 0x52eea5d94baa97452e6a5c94b8a97052dea5b94b6a96c52d6a5a94b4a96852cea5994b2a96452c6a5894b0a96052bea5794aea95c52b6a5694aca95852aea5594aaa95452a6a5494a8a950529ea5394a6a94c5296a5294a4a9445286a50949fa93b5274a4e549c2937526ca4d549a29335264a4c5498292f))) else (if page < 87 then (if page < 85 then 0x538ea7194e2a9c45386a7094e0a9c0537ea6f94dea9ba5372a6e14dba9b6536aa6d14d9a9b25362a6c14d7a9ae535aa6b14d5a9aa5352a6a14d3a9a55348a68d4d0a9a0533aa6714cda999532ea6594caa9945326a6494c8a990531ea6394c6a98c5316a6294c4a987530aa60d4c0297f52faa5f14bda979 else (if page < 86 then 0x5416a829504aa08540ea819502aa045406a809500aa0053fea7f94fea9fb53f4a7e54fc29f753eca7d54f9a9f253e2a7bd4f729ed53d8a7ad4f529e953d0a79d4f329e553c8a78d4f129e153c0a77d4ef29dd53b8a76d4ed29d953b0a75d4eb29d553a8a7494e8a9d0539ea7394e6a9cc5396a7294e4a9c8 else 0x54b0a95d52b2a5554a8a94d5292a5154a0a93d5272a4d5498a92d5252a495490a91d5232a455486a9095202a3e5478a8e951caa37546ca8d5518aa2f545ca8b55162a2b5454a8a55142a27544ca8955122a235444a8855102a1f543ca87550e2a1b5434a86550c2a17542ca85550a2a125420a83d506aa0c)) else (if page < 88 then 0x5b54ca65a6430356814d169a4c2c80618ac379a0db2ab6780c631a0ead36695aca0d84534bd67d6cfd5a5b2fa956aac4d5a09310b68aaafd181cab485b4ac1996a7ab1758c2b4d1a672a895510aa1d5432a7e54f6a9e953c2a7654eaa9c1536aa6c54d4a9a55342a6754cca9955322a6354bea97152daa5a else (if page < 89 then 0x589cc5959e13001580ababd622ac5e685ecc15a58b28264eebf91865335f693ec75584831dd6408b041a4e31725b0eb5896a1b4516786c8919d02d8d64d8c7a17ad31fd5a46c4b562b2cc060eab29d8fab49062dcbf15a25b0916080b2d9908ac8c67ceaf395e8348c63e6bf45a35b0305f8ec0cd6283176 else 0x2f90595ab78da442f8567b0cab5657b0c05f12aeb584734715fdab0f968f303f)))))))
  (v >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := outDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet) i)
noncomputable def outRhs (i : Nat) : Nat :=
  let r := outRef i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r)
  else if r<10992 then prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet) (r-5054)) else get4 s27 (r-10992)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg1 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg2 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg3 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg4 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg5 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg6 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg7 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg8 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg9 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg10 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg11 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg12 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg13 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg14 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg15 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg16 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg17 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg18 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg19 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg20 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg21 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg22 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg23 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg24 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg25 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg26 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg27 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg28 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg29 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg30 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg31 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg32 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg33 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg34 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg35 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg36 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg37 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg38 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg39 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg40 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg41 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg42 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg43 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg44 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg45 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg46 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg47 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg48 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg49 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg50 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg51 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg52 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg53 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg54 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg55 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg56 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg57 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg58 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg59 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg60 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg61 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg62 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg63 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg65 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg66 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg67 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg68 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg69 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg70 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg71 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg72 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg73 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg74 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg75 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg76 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg77 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg78 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg79 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg80 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg81 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg82 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg83 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg84 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg85 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg86 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg87 : ∀ i : Fin 64, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg88 : ∀ i : Fin 64, wantedMask (5632+i.val)=outRhs (5632+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg89 : ∀ i : Fin 17, wantedMask (5696+i.val)=outRhs (5696+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outEq (i : Nat) (hi : i<5713) : wantedMask i=outRhs i := by
  by_cases he0_45 : i<2880
  · by_cases he0_22 : i<1408
    · by_cases he0_11 : i<704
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
        · by_cases he5_8 : i<512
          · by_cases he5_6 : i<384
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
          · by_cases he8_9 : i<576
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
      · by_cases he11_16 : i<1024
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
            · by_cases he14_15 : i<960
              · have h := outPg14 ⟨i-896,by omega⟩
                rw [show 896+(i-896)=i by omega] at h
                exact h
              · have h := outPg15 ⟨i-960,by omega⟩
                rw [show 960+(i-960)=i by omega] at h
                exact h
        · by_cases he16_19 : i<1216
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
          · by_cases he19_20 : i<1280
            · have h := outPg19 ⟨i-1216,by omega⟩
              rw [show 1216+(i-1216)=i by omega] at h
              exact h
            · by_cases he20_21 : i<1344
              · have h := outPg20 ⟨i-1280,by omega⟩
                rw [show 1280+(i-1280)=i by omega] at h
                exact h
              · have h := outPg21 ⟨i-1344,by omega⟩
                rw [show 1344+(i-1344)=i by omega] at h
                exact h
    · by_cases he22_33 : i<2112
      · by_cases he22_27 : i<1728
        · by_cases he22_24 : i<1536
          · by_cases he22_23 : i<1472
            · have h := outPg22 ⟨i-1408,by omega⟩
              rw [show 1408+(i-1408)=i by omega] at h
              exact h
            · have h := outPg23 ⟨i-1472,by omega⟩
              rw [show 1472+(i-1472)=i by omega] at h
              exact h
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
        · by_cases he27_30 : i<1920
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
      · by_cases he33_39 : i<2496
        · by_cases he33_36 : i<2304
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
        · by_cases he39_42 : i<2688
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
  · by_cases he45_67 : i<4288
    · by_cases he45_56 : i<3584
      · by_cases he45_50 : i<3200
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
        · by_cases he50_53 : i<3392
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
          · by_cases he53_54 : i<3456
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
      · by_cases he56_61 : i<3904
        · by_cases he56_58 : i<3712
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
    · by_cases he67_78 : i<4992
      · by_cases he67_72 : i<4608
        · by_cases he67_69 : i<4416
          · by_cases he67_68 : i<4352
            · have h := outPg67 ⟨i-4288,by omega⟩
              rw [show 4288+(i-4288)=i by omega] at h
              exact h
            · have h := outPg68 ⟨i-4352,by omega⟩
              rw [show 4352+(i-4352)=i by omega] at h
              exact h
          · by_cases he69_70 : i<4480
            · have h := outPg69 ⟨i-4416,by omega⟩
              rw [show 4416+(i-4416)=i by omega] at h
              exact h
            · by_cases he70_71 : i<4544
              · have h := outPg70 ⟨i-4480,by omega⟩
                rw [show 4480+(i-4480)=i by omega] at h
                exact h
              · have h := outPg71 ⟨i-4544,by omega⟩
                rw [show 4544+(i-4544)=i by omega] at h
                exact h
        · by_cases he72_75 : i<4800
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
      · by_cases he78_84 : i<5376
        · by_cases he78_81 : i<5184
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
          · by_cases he81_82 : i<5248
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
          · by_cases he87_88 : i<5632
            · have h := outPg87 ⟨i-5568,by omega⟩
              rw [show 5568+(i-5568)=i by omega] at h
              exact h
            · by_cases he88_89 : i<5696
              · have h := outPg88 ⟨i-5632,by omega⟩
                rw [show 5632+(i-5632)=i by omega] at h
                exact h
              · have h := outPg89 ⟨i-5696,by omega⟩
                rw [show 5696+(i-5696)=i by omega] at h
                exact h

end CollectiveLeaf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  unfold OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1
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
