import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
def prevDec (w : Nat) : Nat := (List.range 46).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
def refAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 21 then (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x498122043010b0428109042010104000ff03a80e603740dc03680d903600d703540d403480d1033c0ce032c0c803180c502f40b802c80ab029c0a502900a10268094024409001c006d01b00680194063018404b0128048011c04300fc03e00f003b00b0024006c01a00640180058014 else 0x7281c907201c707181c207041c006fc1be06f41b506c01a5068c1960654194064c192064418f063418c062c17d05f017b05b01640588161057815d055c150053814d053014b0514144050c142050414004fc13e04ec13a04e413804dc13504cc13204c413004bc12e04b412c04a8127) else (if page < 3 then 0xa602970a542940a3427009bc26e09b426b09a4268099c26609902630988261098025f096c25a0964258094c252094024e08f023908e022e08a4226089421f087021b0864218085c211083020b08141ff07f81fd07f01fb07cc1f207c41f007b01eb07a81e5078c1e007681d8074c1cb else (if page < 4 then 0xcc83310ca03270c943240c5c3160c503130c183050c0c3020c043000bf82fd0bf02f90b8c2e10b802db0b642d80b5c2d60b542d40b4c2d20b442d00b3c2ce0b342cc0b2c2ca0b242c80b1c2c60b142c40afc2ba0ad82b40acc2b10ac02ad0aac2aa0a9c2a40a882a10a8029f0a7829d else 0x105840c102c40a10203fb0fe83f90fe03f70fd83f50fc83f00fac3e30f883dc0f543ce0f2c3ca0f243c80f1c3c60ee43b80edc3b60ed03b30ec83b00eb83ad0eac3aa0e7039a0e643940e283890e203870e183750dc036e0db036b0d8c35f0d783520d443500d3c34e0d3433d0cd0333))) else (if page < 7 then (if page < 6 then 0x13884cc13244c813084c113004be12f44bb12e84b912e04b612d44b412cc4b212bc4ac129c4a01260497125849412384891220487120c47e11f447c11ec47a11e447811d847511d04721164458114c452113c44d113044b1128449112043b10e843910dc43410b442c10ac41f107041b else 0x1640585160c581160057f15f857c15e05761590561158055f157855d153854d151854014fc53e14f453c14ec53a14e453814dc52a14945231488520147c51d147051b146451714545131448510143c50e143050b14285091420506141450313b84ed13b04eb13a84e913a04e713904e3) else (if page < 8 then 0x196c65a1964658195865519506531948651193464c1928649192064318fc63218c463018bc62e18ac62a18a462718946191860615183860d17f85fb17e45f817dc5f617d45f417cc5f217ac5ea17a45e417745d717485d117345c817085bb16d05b316c85b116b45ac16a85a9168459f else (if page < 9 then 0x1d0c7401cfc73d1cf07341ca87291ca07271c8071f1c7871d1c7071b1c547141c4c7121c4470c1c2c7091c207071c086fc1b306c01afc6be1af46b41ac86b11ab06a71a986a41a7c69d1a706991a546921a446891a1068319d066f19b0668199c66519906631988661197c65e197465c else 0x1fe87f91fe07f71fcc7f21fc47f01fbc7ee1fb47ec1fac7e61f947e41f8c7e21f847df1f787db1f607d51f507d21f3c7ce1f307cb1f207c61f147c41f0c7bd1eec7ac1e587951e507921e447901e3c78e1e2c78a1e247881e1c7861e107821df87791dc076a1da07671d8c75f1d58755)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x24bc92e24ac92a247491a245c91623ec8fa23c48ed23b08e423888da22f08bb22b48ac22ac8a922a089a22648972254891224088c22288852210883220885f215c84a211884520d483420ac82a20a0827209882520908222084820207c81d2064815203080b201c80620088011ff47fb else 0x2848a11283ca0e2834a0c2828a092820a0627fc9f927b49e2277c9dd276c9d9275c9d527509cd26e89b926d89b526c09a0267099b2668998265c9962654994264c98f263898c25f097b25cc97225c497025bc96e25b496b259896525909632578954254094f253894d250093e24f4938) else (if page < 13 then 0x29f8a7c29eca7a29e4a7829d8a7429cca7229c4a7029bca6e29b4a6c29aca6929a0a672998a64298ca622984a60297ca5c296ca5a2964a582948a512940a4f2938a4a2918a45290ca422904a3d28f0a3b28e0a3628d4a3428cca3228c4a3028bca2e28b0a2b28a4a28289ca222884a1e else (if page < 14 then 0x36d8db136acda13594d64358cd60357cd5e3574d573548d4d351cd4234e0d1333d8cf533d0cf133c0cef33b8ce93390ce13364ccf32acca32c88b212c80b1d2c70b1b2c68b132c38b092c0cafd2bc4acc2b0cabb2a3ca8e2a34a8c2a2ca8a2a24a872a18a852a10a832a08a812a00a7f else 0x410903f40f903d40f103b40e1019406101740510124044ff63fd4ff43fc4ff03fbcfee3fa4fd03f3cfce3f2cfca3f24fc83f0cfa33e7cf9e3e74f9c3e58f903dc0f6f3db8f6b3da8f683d84f5b3d58f513be4ef83bd0ef33bc8ef13bb0ee73b8ceda3734dcc372cdc83718dc53700dbb))) else (if page < 18 then (if page < 16 then 0x51b146b517d45d51714595139448511d4465109441510143a50d143350c943150c142f50b942c50a942950a1424508141f507941c506d41a506141750594155051413504140f503940d502d40a502540150013ff4fe93f94fe13f64285058415d056413d04e413504a41250484111043 else (if page < 17 then 0x541d50453f94fb53e94f753d94f153ad4e653894db53614d653254c753154c253054c052fd4be52f14bb52e94b452cd4af52b54ac52ad4aa52a54a8529d4a652954a4528d4a2528149552514935249491524148f52294895221487521147a51e547851d947451cd47251c547051b946d else 0x581960558015fe57f55f457cd5ee57815df57255be56f55bb56dd5b356c95a956a15a45681599563d58d5621584560d581560157f55f957d55f157955d156c55ad56a55a55675599565558155f556d5585559551553554a551d53d54e153754d5529549d5245489521546d516544d50d)) else (if page < 19 then 0x5c4570d5c257085c157005bfd6f85bd16f35bbd6ea5b956e15b816d85b5d6d65b556d45b496d15b3d6cc5b096bc5ae56b85ad96b55ac16af5ab96ac5aa96a95a9d69e5a3d68d5a3168659ed67a59d567159ad65e596d651590d64058f963958dd63658d163358b562c5875619583960a else (if page < 20 then 0x5ff17f95f997e05f797dc5f6d7d95f497d05f3d7ce5f257c45ef17b85ed17a25e8179f5e7179a5e617975e5578e5e2d7895e1577b5de17755dd176f5db176b5d917615d7d75c5d697595d617575d597545d4d7515d3d7485d0173b5cd172d5ca57285c857205c7571a5c657165c51712 else 0x64d993564d193364c192f64b5924647991a646190f643590a640990063f18e363818df63558d3633d8cd632d8c963198c262ed8b962dd8b362c18a9629d8a6627d897624d88a61ed87961d587461c586d619d85a614984a6115841610183d60d583160c182f60a5822606d8136049800))))) else (if page < 31 then (if page < 26 then (if page < 23 then (if page < 22 then 0x69a1a666981a5f696da5a6965a576951a536939a4c691da3868c9a2c68a5a216875a19685da15684da126841a0e6835a0b6829a0768119fc67e99ec67ad9ea67a59e8679d9e067599cf67319c166f59a96671997662598265e996d65a9962657d95c656d95a65619576555954650d938 else 0x6ef5bbc6e7db966e41b896e15b7b6de9b796dbdb6b6d91b606d6db536d41b4d6d29b496d01b376cc5b306ca9b236c89b1d6c55b136c19b016bfdaf86bc9af06bbdaed6ba1ae56b89ad56b41ac76b09abe6af5abc6ae9ab96a89a9a6a65a986a45a876a01a7f69c1a6f69b9a6d69b1a69) else (if page < 24 then 0x7399ce17379cdc7365cd87355cd37341ccd7329cc47309cc072d5cb472c1caf72adca77299c987239c887219c857211c7971d5c7471a1c637181c5e7161c547121c477111c3f70f5c3870ddc3370b1c257085c087001bff6ff5bfa6fe5bf46f9dbe56f71bdb6f45bcf6f2dbc76f11bc2 else (if page < 25 then 0x7631d867605d7c75e1d7175bdd6d75b1d6b75a5d66757dd5b7569d597561d567555d537541d4e7535d4b7529d477519d457511d437509d417501d3f74e9d3874ddd3674cdd2b74a1d25748dd207475d1c7469d18745dd16744dd127445d0e7435d0b7425d077405cfe73f5cfb73bdce9 else 0x79a9e69799de667961e577949e517935e4378fde3e78ede3978c1e2d78a1e247889e207861e157851e13783de08781de0077dddf577d1df177b5de87795de47781ddf7769dd87759dd4774ddd27741dc87715dc076fddb776d9db576c5da8769dda07675d9b7665d967655d947645d8d))) else (if page < 28 then (if page < 27 then 0x7dd1f717dc1f697d95f617d7df5c7d6df587d55f517cf5f3a7cc9f317ca9f267c7df1c7c69f137c45f107c35f0c7c21f017bf1efb7be1ef77bd9ef57bcdef17ba9ee57b8ded07b19ec27b05eb67ad5eb37a9dea67a95ea47a89ea07a7de9d7a71e967a55e917a41e8f7a11e7b79d5e70 else 0x824a08a8226086821608481ce07281b60678196063817a05d816e059813a04d812a048811a04080fa02f8096023807601c806a019805e0128026006800dffa7fd5ff47fc1fef7fa9fe97f91fd27f45fb57ea1fa77e99fa57e91fa27e45f907e11f827e05f807dfdf7d7dedf7a7dddf75) else (if page < 29 then 0x870a1be86f61b986d21b286a61a8869e1a2868219d8626185860217385ae13484ca12f84ba12c84ae128849e1268486120847a11d846e114843e10c842e109841e10484020ff83e60f483ba0e8837a0d4834a0d1832e0ba82da0b482ce0b182c20af82b60aa829e0a6827609c8262095 else (if page < 30 then 0x8b3e2cc8b222c78b162c48b0e2c28b022b68ac62b08aba2ab8aa62a28a8229f8a7a29d8a7229a8a522938a4a28d89de26b89662568952250893e24e893224a8926247891a2458912243890223888de23688d223288be22987c21ef87ba1e0877a1d9875a1d587461cd87321cb87261c7 else 0x913e44290f642d90a24269096424907e41b906240c8f9a3dd8f5a3cc8f2a3c78f0a3be8eea3aa8e9639e8e6e39a8e523858dfe37e8dbe36e8d8a3608d7e35d8d723548d4a34e8d1233d8ce23378c9a3238c823128c2e3058c123038bfa2f88bde2f58bd22f38bc22e58b922dc8b462d0)))) else (if page < 36 then (if page < 33 then (if page < 32 then 0x963258b9622587961a585961258095fe57d95f257b95ea57695d657195c256f95ba563958a55e955a555954e550953a54c952e54694ea53894de53694ce52f947e51c946e50b94124f393ca4dd93724db936a4d8933a4cd93264c193024b392a64a1925e48f9236483920a47f91e245e else 0x9baa6e99b7a6da9b5e6d69b4a6cf9b3a6c39b0a6bd9aea6b89aaa6a79a9a6a59a926929a4268a99ea67599ca668999a65c991663598b26279886612984260f98365f797da5f197ba5ec97aa5e997a25e4978a5dd975a5d597325c997225c796d65b496ce5b196a25a79696591964258d) else (if page < 34 then 0xa256894a1f2864a18685ca08e820a07a81da06a813a03e80ea036809a012801a0027f89fda7f39fca7ef9f7a7dd9f667ca9f227ad9eae7a89e9e78f9e1e7869df67559d4a7509d3e74c9d2e7489d1a7419d0273d9cea7379cda7319c927159c227049c066f89bde6f59bce6f29bb66ec else (if page < 35 then 0xa6ea9b9a6ba9aba6aa9a9a69e9a6a6969a3a672993a64a98da626985a60a97aa5de972a5be96ba5a2967a59a964a58e962a58695fa57695ca56e95aa566958a556953a54a950a53a949a522946a516941a4f693ca4ee939a4c28fba3aa8d0a3068bda2da8b5a2d28b3a2ca8b0a26e89a else 0xad3eb41acfeb36ac46b0eac2ab09ac22b03ac06af4abc6aecaba6ae0ab5ead5ab52acdab2eabaaae2aa3aa4ea87aa06a7ca9eaa78a9baa66a92aa44a8e6a2fa8b6a2ba8a6a26a896a20a87ea1ca862a0da832a04a7f29f7a7d29eda7a69e7a77a9dda76e9daa74e9d2a7469caa7129bc))) else (if page < 39 then (if page < 37 then 0xb1bac6bb182c4fb12ec42b0f6c3ab0e6c26b092c1fb06ec1ab066c16b032c02b002bffafbebecafaebe6af8abe0af6ebdaaf52bd1af26bc7af0abbcaed6bb1aec2baeaeb6ba9aea2ba1ae52b92ae42b8cae2eb8aae26b87ae1ab84adfab7cade6b78adceb72adbeb6dadaab69ad9eb5c else (if page < 38 then 0xb4e6d38b4ded35b4d2d31b4c2d2eb4a2d23b47ad19b462d17b42ed0ab426d07b40ad01b3fecfeb3f6cfab3e6cf8b3c6cecb3aace8b39ece6b392ce3b386cdfb376cd7b2decb0b2b2ca2b27ec9db26ac99b24ac91b23ec8bb22ac89b222c87b21ac7eb1f6c7cb1e6c78b1dec75b1cac71 else 0xb85ae14b82ee0ab81ae03b80ae01b802dffb7f2dfbb7cadf0b7a2de7b79ade4b78ede2b782ddeb776ddab766dd8b75edd5b752dd3b742dceb732dc6b70adc1b6fadacb6aeda8b69eda1b67ad9db65ad93b646d8bb61ed80b5b6d67b56ed59b562d4cb51ad42b506d40b4fad3cb4eed3a)) else (if page < 40 then 0xba72e9aba66e98ba4ae91ba3ee8eba36e8bba26e88ba1ee86ba16e83ba0ae81ba02e7eb9f6e7cb9eae79b9e2e77b9dae75b9d2e73b9cae71b9c2e6eb9aee68b99ae65b986e5eb972e59b95ae54b94ae4eb92ee4ab922e46b90ae3fb8fae3db8f2e3bb8eae38b8dae2db8b2e27b89ae1c else (if page < 41 then 0xbcb2f2bbcaaf28bc9af25bc92f22bc7ef1ebc6ef1abc62f17bc4af0dbc2af06bbfeefbbbdeef6bbd6ef4bbcaeefbbbaeedbbb2eeabb96ee4bb8aee1bb82edebb72edbbb6aed9bb62ed7bb52ed3bb4aed1bb42ecebb36eccbb2eec8bb1eec4baf6eb9bae2eb7bacaeaeba9eea2ba82e9e else 0xbed6f6abd46f50bd3ef4ebd2af49bd22f47bd16f44bd0ef41bd02f3fbcfaf3dbcf2f3bbceaf38bcdef36bccaf30bcbef2d))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def rhs (i : Nat) : Nat :=
  let r := refAt i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r) else prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet) (r-5054))

noncomputable def seedValue (i : Nat) : Nat := rhs (if i<2652 then i else 0)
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
theorem inPg0 : ∀ i : Fin 64, refAt (0+i.val)<12214 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg1 : ∀ i : Fin 64, refAt (64+i.val)<12214 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg2 : ∀ i : Fin 64, refAt (128+i.val)<12214 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg3 : ∀ i : Fin 64, refAt (192+i.val)<12214 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg4 : ∀ i : Fin 64, refAt (256+i.val)<12214 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg5 : ∀ i : Fin 64, refAt (320+i.val)<12214 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg6 : ∀ i : Fin 64, refAt (384+i.val)<12214 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg7 : ∀ i : Fin 64, refAt (448+i.val)<12214 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg8 : ∀ i : Fin 64, refAt (512+i.val)<12214 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg9 : ∀ i : Fin 64, refAt (576+i.val)<12214 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg10 : ∀ i : Fin 64, refAt (640+i.val)<12214 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg11 : ∀ i : Fin 64, refAt (704+i.val)<12214 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg12 : ∀ i : Fin 64, refAt (768+i.val)<12214 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg13 : ∀ i : Fin 64, refAt (832+i.val)<12214 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg14 : ∀ i : Fin 64, refAt (896+i.val)<12214 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg15 : ∀ i : Fin 64, refAt (960+i.val)<12214 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg16 : ∀ i : Fin 64, refAt (1024+i.val)<12214 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg17 : ∀ i : Fin 64, refAt (1088+i.val)<12214 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg18 : ∀ i : Fin 64, refAt (1152+i.val)<12214 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg19 : ∀ i : Fin 64, refAt (1216+i.val)<12214 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg20 : ∀ i : Fin 64, refAt (1280+i.val)<12214 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg21 : ∀ i : Fin 64, refAt (1344+i.val)<12214 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg22 : ∀ i : Fin 64, refAt (1408+i.val)<12214 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg23 : ∀ i : Fin 64, refAt (1472+i.val)<12214 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg24 : ∀ i : Fin 64, refAt (1536+i.val)<12214 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg25 : ∀ i : Fin 64, refAt (1600+i.val)<12214 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg26 : ∀ i : Fin 64, refAt (1664+i.val)<12214 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg27 : ∀ i : Fin 64, refAt (1728+i.val)<12214 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg28 : ∀ i : Fin 64, refAt (1792+i.val)<12214 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg29 : ∀ i : Fin 64, refAt (1856+i.val)<12214 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg30 : ∀ i : Fin 64, refAt (1920+i.val)<12214 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg31 : ∀ i : Fin 64, refAt (1984+i.val)<12214 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg32 : ∀ i : Fin 64, refAt (2048+i.val)<12214 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg33 : ∀ i : Fin 64, refAt (2112+i.val)<12214 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg34 : ∀ i : Fin 64, refAt (2176+i.val)<12214 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg35 : ∀ i : Fin 64, refAt (2240+i.val)<12214 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg36 : ∀ i : Fin 64, refAt (2304+i.val)<12214 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg37 : ∀ i : Fin 64, refAt (2368+i.val)<12214 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg38 : ∀ i : Fin 64, refAt (2432+i.val)<12214 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg39 : ∀ i : Fin 64, refAt (2496+i.val)<12214 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg40 : ∀ i : Fin 64, refAt (2560+i.val)<12214 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg41 : ∀ i : Fin 28, refAt (2624+i.val)<12214 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inEq (i : Nat) (hi : i<2652) : refAt i<12214 := by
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
theorem seedOk (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 7160, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet) j))) (i : Nat) (iok : i<2652) : Sat f (rhs i) := by
  have e := inEq i iok
  unfold rhs
  split
  · exact hr _ (by assumption)
  · exact hi _ (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem seedInit (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 7160, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet) j))) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  split
  · exact seedOk f hr hi _ (by assumption)
  · exact seedOk f hr hi 0 (by decide)

def p0 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 67494996683204973 373028657936542042 113796793040447830 368802947162637102) (.w4 33291668311419247 64954330277413590 359238363999832470 20480846086220026)) (.seq (.w4 97604190569172134 319836475818051454 117877402542476450 18507523183908239) (.w4 48913464980733966 293094042215061826 134483060543789670 117876681069893006))) (.seq (.seq (.w4 28640437857619962 149394632762140502 368806138338282854 119145650821467878) (.w4 372332409375238494 369482476510847874 373028516340639994 117308238074677118)) (.seq (.w4 116329779882559106 89870642458077426 319836476041531058 373071264235850454) (.w4 775411296835613 33285448967716866 122656820672398426 369794233933431118)))) (.seq (.seq (.seq (.w4 71005410969980374 106188258522243390 143767727478868810 325886693323376286) (.w4 119137026320312682 132374974535248222 20480884519020374 120686959806580354)) (.seq (.w4 134204450216944966 345170052825293694 343895611452467547 38492976848771178) (.w4 216816591269075662 126461302689170370 20488117457331074 27939941541676674))) (.seq (.seq (.w4 359361252008830 131243280643204654 370215484408532530 70867899084513502) (.w4 59463540957054778 369656159573182098 149538140593652294 71566917752783642)) (.seq (.w4 120686199515580274 339955679079863367 117869049126780930 129267845065154374) (.seq (.w4 30051257014752326 20488117261247806 116329779882559106 134204562042332030) (.w4 368813950892581762 205276335363558534 370352897827873470 74663627823846346)))))) (.seq (.seq (.seq (.seq (.w4 113930546674730974 129270138370984662 17917443165463426 27941418991420650) (.w4 49189206071879279 34269580562466130 110277362367824834 274054440491486954)) (.seq (.w4 79026296932075190 118712872765951390 202735876118744126 346147299366475674) (.w4 147004797187198906 116604610690879278 294783729746906390 96056387639255242))) (.seq (.seq (.w4 90291695212366582 343755419269532502 354310099426551330 149538140539912774) (.w4 120684301188793114 112810853043348806 284084193056197946 345168450629609818)) (.seq (.w4 129242681967192406 370643456425141242 124625229991970518 116048871899211298) (.w4 284080525170901574 116329779882568026 319835698430683378 219872715298384214)))) (.seq (.seq (.seq (.w4 56088422586062798 342625417778627654 20487064900409362 216842202456720154) (.w4 64813515388423825 122657456486418102 323914658822819026 30051257024059410)) (.seq (.w4 120684185137653054 284088376371782982 345168450629609818 143486257030834518) (.w4 298437441368427762 59041182460487510 153167810001052718 350934083467413782))) (.seq (.seq (.w4 71997191964006162 129270138444646342 113786618196338218 115620406059533954) (.w4 120684301188793114 143491625504810310 71004126680129762 99292117008976942)) (.seq (.w4 65092890158238638 97611393226442394 368806683833343882 345168927371365194) (.seq (.w4 182615998965949314 81843523645581142 12184502401044814 207810255647083934) (.w4 90292829178366150 287601620911459930 62420552887636118 78470188650401766))))))) (.seq (.seq (.seq (.seq (.seq (.w4 59604149634271202 59041182496787206 60308296632961786 101685814200043182) (.w4 182615998931603186 181203319517685590 335732961752981386 319689300393921770)) (.seq (.w4 161119773548815234 60450756651978289 115478852404062478 343760272718102874) (.w4 71569928432845646 335451911799901654 59744869906712410 325886693100947086))) (.seq (.seq (.w4 27945060936127558 116329779882568026 58626919937288022 345168450851376870) (.w4 354457798284912882 146579037154908494 342495215656042778 258745891705002090)) (.seq (.w4 146441576727250234 20481412936179366 134194984188579914 319837197570746710) (.w4 315428199957996414 60026654112945170 12316357795319142 67212095992958122)))) (.seq (.seq (.seq (.w4 9925852276008446 28781690519752150 219912777679709718 44121316419109974) (.w4 637499977040942 47084693767397030 20488117261239462 309415463455105918)) (.seq (.w4 201751667197159666 345170052650706246 338413230622745474 309413157022148090) (.w4 319694965237294114 372331271276397738 366666275066816082 85781331042837722))) (.seq (.seq (.w4 28784920529668482 345309896883767422 136728525136406030 146722926916347734) (.w4 354732522578316978 319696460073604710 372330786060307926 317296646040954450)) (.seq (.w4 202735876237889170 343056052755307186 146722926916338246 105201614118786662) (.seq (.w4 59041182485648814 43276797037681331 260860540400639162 240450877301134282) (.w4 319685830038456822 132373050408765058 201748471615528222 107744690204380630)))))) (.seq (.seq (.seq (.seq (.w4 117307679642553390 59746145631414514 59182959451120778 60309031254034062) (.w4 297458927589590702 325879481851251374 345168450622400354 258721514837977430)) (.seq (.w4 47358244575315178 126452975067530086 134194984298414662 201756950214025818) (.w4 354774557525747014 106190538884850237 332784814276544154 76494507971651094))) (.seq (.seq (.w4 343198804399823454 146722926880819070 342101689320150630 213716062998823833) (.w4 11758772420542482 20480884519011118 307311546853721730 134478116877837290)) (.seq (.w4 114634242814187070 62278522898031366 343056052735380838 59466066388124230) (.seq (.w4 325879481851250326 342072509284288434 89861760456787830 309417525095763110) (.w4 207070499922579174 308436232610449558 28784920308552406 28643882393341146))))) (.seq (.seq (.seq (.w4 100982495911548446 60027148076517346 328694231618102502 345309866901316746) (.w4 309415463730488190 119144529725171954 132374433346948262 262274070184798550)) (.seq (.w4 117305055393392123 269024311317791535 220892154562414958 134484606628989338) (.w4 61572657843733870 138423233313310434 136734387995217254 113931474463565338))) (.seq (.seq (.w4 124625096821901818 47366061129532206 58626606573486662 263927912642186982) (.w4 180784014804059290 71570611624545522 59746746805848034 201751658777355238)) (.seq (.w4 65769460257721510 69181552995403614 84096174827840710 165581557142062774) (.seq (.w4 312798463235789522 28501220565388922 263672949409383218 259458925262474598) (.w4 323389431875440430 0 0 0))))))))
def a0 : List (Nat × Nat) := [(345,29324053012345146983767804267559510201772267667502),(2385,1080977723445575745),(1863,9372026963317727174714),(2520,8855337969874662596666),(2430,8855337969868421414958),(203,160187393902314384915963933),(2297,197120642275315099824920499562806856775254767248546696059357220008917265283953618776134177851688951848966)]
noncomputable def s1 := ReplayFast.carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s0,ReplayFast.get4 s0 0) p0).1 a0 = true := by
  simp only [s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : ReplayFast.Good4 f s0) : ReplayFast.Good4 f s1 := ReplayFast.splice4 h ok0

def p1 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 28643882136445925 258745891709715542 354731582054794562 117315509247614238) (.w4 134194984298414662 146587854778737242 372331271276400714 259317246043596370)) (.seq (.w4 20478342101139462 231558539441934406 319836295616865022 333663156562634582) (.w4 69175325438054545 332783165037678586 237498194640832214 90293572331964274))) (.seq (.seq (.w4 343229706872753906 322897225149130049 120682772314526278 333622019659474242) (.w4 134625593446174218 333900543984608854 309417525229063382 134193820119147846)) (.seq (.w4 319835698649180502 125584280350565970 93247264123068326 245801740768446578) (.w4 140675488410051374 46661373191592222 48907752741080350 213526483371226)))) (.seq (.seq (.seq (.w4 147011166621996202 46381002018200390 125750197830616114 303223495180984231) (.w4 121817944894146194 186129166009434434 316170484093128178 299705929673810626)) (.seq (.w4 245804996401759534 212439862019438 136730956167584010 125609460375293782) (.w4 117875147868645719 317864725224430406 20201509955643734 88321473506247242))) (.seq (.seq (.w4 37789431059254774 225505341285531714 245377303579262982 285064390636676726) (.w4 41025048757732646 248614617985097639 93101329882877318 108023343312871026)) (.seq (.w4 637611558372714 225954052586935530 304631973773116666 296048297032489246) (.seq (.w4 59188564338479190 112805269611547926 105913054119925686 86069673703967814) (.w4 252131281293741594 262127783405621078 149401620690044198 289991409452752807)))))) (.seq (.seq (.seq (.seq (.w4 186127559868096870 85924795811438418 252275429089386963 93670936944120870) (.w4 59463704174593758 59323190046426786 325886693323376286 262134384963429246)) (.seq (.w4 125751641017487510 59463978137265026 73122387577741362 67352184653943978) (.w4 319835698422815642 85924796078696018 221732318805531547 298443145001112762))) (.seq (.seq (.w4 222299035675073182 56090840530486086 214587336754262 48913147004256258) (.w4 47225130608035178 138137725555245622 46381001918189390 123640505736823858)) (.seq (.w4 319696017571651494 193452583476727298 248657718186420466 218782440752092329) (.seq (.w4 324472102735120566 325886761820424322 59470356141805046 77763142483511326) (.w4 76500121484853834 125752062053915230 225147500758372502 85923868138741713))))) (.seq (.seq (.seq (.w4 115335081717500374 18930191014757806 24138023497701486 16255770493780586) (.w4 54395049987212090 140809216498277294 54546563820094810 39337457333110158)) (.seq (.w4 146303454585880938 276058814780608566 1907444498896042 218777673665413182) (.w4 114772029758574106 248616408952019198 138140147950751162 46381001918189390))) (.seq (.seq (.w4 149401620690051966 291823032660600662 319836476038255994 93100685699620775) (.w4 188386179907782994 109287042801276822 186134362888800630 143906429137651346)) (.seq (.w4 286336937786941118 105907663936228486 126878726335438194 58055994264063514) (.seq (.w4 126315746502577470 354311186310177662 319837197429448806 210622341381858898) (.w4 80038878060434 44544770339438602 48347538681824558 368914569886893106))))))) (.seq (.seq (.seq (.seq (.seq (.w4 117871355545487370 136589699052406910 67485539270463202 252140116247383890) (.w4 46374155656822850 16117940863145879 44552093046218654 226242219323892526)) (.seq (.w4 298443016069906434 43700482680493974 355861621991736418 245383307940401234) (.w4 46381001918189390 193444929729528882 77768373832685463 70863715593292158))) (.seq (.seq (.w4 295761646458046266 67488189208273098 357581507356722934 122514129089008897) (.w4 274230477190924262 41595429024499370 228494908067748118 117870758535436654)) (.seq (.w4 129130543332272050 62700610691469022 147007189272429786 138138017518519438) (.w4 70302968973399891 123326974124820658 41589734098150170 229057235409508630)))) (.seq (.seq (.seq (.w4 184862288084799042 188378942866792650 67488189208266878 225531831572563702) (.w4 136730960363720786 184896085169868630 70866460179501469 59181928563148602)) (.seq (.w4 149538140764446922 274236644818066331 85223444807878290 117873279560522078) (.w4 184862653180615578 67490035987449866 147007189272429786 138138017518519438))) (.seq (.seq (.w4 188380411745572691 86071885564941294 334044596998178826 62700610694745826) (.w4 77762047438264147 61715778850197642 295761637867849378 354317160620957898)) (.seq (.w4 62701993617854614 107596198980716670 61716255868528826 120545320318339198) (.seq (.w4 112803156412012370 113795164985165094 114912230289251326 285070265935659594) (.w4 319836476024760562 296606852138509182 301539708962673894 333057965647268238)))))) (.seq (.seq (.seq (.seq (.w4 129130307146550818 85501312048768978 59744904286636214 298435663032160242) (.w4 20202240121184482 287603540814266954 252139910174806166 345168450848101754)) (.seq (.w4 70726554879763326 132092125195470482 263533380371555098 252554979899015694) (.w4 43421284011679634 72411342577276458 121533957414002290 48208948725747426))) (.seq (.seq (.w4 48907396277536094 71096777901274 146307479178772486 140252404221546554) (.w4 212443846705617726 262127783405623022 285072688313599270 41034733875956898)) (.seq (.w4 345168450848101754 162063794306062231 142782526355474610 295345206428501658) (.seq (.w4 62843852092547398 48240194415299046 41589734098151309 229057235409508630) (.w4 127580004330179410 43700482831614526 225534245303682146 276905494569487710))))) (.seq (.seq (.seq (.w4 138144657505980206 2331074207745318 113795156398252926 89161264381105530) (.w4 212447274059632210 70269619897181058 62841498457280674 11618540640111078)) (.seq (.w4 71008472350432538 305754012426241826 210616071841326170 285072688608382546) (.w4 333058940660550818 345169945333403338 210655319246840702 48910557138589961))) (.seq (.seq (.w4 19920829588118334 46379485790279522 41034733875954738 345168450848101754) (.w4 122513179927943063 114069931389027530 369095438586547478 137999410321624662)) (.seq (.w4 97605083899436314 147143103570446842 192575444865453870 60028501165934778) (.seq (.w4 70863496836613786 45248595354526422 147147926760785114 138135904384913490) (.w4 149401620794115122 11376474792038 0 0))))))))
def a1 : List (Nat × Nat) := [(2384,5172524540680515492524042707148938),(2620,131954818515009),(2154,89690394505145566386501036078813058770887248597402731989298290704),(2645,3642919221078884378330493006233798725559375225762130326922328945507543329674430226444),(2036,5172640909160345092509734602907706),(2025,594273788147619924500101570618),(2621,1551060606859713063966133035777500273996015045665077182494),(1338,6066084479372875068857856720686318785942372382),(1766,23112604124243752121428124853310788325032837865502),(342,2821362808135223647630735417009648455165132816),(1492,68795662258276370482962016747161485342),(2366,38387564173816632728330257),(1509,42207857157043584266982271007146328093),(2648,31707999236639630466189830558661318173161677964184922985408552035015619630067174804406284)]
noncomputable def s2 := ReplayFast.carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s1,ReplayFast.get4 s1 0) p1).1 a1 = true := by
  simp only [s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : ReplayFast.Good4 f s1) : ReplayFast.Good4 f s2 := ReplayFast.splice4 h ok1

def p2 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 372781164708702561 206536003222048473 152498622902600907 169238171964741110) (.w4 109704887549765870 59750200173856738 59605923452488522 206543639685832994)) (.seq (.w4 149538140520520986 119140187363549286 225367279607286486 355855093869780958) (.w4 41026131298419274 65937319389863903 369789728563857370 43139937985824438))) (.seq (.seq (.w4 128424764452411235 182899629735349682 62419818513106814 200627326341916279) (.w4 59181937128705070 328834960739733494 346435272859263266 51017904562444130)) (.seq (.w4 118720749644352762 199637452249697450 140675488355392162 208370533828070686) (.w4 36671030084044126 23856209055253870 146303454586011650 140252404221546554)))) (.seq (.seq (.seq (.w4 372743845942336318 137858673038526190 37789431059255122 252140116142526614) (.w4 193444930025095234 119144817597950194 372787121935289046 213574956167530869)) (.seq (.w4 110552529313013706 372746916661627278 119141978592192342 206538167861319574) (.w4 319695738504292594 14707469268592995 225533296115912234 314341666472007126))) (.seq (.seq (.w4 119135699213160238 102107257806457558 298400131897559246 130113279314305894) (.w4 91974751187176658 248896054276196122 149396780321802446 119143112288964762)) (.seq (.w4 132225080314496750 70722732430429534 351352946017767374 284363988684056462) (.seq (.w4 140675488540855702 48907396236517270 211108416783578 140252404221548766) (.w4 289286515347626814 291539612190050314 287045482833710766 2323420738685654)))))) (.seq (.seq (.seq (.seq (.w4 137858673038527650 319686620234977106 368808491939464242 212487122822177666) (.w4 268603017846793301 74663627776919502 59470735023605726 76492704278980874)) (.seq (.w4 67204055613116570 133886683815413746 69318730087080022 325886693100947106) (.w4 180816287129732982 14711154194716729 369370651454933402 131097586753405302))) (.seq (.seq (.w4 271840426736684590 59181988856796186 95916998642697898 90714307329729286) (.w4 65093250949908598 302094833579001630 180781476410501374 319689003760289778)) (.seq (.w4 291823741341214550 345168450848101754 285065687587166102 190630742680441875) (.seq (.w4 79307909346563306 67485835509434094 149817051425843447 59185669541404114) (.w4 298154467232909278 359100920741306622 368947107499549030 62420531525912974))))) (.seq (.seq (.seq (.w4 68787506937924050 218778240377235709 332494650670912746 72412137203894478) (.w4 303646844816557950 303509630246788906 332496098038187734 62425981839411106)) (.seq (.w4 68787506975541258 300831936955090909 353466031076870538 12737943180090374) (.w4 223984943225708626 136728568047280206 137856585546794878 37789431059255122))) (.seq (.seq (.w4 62420531658559638 76641205994489866 276057814183223083 218057844786198) (.w4 212163251947372546 125476037296456246 117869469775763202 325886693323376286)) (.seq (.w4 138144657569293546 37797771684810578 345168450848101754 249005319429758886) (.seq (.w4 67205631816174518 124490007482671330 319688883563472790 319837197429450582) (.w4 332536200311940690 284360548389422449 25684993317212826 121389728098094166))))))) (.seq (.seq (.seq (.seq (.seq (.w4 218785675201287514 112951788068080974 76498832959801538 319696090641408098) (.w4 112803796443006002 74670499798126382 291825570954807474 70866881066897590)) (.seq (.w4 149395466246882970 347271940865468246 345168450848101754 182087825074362262) (.w4 40324999389190029 182044549196488822 193444831240848678 332502849944627442))) (.seq (.seq (.w4 123748993448219666 165299962076793026 48773629365128678 315885295041842262) (.w4 223002375213096902 119556563160340554 85501312166333934 143626203957364658)) (.seq (.w4 325886693323376286 180787450735039542 37797771684814106 287606818110772602) (.w4 285074316400988310 70866420460263318 315049880811800218 149538140559190282)))) (.seq (.seq (.seq (.w4 61574697765505014 212161765888533739 332496252595542238 262127783405883182) (.w4 124350476611814694 119002383579124791 165340472059039770 68336475282679953)) (.seq (.w4 218777673441542198 46377213756903254 276057814183223795 218057844786198) (.w4 212163251947372546 165305824542523958 59745179362987718 59606713761336598))) (.seq (.seq (.w4 182053886460240162 37789430943649622 182083160797284342 69315100822148593) (.w4 59606713761334946 282112356603338978 120400987879184458 132226935612183606)) (.seq (.w4 193454490622301202 285074316368881906 369095338743142294 206543077073687954) (.seq (.w4 89863865196156282 368812348664252278 143625710324983703 356567465784840182) (.w4 206543077063069138 356596589978003698 353465648846673497 36663316200499454)))))) (.seq (.seq (.seq (.seq (.w4 40321292616663402 19923234655766494 113225519206572758 262127783405623022) (.w4 136735375587083558 107595971354005334 85922425091596646 319687264299984526)) (.seq (.w4 319837197429450582 356561405447186002 68794147087782930 99716296592397273) (.w4 81982093219799970 259038482183163266 119558401243293966 118575154516525118))) (.seq (.seq (.w4 52153231793785638 207241988280881866 71005144616468494 233844474509855518) (.w4 106189538133608082 59604128190631190 68760208334201122 46381001873368982)) (.seq (.w4 287601620892066686 193452583689064598 212453772377532658 285069299640110394) (.seq (.w4 215401631630403479 295340533723499338 59182224919306058 176979554188723866) (.w4 149538140543715186 214946482044472022 147993709031525594 112941901306336118))))) (.seq (.seq (.seq (.w4 13019426747123230 69313228251137162 324472102834605766 296191151777451286) (.w4 261985023016510510 119145165315575246 206543076939469842 319686620234977102)) (.seq (.w4 368808491939464242 212487122822177666 93109116452676781 189373670200510106) (.w4 97605388902008958 299671077131454970 115767547275185190 36668474547044578))) (.seq (.seq (.w4 227649722855260390 70301856680837686 136734920629095778 138137287299892982) (.w4 113795165194096466 89863864912904258 299386565638949826 298444012487248790)) (.seq (.w4 133773961325257774 89900634228854498 201862912426053229 59184484314319558) (.seq (.w4 356175962337124542 106050969650006389 284511701259064618 227649722855261202) (.w4 147144753090069046 333234630596959934 0 0))))))))
def a2 : List (Nat × Nat) := [(306,3925268748283969737505301174979255471966781469),(1496,652198723320019558831227112034435865840214431692592568261834165054498953471696920),(2055,57676873496413128354304188994543742084407725930134549680804014775740636725260),(2621,2821341028235768244775082471983604380861841438),(1994,7849874411000951314780876612821137),(2362,2431063014339019311808977594562180838148259868),(1199,23295358739314315356658141473665248054905492562000),(1509,594273788147619908007427153978),(638,7068123002825323470812279656399761392205509800104898450905056932262158365),(2367,78813558030481091581707281114433254907868670722535121026384041049104791709851367583994323127130214919047518940659716)]
noncomputable def s3 := ReplayFast.carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s2,ReplayFast.get4 s2 0) p2).1 a2 = true := by
  simp only [s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : ReplayFast.Good4 f s2) : ReplayFast.Good4 f s3 := ReplayFast.splice4 h ok2

def p3 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 136588359131667825 46381001918189398 2325641310700594 109989450606879999) (.w4 71285352531828938 356175962197133278 213574956167530869 121388710177611722)) (.seq (.w4 286369047105184470 101694086059723829 286340365333628590 89871054740858762) (.w4 127546092504159982 142361645465146594 70306280428610626 70867486760569750))) (.seq (.seq (.w4 63968149937391418 59465959093770934 299709494716204690 287601620985384782) (.w4 113796793072554134 319833937666834498 136730960383904470 240632910842236758)) (.seq (.w4 130114241258655273 107455024616776422 109287042777417362 197809767827049514) (.w4 284505138639081466 233694601595655970 72410045708703966 136734920397496350)))) (.seq (.seq (.seq (.w4 137997323035151494 149393997131095322 132930618681393218 97610353912257814) (.w4 58055994294210250 57501020341341502 345169945333405590 109959614464992130)) (.seq (.w4 298435680340215474 133212093877789742 354316383036444334 58337460708384678) (.w4 368808491865540194 345970674481308546 105347342321653522 92537851476249502))) (.seq (.seq (.w4 67204339255674522 136448824006221130 119281324566712106 124490900657053003) (.w4 176986967559806787 345168450848101754 59745178296748758 296190778115299074)) (.seq (.w4 356144806657467438 149401620794121546 119283721109186390 212444993220839026) (.seq (.w4 345168450848101754 289575475328944634 124345632097505982 89868937354219210) (.w4 212446878711219810 206543077013397414 319837197429441586 46661449467274834)))))) (.seq (.seq (.seq (.seq (.w4 147142197569328082 266459950487375662 272826594178302146 60033551845625110) (.w4 149396269230392986 107139839440916634 106338376060182794 59746025280572394)) (.seq (.w4 206541410569750162 287601621154736370 112565340049445014 248896260403693401) (.w4 131099717094934854 228491691070397846 143907678973403358 60450176589171838))) (.seq (.seq (.w4 43139937930774726 285067405760208786 45248595242454614 225538389947122786) (.w4 136730956167583926 138140148015238278 37789430943649614 2325641146601622)) (.seq (.w4 133922240730694434 285630587408423934 291829874538122978 319695738504287610) (.seq (.w4 180922041169455346 202597200198700442 219768492233136970 182754421257342550) (.w4 48906524325387270 77947246937306 315746618923089926 59605923409242422))))) (.seq (.seq (.seq (.w4 62423641246605602 344740156631879174 138140148015238882 46381001918189390) (.w4 2325641146598450 319694110440105702 319837197429441678 6832740191282770)) (.seq (.w4 126034018105531798 303220724777951558 121812129776608026 186134882769504462) (.w4 285634435906479750 28228558928684886 45248436130357350 147007189272429934))) (.seq (.seq (.w4 41029193493319766 37797771684806722 345168450848101754 347973760201565831) (.w4 111959350185732439 123366057307052875 367119818130001022 100700947935202254)) (.seq (.w4 295761637868112582 319837197441638726 354311186310172826 188803069838599762) (.seq (.w4 79311036062829962 127265287356621698 190320595610051354 128816470639052934) (.w4 212446964675056034 88878444878139811 296754037398735355 78182138021874586))))))) (.seq (.seq (.seq (.seq (.seq (.w4 82439726280020118 206535680889654377 151507327453833458 188803069838199558) (.w4 91837024713772426 307445666918370410 74100969918635594 89863401073347138)) (.seq (.w4 266486642679942346 112241744211810654 115620053733017610 319686065942236322) (.w4 319837197429441678 101971904993928786 92395975784079562 78885937350773318))) (.seq (.seq (.w4 121389740982340070 313079220932388586 252421385144700206 149400843458127702) (.w4 291829874660675738 45248436130355170 147007189272429934 41029193493319766)) (.seq (.w4 37797771684806722 345168450848101754 367119818129974919 100700947935202254) (.w4 59181937170516678 206541410569751678 287601621154736370 112143127584379030)))) (.seq (.seq (.seq (.w4 99581155508553833 59463420702820474 84373969019275110 123501069663930586) (.w4 274230511601655698 6830061178263082 296048297027508502 72412858834291990)) (.seq (.w4 346992158170221950 39478199116573014 147004797185490950 137856585684422446) (.w4 115620405826880806 350366048362368162 41034734145569570 345168450848101754))) (.seq (.seq (.w4 192743822810388450 272792806795578758 62844808798508882 151514602941779290) (.w4 114073320181800562 268034755173750398 222583044552857886 173183056671346778)) (.seq (.w4 39478199116562662 315744561567695854 138140147951282486 46381001918189390) (.seq (.w4 28228558738490418 368808491705901950 327434805617697666 64255771022141010) (.w4 59041182460479458 59604149595085714 115619319488128046 16509174937231462)))))) (.seq (.seq (.seq (.seq (.w4 347129631368489174 7814699543762066 173177687915832214 8515805644921346) (.w4 121533957283446902 66219309787847686 298435645906028178 206543077064778798)) (.seq (.w4 46381001918058326 350366048233522226 41034734145569570 345168450848101754) (.w4 20201569052235746 275925228347364579 200768493281282170 59463420699543622))) (.seq (.seq (.w4 66641006902579362 351359504186935134 79729632111698714 123499729629810246) (.w4 8374419682826014 44543623370708134 137856585567770974 28217937388176678)) (.seq (.w4 127158225614472334 345169382810389886 271983392445277054 300969105501525778) (.seq (.w4 67626530027408134 59744869896750746 59604128113297046 143492592067617882) (.w4 112524013653926110 136589441220544238 58337443535851302 215127840304078866))))) (.seq (.seq (.seq (.w4 354311186310172826 350373671800474838 319837197429448806 32552110411163218) (.w4 200903574336504414 633797630165778 140814752880859238 178533744004763550)) (.seq (.w4 115620058027726378 39477868705284898 212598775809242 41029464085960970) (.w4 193444830986305602 79030273847235539 87611652926540994 199222172084670094))) (.seq (.seq (.w4 100700947896805570 76071294749969094 295339425402783578 149539884539781446) (.w4 345169502910750702 126314092765580502 319837197368231606 216103970437109183)) (.seq (.w4 24559338302800534 140672795517846738 143488764954613602 117876681174620510) (.seq (.w4 43138237239070714 178529127075225490 137997314445223766 28221339035442458) (.w4 252135297250299194 5567 0 0))))))))
def a3 : List (Nat × Nat) := [(2530,1027567613268142340556096528510),(2229,37819198537655395738422572582791299611464804057116),(2073,72543187029738757294759994),(2025,275403180211578772909857394019240966106171337746260040),(799,348491351847951069337988193999414778626172),(1893,2819569403716935964141933633445900),(2645,279803768170685921355066744839),(1746,210650096580530293014570000050613442901984230823569035655285571708),(1938,89727027822275319166841976807913488408),(1509,1064699465815150741586447573131),(638,60453412284218855456686126),(796,2832539045850299598662421510131620143921365116),(1948,4549641974976234612773460442354446836827357200),(1336,6085148766625154437547458147098636),(1528,628946083144002918406049865757),(1268,21924799410219303535238765013811683200815247630343),(1391,5906074865701004416607817954196885532094358490093106264841678648641769715904699345997719426891982828207201424053021302778822571543552004)]
noncomputable def s4 := ReplayFast.carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s3,ReplayFast.get4 s3 0) p3).1 a3 = true := by
  simp only [s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : ReplayFast.Good4 f s3) : ReplayFast.Good4 f s4 := ReplayFast.splice4 h ok3

def p4 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 350369655957951933 126316360553402426 23855590811052374 225531831577412826) (.w4 138138017518391382 319686619993015438 319837197429441586 71998526608877138)) (.seq (.w4 126314874478995746 15140487934290211 46377213926375990 146024900213145666) (.w4 370467557132144430 70863603940002710 59181928760674106 149399147032813770))) (.seq (.seq (.w4 90286214903304346 87585209821892182 185987277524503754 109282868069205650) (.w4 196687630248643626 370495829809236926 370354641334635014 126317872356984442)) (.seq (.w4 138144657528269142 2325641146601294 215120886679143202 350369656134897374) (.w4 345168450684788838 222124918861013886 129130182491308462 369792790863220366)))) (.seq (.seq (.seq (.w4 185284758211070678 320529868206178602 202596899451112858 38915257757669890) (.w4 492707918709518 137856585546799606 115616999925816602 28217937517022370)) (.seq (.w4 154285115619214478 262133332393531890 233739539806487846 288867549666547157) (.w4 109712450692910398 117869469774186466 325886761860007582 133915398991973974))) (.seq (.seq (.w4 252134682977314646 215120886938674918 37796921276307954 345168450848101754) (.w4 316170107159090623 125611324429765098 211846748362706310 70864441562959834)) (.seq (.w4 298857862611672650 149538140764446922 89441652477069030 123366057307050583) (.seq (.w4 96478569879642390 149401169990715990 222192412965802138 109290255635123817) (.w4 222155931491961586 101689430304033986 97604177779952918 149400843394287098)))))) (.seq (.seq (.seq (.seq (.w4 92364018062004378 72135558588466834 89441789922052446 350510419269848386) (.w4 313079220981666986 262129875256284114 215120886967245822 291830544623147506)) (.seq (.w4 225531831577412826 138138017518391382 319686619993015438 319837197429441586) (.w4 24419596134753874 21190945605881014 78324254235363486 59464236774656074))) (.seq (.seq (.w4 149401857146167758 146301079579857050 127017479597395758 79313170393009686) (.w4 287917554439359318 17669682462007721 44828731889745938 105771212753143026)) (.seq (.w4 107323538561240342 89305532066237126 125752817853597902 113792562529766938) (.w4 233695460881275902 23863910237672894 165157223060540734 212646178655546)))) (.seq (.seq (.seq (.w4 136730956167584010 46373073318252374 368808491702887294 167521582265738114) (.w4 127300990272209586 86767094767226442 129697560828649934 142782526480518762)) (.seq (.w4 367119818072590286 100700947891423198 92396010148268742 295346739731826330) (.w4 368808891397382470 149401620794123138 72411334308341590 129800769757448918))) (.seq (.seq (.w4 98589945866821910 48485870879181478 202597354858944682 357519527969270) (.w4 228493907308642498 184158600642763118 354315412381043182 149400843394289486)) (.seq (.w4 350373671800475802 233701164382487330 14715973494576574 225531831577412870) (.seq (.w4 138138017518391382 319686619993015438 165157222960006194 345168450848101754) (.w4 77759869949222903 95212095766202522 304487834609846902 295339425402784410))))))) (.seq (.seq (.seq (.seq (.seq (.w4 102109611343683910 94508129140381867 109847415750986394 222156992442731554) (.w4 97603361665649494 186136025078893946 165159082624098294 206543076868958550)) (.seq (.w4 350373671938625366 233701164382495614 193444831214896270 195846748751603954) (.w4 20207054651167319 114068054459620978 173177688025661662 38915257925703294))) (.seq (.seq (.w4 233835351938629874 262127779110917870 2325641074115878 41034733900080870) (.w4 345168450848101754 300267857554479619 119283836919811574 252135769764207106)) (.seq (.w4 233701164382495614 193444831214896270 195846748751603954 298437441368428530) (.w4 59746351677384534 59041182460479134 96195909445552890 165165387637524138)))) (.seq (.seq (.seq (.w4 72411342739252119 71008039522608022 59604149595085714 115619319318783022) (.w4 234232148187095142 121392120456355858 59183461842101142 59604128167036578)) (.seq (.w4 165165387857600802 350372542229059006 193454490622303230 291829715809937650) (.w4 39337457616852963 31321738348396906 244253851841662606 41596223657280062))) (.seq (.seq (.w4 294638332200420474 61296547285508318 65093250949909010 59745015933765746) (.w4 295346645242545818 46377213756907846 149538140665480242 62419260181915206)) (.seq (.w4 134061174412216178 136730956146476758 31602770004250454 46377213756899894) (.seq (.w4 369651421128655922 271838399453267670 62420875050816890 144506307391196678) (.w4 70582219153941569 131097715903994835 127726917979671038 247211834484395202)))))) (.seq (.seq (.seq (.seq (.w4 171210622968859866 226243937259422138 40325557593246874 222302188253151586) (.w4 351863049618518 163332561869276410 48906687389045834 12878560405554394)) (.seq (.w4 65091094806855770 69315607516874722 59744878776230670 143767727478868818) (.w4 296191151777449622 71566917781234734 137856585684421778 37789431059255122))) (.seq (.seq (.w4 344743042699825302 271838399656824326 345164593895771874 144511976825496446) (.w4 61857658911789941 59754288719529906 276058402437398970 231874957338026274)) (.seq (.w4 2182060512714578 285630587484835170 354310718006830662 345168450848101754) (.seq (.w4 319686620234977110 250558435441057894 129834252272470502 86912943365887342) (.w4 150528736235949274 171210623077391826 226243937259422138 139826935999302810))))) (.seq (.seq (.seq (.w4 240038573211976826 633363831134382 219762947465740298 48906687389045834) (.w4 3166986514269402 371204761296502786 137856585407995438 319686620234977106)) (.seq (.w4 319837197429441586 215126156704949842 117876685390024694 59041182728790306) (.w4 71003950586464178 59463575308011170 113226786461386390 240064875901159434))) (.seq (.seq (.w4 139862047399813905 46381001816086581 81137616885946423 28080614479169798) (.w4 15140504910889442 316029476934189622 136589999579796978 319686620288718902)) (.seq (.w4 115626380230336494 117876685390024694 107736662937379106 59182598547506850) (.seq (.w4 60167116740822670 86909566381696046 139826334719877082 368808491891232238) (.w4 240071876698252162 0 0 0))))))))
def a4 : List (Nat × Nat) := [(2631,495228004653099340598467747869),(1660,4056907806259397220957157646000157),(382,190833569038136150246875388809697036552258421728198680),(1308,66949369838029581057439729342793362592053122546803119606770754603677498081287),(1578,57903085239158906127459342715383219337937358298314301444308915943046233325614),(1528,72543187029738757294759965),(1931,594249606421156348585247629357),(1780,21595768086172866318087685720458323539124458017118364021145630),(2449,628946083144002929405125861453),(1549,2596457948433300710082373440987181),(1705,2832521345683464590652234446838201968820330524)]
noncomputable def s5 := ReplayFast.carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s4,ReplayFast.get4 s4 0) p4).1 a4 = true := by
  simp only [s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : ReplayFast.Good4 f s4) : ReplayFast.Good4 f s5 := ReplayFast.splice4 h ok4

def p5 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 240073491484842661 302375006994505381 115760288583582282 138143605297190386) (.w4 319686620119371598 354315665826975734 61864659708479410 139867824105391778)) (.seq (.w4 28080614368546245 295626260459097306 121675983448375738 2182060293431698) (.w4 239890530102873414 44824909404903598 48906807802140774 218072744649098458))) (.seq (.seq (.w4 206534019001295630 262127783405621078 193444831240848678 149401620952721650) (.w4 215126156673492562 296186423096845894 66227801129291030 80996226342390026)) (.seq (.w4 240037731442820786 197672479048899235 239890757722767422 193453433986159654) (.w4 215127784656283890 296186427391813190 59744951509526358 213119068186019486)))) (.seq (.seq (.seq (.w4 346713457733470630 193453433816162230 215127784656283890 117876685390024694) (.w4 248755398370730274 325879473261053826 239931138996119382 288866347194715945)) (.seq (.w4 239890877983430570 61856190087502750 143626203957364658 296191151777452022) (.w4 193454490622305326 115626380389066994 240073491484844134 245235466489374117))) (.seq (.seq (.w4 40322559576834066 229057235523405050 315013005285201646 149683555472050718) (.w4 267617099630710954 345160737053017814 102247995109215398 59745415576487578)) (.seq (.w4 149544394096845014 319829363345623899 352762764675420503 118994412044092554) (.seq (.w4 15693653828505942 113225519365950742 37797771684816726 344743042855668950) (.w4 113931212557586222 319837197429442146 247494193116325458 57492417435998558)))))) (.seq (.seq (.seq (.seq (.w4 20203416750295583 294635025173122242 119981361048261638 147004865823313274) (.w4 71709227221716782 299702287550711666 20626650464357654 352762764675422739)) (.seq (.w4 118994412044092554 117868125429898154 156158841228823070 354308381681850550) (.w4 37789430943649614 147010827309883494 234824714958606422 319837197429447334))) (.seq (.seq (.w4 156186904776091218 200627416560903281 59465619722798942 69178649598035602) (.w4 215399316550518698 296041317626744814 102252775483442418 129971678248118470)) (.seq (.w4 72411484620392150 62703316441697774 115620406121663654 146025664891396198) (.w4 234824714958606398 319837197429447334 283344515069060690 211396154819802)))) (.seq (.seq (.seq (.w4 117032213114853686 127018235669975766 117872132698607438 352762764675423147) (.w4 118994412044092554 106333252255816618 59181937160817642 15693654012403926)) (.seq (.w4 186127559670304022 46374757173241470 149401620794115122 215126156673492822) (.w4 234824714958612038 319837197429447334 346746752499394130 129980676290715621))) (.seq (.seq (.w4 287459856952264050 231024755401359378 44544783049098402 354313617206614070) (.w4 147149949829320530 73115021557305134 215121079971817030 368808491886382462)) (.seq (.w4 288871020213773906 319830707876597278 289426659880903411 53414040811674886) (.seq (.w4 7108516653113330 151932636566850646 147004513634814374 73115021557305134) (.w4 215121079971817030 368808491886382462 288871020213773906 319830707876597278))))))) (.seq (.seq (.seq (.seq (.seq (.w4 299702287550711578 295761655091372298 314762989881069718 344782474950413526) (.w4 38492916619090025 344747221637857282 346710683335336690 240031959087649110)) (.seq (.w4 368808491997668222 137856585675907970 185703276095971430 284782709279752602) (.w4 160933925846061930 329677611675357954 3167952950853642 205969694328817002))) (.seq (.seq (.w4 242701800816449638 148271460277227626 137859080938133794 37789431059255122) (.w4 65092907338631138 113936941875660442 138142269413589046 182747648002792179)) (.seq (.w4 40330011621000226 206540688965832594 46381001918189398 318813003380884530) (.w4 216105168636153026 119142283397893718 106611689374453014 293652306498360790)))) (.seq (.seq (.seq (.w4 114771883685387926 273948967958152226 48765550583546406 71728430515218) (.w4 226244684638520442 43987871919050838 5981740575818854 133911735300980854)) (.seq (.w4 137997314455968246 37797771684814106 149538140806780282 143204030363143382) (.w4 298436947281125602 100136838296053590 59746411808622734 97604925253944990))) (.seq (.seq (.w4 71566917752134310 215128506210782674 27234377117108459 270709381473833078) (.w4 122522044596948126 15136991730933298 129130620577972790 115759240731626794)) (.seq (.w4 205268957621324294 133774210532842866 119276793109483230 262125476946446570) (.seq (.w4 193444831240848678 291822710559549010 368812348664253754 298436947447191522) (.w4 59746411799979862 59041182460479134 325879464670857018 367784693020691158)))))) (.seq (.seq (.seq (.seq (.w4 288307803690304710 175296966432719290 181481057825399186 137856585429224802) (.w4 37797771684810578 124491214386435450 296188609444782978 69324025873108246)) (.seq (.w4 325879473261053662 13170180073621739 318985492468531774 133921021035874730) (.w4 120545139857362138 288167169464014902 80294592071540754 59745179135838082))) (.seq (.seq (.w4 143767723207888150 325886693323376286 262134105649260374 115620406089418022) (.w4 124489633627971686 80332486679798658 70727883008444365 69031748830822950)) (.seq (.w4 296048296978613490 369651404879105622 97603494792997158 115620406121663654) (.seq (.w4 138138017605034086 234824178017699558 124492064789960058 80297302307709826) (.w4 60449094412052775 83531206289334326 131098445866143278 49050955525595026))))) (.seq (.seq (.seq (.w4 245238610393763226 10766428597198826 44826120588171686 229057235396265202) (.w4 46381001918189390 138138017492436018 288870861114509030 115897650464459079)) (.seq (.w4 79035397695409562 17807267448950318 113649879199058346 38920029557686286) (.w4 354316383157559478 147004762937169274 126315694809745110 79069044740263510))) (.seq (.seq (.w4 43562150593631785 81666701460574 261421098062381070 287739425108197682) (.w4 40321507348513786 137856310571632838 136730956065735974 120543537882402646)) (.seq (.w4 288870259822762514 59182220594446782 295339434010288454 370636030394699030) (.seq (.w4 193452583582632170 319694965455791698 79063843330664278 219878349992569029) (.w4 45849318 0 0 0))))))))
def a5 : List (Nat × Nat) := [(993,224505561901796903214542730384480531197156715888484411),(1704,1336455850547408126941519549684850805899283933729065762832),(726,190087290065638201512834165247090516623971303165345820),(1668,5128703812580629913617),(1705,76775644915039418750738509),(1724,358560360019869996647650402467023350701299434449958040939904245067252252864589451868279799814),(570,594273788147710004190908391501),(2633,594273788147710004192317677645),(593,1563325059914809625724467826942146312665654844626007597087),(561,42041703657570470520937242297536978990),(2609,344181487023689878227671965741),(349,57495966811917845240849146766764236831)]
noncomputable def s6 := ReplayFast.carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s5,ReplayFast.get4 s5 0) p5).1 a5 = true := by
  simp only [s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : ReplayFast.Good4 f s5) : ReplayFast.Good4 f s6 := ReplayFast.splice4 h ok5

def p6 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 137853544554628469 31174099173410167 193025363253595790 308148263445663350) (.w4 287741533985902578 133914131900467218 70899223439126 367258416590816630)) (.seq (.w4 107314725119268382 59181928532740910 15701376359538902 126320711297076502) (.w4 234824985526479142 193447476717752110 137856585652316402 149543337438944538))) (.seq (.seq (.w4 345169502910750702 119140849022078166 79315303937710758 370669569799818858) (.w4 22031788802248113 26533854955242102 15134616680333798 86627920894951990)) (.seq (.w4 273948967958154458 45107853355061154 81155570730002 147147948515329146) (.w4 43987871918002258 13019057375216742 233835351938629802 262127783405623350)))) (.seq (.seq (.seq (.w4 193444831240848678 149403377594345714 296186414573359258 69315173762272534) (.w4 109708508140738038 113653426839817362 62419285911739282 71004513237404838)) (.seq (.w4 59745127762168534 291822710723905182 207808175468685142 326584805799168358) (.w4 58344332671912854 259027474130601586 319837197429442570 345163249567076506))) (.seq (.seq (.w4 71005166264979438 59041182491281242 113928807207733050 298439880717306582) (.w4 80298062284400470 325879473261055022 139823324236251255 319691859967675770)) (.seq (.w4 298437441127785346 113090115060082518 302379881875709606 145316806110675530) (.seq (.w4 58057536220499322 181483896909794622 97604177810358390 137997314381518574) (.w4 193444831240848678 291829715809937650 296184494633588706 354315734507392278)))))) (.seq (.seq (.seq (.seq (.w4 94366373644933798 59604149634271902 367817929405473838 192743909479088502) (.w4 234683758309608882 127019115931967958 319835844533094430 319686620234982994)) (.seq (.w4 117872029645606202 59604149589706674 325879456080660314 15140505044422535) (.w4 123782402746024310 145033767943345666 300266964097502594 110557760442401074))) (.seq (.seq (.w4 139826467926514190 46381002087536694 149401620794123134 296186427368875602) (.w4 107736942058212630 98869887363516250 60027474449729202 59745127770293926)) (.seq (.w4 115626659567568542 123647785685520263 291935961245884434 336718317117309242) (.w4 324509060921369606 324474052800351557 4162981006610310 319695150073842966)))) (.seq (.seq (.seq (.w4 319837197429450582 240034351519311442 193025241633229034 123921791711379886) (.w4 330109371854686626 59182955033858862 197809767653116986 119144817597812730)) (.seq (.w4 72412167301434534 319829767058820422 123779082966837463 124062516273548738) (.w4 183171982216471258 107314321359312490 92396010148268742 59181928610467846))) (.seq (.seq (.w4 367826572224569534 353466495079353482 39618945183711734 492592049619314) (.w4 233836696297082346 137859360116119606 149534996813385554 119143189646614510)) (.seq (.w4 113931212461379670 119558706176920278 37795340773429950 234827064508356334) (.seq (.w4 319837197429440630 13055852621538898 198230914997487565 295346739792119450) (.w4 149538140595103942 62701280604916902 105207312377808906 202311945678818762))))))) (.seq (.seq (.seq (.seq (.seq (.w4 184164149920465462 19351943680829654 58335699660770790 44544770237728370) (.w4 119557624000086386 206535741020771006 149534734619447122 291829994824081390)) (.seq (.w4 234822949823256546 345168450848101754 147145508829995902 36982990579633966) (.w4 105772952121971501 172794843035273638 284362515615911489 10772510391209394))) (.seq (.seq (.w4 127022745137519010 137856761723818798 39618833683255122 46380138501702882) (.w4 73114278643436858 167548381583671667 174729115890814450 202313676533737202)) (.seq (.w4 243831536147438218 146019020479596966 128395069895938110 114915275467988898) (.w4 216111091396058698 10772510378230646 234681035505473954 299702287572474506)))) (.seq (.seq (.seq (.w4 137854601136898418 136731033479090002 40327945523498838 493923423426910) (.w4 262127207794809334 49047605429994546 70813314777098 124166859421844718)) (.seq (.w4 31182143434590526 230883223449960754 125333895277255078 228493967433600442) (.w4 46381001918190970 39657002981854522 126878309908284921 225677727462529926))) (.seq (.seq (.w4 149819413624980618 332214717753532686 102112488915800422 37789430943649270) (.w4 138138017518521558 69033690161154626 93663188928890514 106336185496701994)) (.seq (.w4 149538140760770210 272791324915861534 287743887363612562 151929690219283618) (.seq (.w4 137855022213440054 147003835170620466 73116400177449538 370218641219687115) (.w4 108866561359679726 156721331693490138 297734118818122218 54546520756003254)))))) (.seq (.seq (.seq (.seq (.w4 71569228105066 73115004458960246 234824135118357554 62139816746618962) (.w4 69033690161162438 93663188928890514 106336185496701994 149396441199740578)) (.seq (.w4 242286296226566298 27654935825548406 124201784828560122 124068267275785762) (.w4 107175130073992498 352058651892195894 102105049965463054 123641665580762486))) (.seq (.seq (.w4 78323657303070990 59746025280572394 295346645242545818 117868125728481606) (.w4 368808491860034662 319686620119245698 354311186310172826 215126156673492562)) (.seq (.w4 136730956105325222 4153652168953686 256361506331722855 114914721307099566) (.w4 91982654008921590 59182938060692242 61581419597596314 123641755514112030)))) (.seq (.seq (.seq (.w4 58063029421280794 206543076778511678 345168450848101754 149402599950589210) (.w4 240034351519305882 138133971649628394 92537708612912154 120268952052893338)) (.seq (.w4 31176727448456514 121389564787494110 218079900103416230 46381001918191966) (.w4 234824714958605626 174729248102653970 287743887459819410 143626178406319266))) (.seq (.seq (.w4 121389457484227126 107315580046611998 48767204100999982 59745789000221910) (.w4 295763493238408850 117878854260564294 347275432880052750 234824985448612966)) (.seq (.w4 240030236672724782 287605963176482786 354316383091888282 193444831071506262) (.seq (.w4 291864900182026482 116744398896309369 218783342809386754 2182060512716518) (.w4 345309643372041254 133500320582934062 230530330 0))))))))
def a6 : List (Nat × Nat) := [(349,1272668250790580048108188033055),(1227,23295503709132524015354796872170028518770996248700),(2073,8855369510466156896333),(1758,1388600177744811071466056585819834368485074925528793618038644456030267)]
noncomputable def s7 := ReplayFast.carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s6,ReplayFast.get4 s6 0) p6).1 a6 = true := by
  simp only [s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : ReplayFast.Good4 f s6) : ReplayFast.Good4 f s7 := ReplayFast.splice4 h ok6

def p7 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 61856241634059309 57500169914353314 345168450848101754 186688684369675875) (.w4 319552892010692662 215115796644338 48767032246075394 138134452756224566)) (.seq (.w4 319686620119371598 133500041292481586 262134827321466982 114077799684020791) (.w4 120823200559998202 88460716560557354 354316383006297782 368812348672644474))) (.seq (.seq (.w4 67626250857422106 329116439798679294 60027474715156582 57529925444765350) (.w4 308150170463838457 89448816540977574 241014720659497211 319829573708752698)) (.seq (.w4 319685812580195610 124765035627587387 345305138167881978 133495411172779862) (.w4 106330297141504242 59885633188334638 329116439826601502 59182959451120766)))) (.seq (.seq (.seq (.w4 135329628764440206 319834848146294370 77200079931935958 71714814926464310) (.w4 350372653903449858 233704815106261054 193454490622299350 109708117121108554)) (.seq (.w4 199215742331456174 328702447890533174 59041182485648814 135321824826827822) (.w4 319834848026494562 372152236694644978 135186052115400694 135326226970256678))) (.seq (.seq (.w4 193453433868715618 262134827321462482 354316658140193838 329116439798679474) (.w4 225216921629958246 116749234905094470 117033248187162630 243835663760434774)) (.seq (.w4 37798828525029798 319693998857193502 288203191454081094 45530241835140369) (.seq (.w4 15702973861530910 218783080865795958 46381001915573418 41733296475573462) (.w4 41035597171982518 288163814898205474 288867223396618102 307589763268026294)))))) (.seq (.seq (.seq (.seq (.w4 199219874087636494 67627444895943258 92677751453715162 59041199888205458) (.w4 319695150102422654 193444831135475542 319834848026502738 167514551326943474)) (.seq (.w4 128004729255035254 115485471137529862 135179609862117642 112943713657097690) (.w4 95493295834728202 339671734235760410 271844996534438374 184015419266504430))) (.seq (.seq (.w4 138138017518522450 61998937464442022 193445432457235818 319835698627160306) (.w4 85754677734612250 85821261444614742 212168599188473193 46381001918186038)) (.seq (.w4 277756455426688050 83249970906111258 130543072218916770 163187052964154454) (.w4 85360196841706626 63968102718703866 59187808342705850 339673735940744434)))) (.seq (.seq (.seq (.w4 345307903871617150 132507044736341902 37794318817895858 113931212461379642) (.w4 120825025810466826 368808491721234962 262133332672718418 71429898842513510)) (.seq (.w4 144051397234985558 243796911259585702 72412914608710798 98449228854430190) (.w4 113929142325807082 58338903975169079 287326369421395610 109990949316273274))) (.seq (.seq (.w4 118149510205474006 227649855999247482 345300035759708382 86909795267978382) (.w4 137863182550109254 138138017416679250 89440565850344614 113790333427977990)) (.seq (.w4 234824186607634290 319695738549900666 57500169851970434 95493295748588687) (.seq (.w4 79315940646913818 61582699560511062 133491717500901102 57498430258611938) (.w4 319695738549900666 329299444238197634 127968669864500725 313079220942218010))))))) (.seq (.seq (.seq (.seq (.seq (.w4 101833715659245178 332775605929320710 95354409464696782 59182066004986798) (.w4 79315940632495470 225542362894630918 2323420885749506 354316675126729726)) (.seq (.w4 147001459829053166 72413653396557910 57498430258611938 89448430189483386) (.w4 291823256197467910 329298538099450754 79734502599495221 54406096669707558))) (.seq (.seq (.w4 54546563679198126 12737943180084622 19921190313852930 218777673657952046) (.w4 61576776742143602 137997314358845466 184017708476073254 113931212461379642)) (.seq (.w4 193450844009859082 135321824803104338 67494880752510386 319834848208817846) (.w4 354835808834886938 252135335807617414 329259397762190810 193453434078826246)))) (.seq (.seq (.seq (.w4 319834848026502738 339566129767590130 64390323736610573 237501952716900010) (.w4 64424464410937550 136735908136427497 56226290112106326 40890895660942710)) (.seq (.w4 345301392753230630 288875057301496406 339533054266777670 136733636227042666) (.w4 37796921362417250 193449980938888062 138144378525919474 28082455795309850))) (.seq (.seq (.w4 217515047676615202 51268890523144014 230321428887307450 71895621243682) (.w4 264658472712610574 81139153349745946 79728300659114782 133640001297517762)) (.seq (.w4 345163249567082738 134907695444594678 92683635756434482 81418898369349282) (.seq (.w4 42618219651335826 230325474723955725 17381541764993826 315744557319259154) (.w4 264658472625970854 25266134249472898 88877852175308250 118015412807468218)))))) (.seq (.seq (.seq (.seq (.w4 143771421151662806 59041182460481518 212826415105286 15132671001438518) (.w4 316029983648719742 149401620765680402 143624425840905206 17391024933118178)) (.seq (.w4 265223437084459010 134907695446691094 193444831069936922 230362617770748146) (.w4 230323803890982773 212439831871758 136172627571714358 113225497773675898))) (.seq (.seq (.w4 112952367870056362 59604149596657138 296186427391812654 86913493036377942) (.w4 37792132693036758 172304900150862722 161919779856518354 144613157430691778)) (.seq (.w4 138141921617449686 45249982415179602 371195132032124350 111116394014770926) (.seq (.w4 129549822548967854 287600689143161622 59604149632438422 325881732634054642) (.w4 315744557319258606 298437441339591998 136171519486011222 319837197429441586))))) (.seq (.seq (.seq (.w4 500558171973202 226243271596901534 144612225450578006 230320453908893546) (.w4 113649475378414466 315891797446697750 319688836274918898 287601268797937018)) (.seq (.w4 143626994497163414 354315734522470626 107736662851522298 325879473261053662) (.w4 37792093761638174 54507622496805762 57074414088816190 112946383983969418))) (.seq (.seq (.w4 143767422610512274 61856241679405042 136032727547709090 298437441219399694) (.w4 193451677246629718 319835698627160306 13164630101296178 167415667184176962)) (.seq (.w4 228206260617155406 128286238591877674 208790186571665790 72419103778344090) (.seq (.w4 41035554325333742 327433345130627874 1056117640203746 319688733460463622) (.w4 137856585675904378 113938251909893970 117876685389893622 1024290))))))))
def a7 : List (Nat × Nat) := [(1507,314470925711905870155096629255),(1973,2431061652544673914267141141503165060539285550),(1023,1563334790227536291316772562956477674517995100204562350157),(781,42374274424412355927310415015118585998),(457,190836766440957330959262123628486123693192629851914256),(2197,344181486654754989605850030111),(268,1080973873275347021),(1224,154696111249975966877597056315832248727576815395844957225114484748),(302,1839174256631151144733667845536535558235257391370845110284),(1027,628911927963909397444423016493),(7,11430673815413419047090870620988280030980437613669106327236691574712238139)]
noncomputable def s8 := ReplayFast.carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s7,ReplayFast.get4 s7 0) p7).1 a7 = true := by
  simp only [s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : ReplayFast.Good4 f s7) : ReplayFast.Good4 f s8 := ReplayFast.splice4 h ok7

def p8 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 262127689117925405 59745230680819490 59041182460479134 37797776063407150) (.w4 128291869394501663 364310101853798722 244675819586522722 57075375983887166)) (.seq (.w4 359377228927796362 206542020306468894 133634461025244538 298437441368434930) (.w4 319827095611844438 69315014808902938 1100660587038370 89442176469508965))) (.seq (.seq (.w4 83108062010841899 319690532745711166 134901442039844566 65099088038790194) (.w4 42618219651597978 780861613217049 46514270346739714 135883623706429791)) (.seq (.w4 220468653638877190 326584896041326658 280846603789739650 128285727557355406) (.w4 84377452191614138 64249491779948366 46515550285530938 28369137491051658)))) (.seq (.seq (.seq (.w4 109708508047019802 89442150867078290 59604149598229342 62424543006884270) (.w4 1058509817186294 149543526704292130 133638244695609494 1909716441180402)) (.seq (.w4 42618030746443430 271977779863030697 283238342203221058 283273758517429866) (.w4 259035991142499513 345163249567077754 71005660186217638 59183324433942362))) (.seq (.seq (.w4 59322666026075790 46516843098606294 197810691267035942 354315734413675834) (.w4 59746411977969402 133632433782720158 42619529859236914 129552364930405653)) (.seq (.w4 15558302305157598 89441652497516726 136023647969412394 298433876380685814) (.seq (.w4 109712871675209558 95218666892627670 193444831055905846 325879473261054622) (.w4 345168450848102126 128284799890265195 20058732129227018 276065811349048514)))))) (.seq (.seq (.seq (.seq (.w4 121104675337081962 138144378408207546 92679233245613902 319686070278359534) (.w4 1059167036706586 262127689117933858 325879473261055022 37797776280063702)) (.seq (.w4 62419286008693947 183884388618116659 125052837126802802 354316383060427962) (.w4 134901098420442490 319827095610662170 59745230680828146 42608307115329182))) (.seq (.seq (.w4 151792714979018245 113649277904290114 72417738127517826 97604925055895278) (.w4 136024030427549434 54258599017092203 11619267591471294 183877224390928258)) (.seq (.w4 119275092275305094 299430257259258970 40885539718502146 101688872039941418) (.w4 109704904496188118 59744869905139682 298435663031110934 354316383256256738)))) (.seq (.seq (.seq (.w4 138144378408212206 149538140828798678 262133332410175226 60309306146848799) (.w4 136028892151220646 144612156727956362 143907678965932254 287602961013476186)) (.seq (.w4 67063601545547926 129549319797411030 368806666307577066 262127688894057634) (.w4 319827095807666006 215407720849580926 70863140075014826 133641057960006566))) (.seq (.seq (.w4 37792132488702194 200234294013928322 76781068173776105 113931556162963878) (.w4 89159245491799798 144614433076446395 136024202020193878 128287372575966394)) (.seq (.w4 129552364890556902 2182588835503954 354316383139204466 134907416176039662) (.seq (.w4 319827095610662170 1059703860308210 59189211854376790 345164593956595678) (.w4 67070675380668150 313778385742006074 85929004872042462 133634804367959894))))))) (.seq (.seq (.seq (.seq (.seq (.w4 1061640877320434 262127688894057634 265897876613833602 313777926142894198) (.w4 354316383139204798 134907416339355002 1063530837115954 295342569495238203)) (.seq (.w4 92537718295037586 123049326037242006 185987131342526238 44543623492993034) (.w4 138140835092831638 292421132546936654 112136014899645565 168258008917936417))) (.seq (.seq (.w4 314481540638378922 99573802439084618 82545760355419818 296747706531251890) (.w4 200623314782980346 115199988737574706 131659931267039470 143767723115610306)) (.seq (.w4 229057235425894518 112101801188860126 149401620783238938 2332981382156026) (.w4 355858435193242766 193447893255786286 115627101770163794 319691314506564386)))) (.seq (.seq (.seq (.w4 292418469926866718 41589021126499285 366129055173509314 222585260671838354) (.w4 113931208167460638 136730960462417030 41025048851185694 28228400166016378)) (.seq (.w4 37797776123039202 114919127025165182 63975262596042338 109286020574939734) (.w4 113930594042976766 97605083977025546 167242078440853242 128289863542439942))) (.seq (.seq (.w4 129552364946129326 86770711324855942 261001140474023886 367119818063546314) (.w4 100700947891423198 92396010148268742 295346739731826330 137999410525184326)) (.seq (.w4 354311186310172826 72410689800178854 1059704054812018 28228400002699094) (.seq (.w4 97611204379086306 292384861754035962 368812348583513814 114921735064168227) (.w4 166141109740965474 202591852879220138 54958244769760770 57772749880495894)))))) (.seq (.seq (.seq (.seq (.w4 44543623419727166 354313617206614422 2330168060088142 355858435193242766) (.w4 193447893255786286 200202893290186322 368806666578889198 319836699159758122)) (.seq (.w4 306280465063412786 190490129777757422 7785095327976662 633582842090642) (.w4 128282768254771322 114914592503438114 142362019053511170 70866649104715738))) (.seq (.seq (.w4 59464408535730626 299709494719874706 46514244669866430 97604177954410266) (.w4 137863182450499702 62702027977592982 41025048966663930 125056118341306378)) (.seq (.w4 138133877160351290 133640001533056378 292428571689944114 79307909058335977) (.seq (.w4 366132173112156362 149397055233009810 138138017487589530 41032977357801206) (.w4 88454402680358922 100425364815841150 142501098658532298 100847011422478538))))) (.seq (.seq (.seq (.w4 70863496548255402 67494777675783730 359377228927796522 125056118341312630) (.w4 319685237138724410 138144378408216406 149538140828798678 262133332410175226)) (.seq (.w4 200238674763218975 23720879051841885 10766553173394294 20903273092284418) (.w4 128282854440637890 193453433778279266 149397055233009234 143486256688336402))) (.seq (.seq (.w4 59604149605179618 298436947276801070 368806666380453718 37792132470212338) (.w4 250695264552952706 42855778740143586 223141862620335978 42890997307605486)) (.seq (.w4 10766708029723061 318988344322490374 216669278215020214 15551705104061282) (.seq (.w4 149397050938302118 143773289352728082 234118231641624558 193447829016743226) (.w4 117877402837264626 216704664751251746 0 0))))))))
def a8 : List (Nat × Nat) := [(1738,35352914521941891035115690718283520974401085513870),(599,745316070699364138229629935661),(2012,63416362805207851478399338106170692259921152753439982636770742530188310462330179624378440),(1932,125133231101942947862757521),(2229,611183356651844640739837827357233182736430),(796,345768926495397900227346375748488787099772),(7,1080973873275723853),(1422,345766765688338465948965241065403153080365),(304,409741842990240807923978990861160311521291),(1539,103678840372693076072363983728472364502519556215427678328032690182)]
noncomputable def s9 := ReplayFast.carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s8,ReplayFast.get4 s8 0) p8).1 a8 = true := by
  simp only [s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : ReplayFast.Good4 f s8) : ReplayFast.Good4 f s9 := ReplayFast.splice4 h ok8

def p9 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 138002867680778253 84659617770478874 123080815651002130 217791591905953386) (.w4 304768450721950014 68894992848722854 213150458805422502 193453433870293918)) (.seq (.w4 149401620998328022 113786291665577554 296186427391545334 134907695446691094) (.w4 69321212689450034 59604149595080414 59183324433942362 129520287138383502))) (.seq (.seq (.w4 42152619710162682 118997624668229406 129551196824315995 135889477562570215) (.w4 119278399670000262 114912754180755006 134901441824889370 59604149618416922)) (.seq (.w4 359374424501060906 88597884930954618 276630788448652990 319827095487188498) (.w4 197388082516037462 130826329752669854 9501114273825594 319685671011418118)))) (.seq (.seq (.seq (.w4 92680015068991310 59041182474635322 113790818511167958 363460583331924438) (.w4 69315835291045022 296186427391805150 345164593733773286 59745458452893374)) (.seq (.w4 354315734716188318 262127689131429590 319827095487188498 63130475744694102) (.w4 31880797184009366 41735681340670258 197250880894081310 138136076197767258))) (.seq (.seq (.w4 1059398919851858 92684743669911534 59041182460479670 359374986899425082) (.w4 85926741474743674 368806666508373694 59604149589706674 143626994497168430)) (.seq (.w4 37792132679540962 8912739209388930 106186570382378158 150380276349603486) (.seq (.w4 114916074274097318 3589096065536838 88315112667283462 129553808048724090) (.w4 214002451450896038 2182588573490898 113656613712761894 40886862538282922)))))) (.seq (.seq (.seq (.seq (.w4 359377228927796522 61857182095448078 143624430144784566 298435663110016998) (.w4 354316383256256738 137856585675904378 368806666550710010 319827095487188498)) (.seq (.w4 117031881497087138 151932198492774582 69034811187334094 299709507381560994) (.w4 137853338614697238 134901441964216474 61577137578777882 136733000547764254))) (.seq (.seq (.w4 1059398909368334 193454645051073406 133634396360222290 274414173180462130) (.w4 41735711224569917 118861800539095242 106331809055187510 69034811187337142)) (.seq (.w4 295761637841766050 196404437338623586 92543271759191310 115618499093792410) (.w4 137997314587561754 134901441964216474 61577137578777882 136733000547764254)))) (.seq (.seq (.seq (.w4 345164593752643598 133640001212583442 136069222127174706 136169629839075077) (.w4 313780536560419978 135885998603307214 57779784971652522 41735715496201534)) (.seq (.w4 138000080557774894 138138017625607930 27234376908709495 31174000088253074) (.w4 304489174663892638 119276784676179734 50033841738024450 49196898313111186))) (.seq (.seq (.w4 274371330598438366 137855898186094138 262127688927219538 121109094959353914) (.w4 118997762042173378 303612057457329450 200341904451112954 132787875485131146)) (.seq (.w4 73117276397311546 213995046921504470 319688677481975598 345164593816348502) (.seq (.w4 149404098975436630 1059399024840442 279124237254460466 264798716297940274) (.w4 8514620193440874 41729762782150886 28228567652308894 2326727933503462))))))) (.seq (.seq (.seq (.seq (.seq (.w4 296186427296129918 6272763284096674 354315734522468830 193443997963587322) (.w4 216669179722934514 319827095487188498 121110628250066687 37091979809326562)) (.seq (.w4 8514620193440874 204422475327406310 362892505056747478 6271337342773290) (.w4 117869469928196278 354316572209251998 2326246873435898 125045578416989054))) (.seq (.seq (.w4 37788047953696782 345168450848101754 319693986186305279 216669179411242266) (.w4 193444830944103954 136737003642366194 197078743845117694 123043703906437246)) (.seq (.w4 266771824234144538 496534740996962 29210126394000466 362902581046880298) (.w4 17382885901011122 79515152089318 236653683747523954 136733580392470466)))) (.seq (.seq (.seq (.w4 41025298090626182 126740720482582594 133634804440432670 138001106744184570) (.w4 354316383081402190 345168450848101754 38498487205397555 341362405426237179)) (.seq (.w4 148693698485231046 154606893556634410 134896884752260746 19914816355238786) (.w4 112946385217326682 315888932829992434 117873116263815082 277327608247028978))) (.seq (.seq (.w4 149397407567782178 193454490622299370 107736662715076326 59604149595080414) (.w4 59041182485648814 133352874138870830 319836476038251570 137295267702149263)) (.seq (.w4 19922122307735350 137326040968269898 113092804894858917 334746837227081062) (.seq (.w4 126454821700970070 319689313185244534 115619916290397934 319831846008202286) (.w4 37799270772838474 258046043166189138 47361482899786222 345305137857364398)))))) (.seq (.seq (.seq (.seq (.w4 102390592385000318 319831846008196142 37799270772838470 91943514993927762) (.w4 92677824679839890 77232421947246242 77198371401309917 20625938342019178)) (.seq (.w4 243833138264083742 331790409267612138 328556268935253062 327572583960219634) (.w4 149117517446325374 193454490622298534 134485925209509606 92679164695479346))) (.seq (.seq (.w4 109708117114817526 59464447186372258 59182959451113110 149157086995351182) (.w4 228209954146688189 127860615952663426 316736127976803930 64250140277671662)) (.seq (.w4 116321353099970530 195704000141954802 53278071026548738 336433934438301878) (.seq (.w4 28221394848646318 316739971890455899 134623596280351910 305022988644060902) (.w4 276629963719771710 6404163472137006 282250705789688623 38069553194409694))))) (.seq (.seq (.seq (.w4 129273432628200010 126457059260832558 119137657773826390 298437402547659562) (.w4 193454490432905442 368803741558050534 109708160043524994 60309031030294178)) (.seq (.w4 59885633188333230 59041182485648814 319686066261533742 254534118146221523) (.w4 325177542442942658 319695742707368502 146728592048592250 345159843733640798))) (.seq (.seq (.w4 234400002933430415 324752074629123982 334747700321133578 134204008024712210) (.w4 309421313253641934 146447387827705210 37799270772838470 11618712545764946)) (.seq (.w4 324896174821941018 58344770837613034 308147408975104998 201475745781847582) (.seq (.w4 327433345470375378 93666757906468310 97182317447416410 59181928577435522) (.w4 149148355078588066 0 0 0))))))))
def a9 : List (Nat × Nat) := [(268,131954818515021),(958,5731637264177385891808004306590173824951910447),(975,345748155015751860964798662379776082567213),(2382,628946083107109430261584052283),(2390,19915234756895950770216060704934163309027574259741),(2250,1304291921616173919619181724118498522671085470027396824697746521169949),(1739,153825243701424473354404649430324730912797),(1059,123718248843575243884828161276725560475644500331738987762070420584085248761901)]
noncomputable def s10 := ReplayFast.carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s9,ReplayFast.get4 s9 0) p9).1 a9 = true := by
  simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : ReplayFast.Good4 f s9) : ReplayFast.Good4 f s10 := ReplayFast.splice4 h ok9

def p10 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 319695149934773917 134199098771711830 37792119808134862 149150081921655682) (.w4 199496160726817549 370215754996322026 328975826920480986 79311426663812334)) (.seq (.w4 149395955790844262 117869542831100058 228736312125490350 53273466821222270) (.w4 15130721274765458 31739011721396790 60871010383365294 60307888613958418))) (.seq (.seq (.w4 151928238310753962 296045685608353010 134197586860640878 268324798423436422) (.w4 74663193987976946 59464803710601394 86909958224552194 60835900049788654)) (.seq (.w4 102247832123935930 345169945188437710 62139073694999426 295761655049422550) (.w4 61471661771919510 224407550966048137 160374880118446398 71698081978438)))) (.seq (.seq (.seq (.w4 42155436978543074 34702104319198086 224550942736318466 31740622257202562) (.w4 114912621269132675 116465058414267994 126453919944610254 308148315013187282)) (.seq (.w4 106331809055187166 59745170582080490 69463096911660690 73122198374385438) (.w4 319688660158187222 115619942115383022 149537131306880134 268326834268741614))) (.seq (.seq (.w4 133352874138865394 319836476038251570 188379535796510979 129270494841214282) (.w4 196121669336507874 107877774033232658 200623413568014590 143767723207889926)) (.seq (.w4 115620238397743326 67063326877094042 78322690811694602 134477322533406362) (.seq (.w4 22733748364611734 28077775342341934 233135628959547394 295620050103247734) (.w4 166990551223176850 167024073396260054 166988974875157993 62702032152502254)))))) (.seq (.seq (.seq (.seq (.w4 12036798560538122 134623596075358830 81003459121581798 149401839787902642) (.w4 35684446021126835 48765559042540518 15693851450612922 96339129411634478)) (.seq (.w4 107034444147920618 180361171130720478 81419710162602958 295761637868111786) (.w4 59463751407968582 12035102073884062 260019774791421098 297311627104289850))) (.seq (.seq (.w4 193449980906637734 134485925209509606 116324084748586198 354311186310172826) (.w4 345159843515538890 65523305158910850 70584422562074830 62702027977463686)) (.seq (.w4 176667199488067594 142360752209858722 65233997115365254 60027358486005530) (.w4 78463548552447650 79308295622434290 113930499440970578 341187991919986422)))) (.seq (.seq (.seq (.w4 120687531018486326 336436563054634318 297311747448570658 354316383078129098) (.w4 368806657841632634 345168450539818734 297346678452063446 71714518592980957)) (.seq (.w4 112137153035834278 17667783911604645 155872658913431274 91272240604714770) (.w4 314339828198869210 99293508721647958 98730279496517402 59463394882421166))) (.seq (.seq (.w4 109286604769005554 197811674792528938 184018361409932222 110552932932067310) (.w4 28220845058362534 149120442135285206 113233065730051822 368803741558048778)) (.seq (.w4 6096061055706706 171348048852878570 134334278416532190 131242511996620190) (.seq (.w4 127866349942276470 129270889969418670 86770711324855930 113649879223831702) (.w4 199216060344377910 65093250979408066 99293371181763562 92396010148268742))))))) (.seq (.seq (.seq (.seq (.seq (.w4 298857862611666594 300272577814012118 206542020285106186 184017794465207674) (.w4 149401620794117354 97604177732242502 297311365208147702 368806657841893518)) (.seq (.w4 345159843688032086 300273947745886551 354316383057153494 368806657841632634) (.w4 345168450539818734 134307912926433422 130398039649751814 127868183945348938))) (.seq (.seq (.w4 149676752270591762 112810552343995962 61574547488969838 321771591587792926) (.w4 127863751244849738 197952609812024978 134477322368786366 44971796414693538)) (.seq (.w4 92118018438008370 140394635160555214 116466944162730090 92115991206892442) (.w4 344318627038957290 70813313860970 287600607436937690 94225704868054758)))) (.seq (.seq (.seq (.w4 61297693851847602 19919626950084258 59464412998209114 296044891039932390) (.w4 151935114578167466 110558026679257002 61576755077648538 218675431764068382)) (.seq (.w4 116186843406999205 62139043581863482 45955108556179158 19076304798057782) (.w4 174729596850212402 110558022513532010 285947337018640806 127869579751007261))) (.seq (.seq (.w4 133354673811950138 141512152396933362 134194627816129818 174771309870384178) (.w4 35115092347523633 258747360548028418 108443622922719678 285912307302861830)) (.seq (.w4 45952222640279518 193449980812529590 62139056518401158 105344885574272702) (.seq (.w4 61297693902309166 126453593337430582 296044891039932758 100703752731430142) (.w4 275783885296962538 115625602822504878 243836724505020558 172764035187280454)))))) (.seq (.seq (.seq (.seq (.w4 151935114578167466 110558026679257002 134477322405093634 133351001591056086) (.w4 319836476038251570 232816844793909398 255939847800292662 117447287365242602)) (.seq (.w4 19914816340561922 243832335113199838 59182937892521898 73121893642733210) (.w4 206542020260595414 116324084768511354 354311186310172826 133352874334817350))) (.seq (.seq (.w4 319835105717987570 295170428083185234 330669036129028410 93804737989511758) (.w4 330109389013452458 114774795584605118 329398038276966890 206679051183525842)) (.seq (.w4 60589440869140658 295339425402784322 113227872923754822 89301052467119846) (.seq (.w4 75334859589838 276066558690921610 20197897925761922 127863566607124122) (.w4 93810570745809074 117870513567631494 354316383012196346 149396393784708838))))) (.seq (.seq (.seq (.w4 62139670693351578 37791874767585578 345168450848101754 26395577377197246) (.w4 40466200618277334 224694622275966758 71478996042858 130396729850265830)) (.seq (.w4 118011031942407242 248478553581755266 96478569879635846 93099680405980818) (.w4 314908331508041902 105770100233282726 115620238397737582 149538140593654918))) (.seq (.seq (.w4 113227413326073146 6403875721512678 102108550465392086 321661251913746922) (.w4 321690909536879478 77741284595993 20196613563422438 321659534875627058)) (.seq (.w4 3878705644114006 86768288792389018 308148001478347954 367119818085697694) (.seq (.w4 100700947903744974 59181928532740806 330108925345341654 79308437352287646) (.w4 87394794 0 0 0))))))))
def a10 : List (Nat × Nat) := [(1059,8855337969873320902715),(2400,190077058360959055446894185616671670534283999626649610),(1505,37820882461729338169267101525621638985293023551627),(1195,42041602245522452299492120959973941264),(2112,76775644915039418750828603),(796,631425892637347332867627393163),(2133,72543187029738760382152763),(654,2746453526114114752739380807456366678296679226103187374128),(2032,594273788147619923952493625403),(453,348491517616030282460854443841179603837067),(2285,1761865051411525003000724428738941293825351709),(666,1598529628441257257977503676121668904501984054189144392022854816321382597653983084822062587400110541734558588979877024805246312237949439014571425800)]
noncomputable def s11 := ReplayFast.carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s10,ReplayFast.get4 s10 0) p10).1 a10 = true := by
  simp only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : ReplayFast.Good4 f s10) : ReplayFast.Good4 f s11 := ReplayFast.splice4 h ok10

def p11 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 206535766802369129 184017708548558566 149401620794117354 134483743344895830) (.w4 28222416990965454 368808491677459326 126461362924355766 37798549328568662)) (.seq (.w4 344881529730271851 338826463368650422 10487805598564918 193453434029018582) (.w4 116324084768516338 345168450784267786 118014827777066034 168536189712142914))) (.seq (.seq (.w4 224693917811017362 9362640098233278 108166050903982534 299709322849748626) (.w4 70375202947526 134341180487567850 129267488284412326 11056377659852410)) (.seq (.w4 20619204074874622 126461362920695362 297311579943412054 354316383061086362) (.w4 133352865648154350 319827095611451634 155981395800827474 59182066004986518)))) (.seq (.seq (.seq (.w4 345301319686759862 268326318861389322 61582093833408242 201476067715385374) (.w4 319689300380423546 345169945188437710 98449164437529474 143627977966290874)) (.seq (.w4 134308776205821050 177550698952067642 118012363579133930 17667822738277150) (.w4 89440565824389130 258048724104976906 47366211661276734 64397938643370414))) (.seq (.seq (.w4 61574882705214534 146587536800025746 124625698217594670 354312530554725802) (.w4 37792085402652390 337463073338632434 131240527827903145 222584844304582290)) (.seq (.w4 126456741754641866 142506861383353758 237503280081340058 92116784891660146) (.seq (.w4 143346550268954982 185845397516919458 192038027294608666 17381090549891086) (.w4 44826253698597278 122659878664733938 41453729545918582 114068101594155494)))))) (.seq (.seq (.seq (.seq (.w4 237498370948537518 258465026817203362 86915696355909746 137012130488323934) (.w4 146729184756436438 297314092532699206 354316383091627118 133352865648154350)) (.seq (.w4 319827095611451634 19923306526778962 310262117539057162 69317282621494650) (.w4 297353073575003810 34693279235247969 116467708586790755 327989500454175834))) (.seq (.seq (.w4 200625191749750174 32021783857014634 113224484181055662 59604149618413298) (.w4 325879456080660314 328027970533134058 167973746588454449 327988718804993374)) (.seq (.w4 280704865470711102 134199098646791918 117871101907111630 59604149591936754) (.w4 293342120724735022 248196365483311670 124633038485523978 111114856312152322)))) (.seq (.seq (.seq (.w4 134619009077022014 143485427868436130 277332379991740406 301539107837904542) (.w4 193454490622305326 149115408409366246 368803741558050542 149396393977521746)) (.seq (.w4 78329261256970394 73122606623557274 113227868595619706 368947183967243866) (.w4 296580332787666610 85362747817658698 59181928563149050 101970793817770162))) (.seq (.seq (.w4 76493520093252550 329398025587361998 178953525459751078 60589440869140658) (.w4 295339425402784322 86070438372385094 62139056549335190 303537998295665102)) (.seq (.w4 176559278796509789 97885811620122978 59181945713137590 313500986689521854) (.seq (.w4 93945509830006678 116323638047083798 88314670276087958 42154354612308094) (.w4 242113232466415346 313212476506708738 131241098797977322 190352665113988382))))))) (.seq (.seq (.seq (.seq (.seq (.w4 107314725362144798 59181928567474990 122662288420446410 149539884524701734) (.w4 268317917916635118 113930941822339534 368943645823927470 86070176386059734)) (.seq (.w4 133353320857800430 368808491702888278 296578335828943746 178953267768265038) (.w4 59464408551459194 269725786696517266 106048809377407694 129269803339680206))) (.seq (.seq (.w4 132366234460032470 63369612984002806 328976260896723110 63967467010593758) (.w4 59181928563148474 86063532061434058 113227872923750126 132365942195160806)) (.seq (.w4 309519480112613582 326161923247120994 367119817973765206 100700947900336306) (.w4 295339425402784454 73398343533273414 10494205098527054 79315055944607990)))) (.seq (.seq (.seq (.w4 206536209171155070 149115408409367930 149544836463529710 62146413828186094) (.w4 37792124009521530 63658011620615762 158683663517683874 59182100341792210)) (.seq (.w4 298161437959594598 61583610032103818 88455407764836502 28930170969622398) (.w4 355014216475550418 122662687583836094 149396393802927822 282427774519149110))) (.seq (.seq (.w4 313634865065303649 192749789389590162 158685617929915546 65093250983857434) (.w4 59463609811149146 85361880210146986 337707813217962370 106048044852912350)) (.seq (.w4 116323925839514222 19916250969608342 126463591959169490 133352809758656910) (.seq (.w4 13864178195925959 321096481782694798 114635033224352254 67485522065820818) (.w4 185423313811579983 28921671980880646 213861447730007674 133352513584824642)))))) (.seq (.seq (.seq (.seq (.w4 171385896206798514 21603936893082945 136726476379986146 159959045457905222) (.w4 321096584769504662 327005411872150278 149819637047561962 106752775899778306)) (.seq (.w4 199219504814688206 65093250937465026 63968149931232234 59181928532739770) (.w4 106054843883659478 126455332737066974 132366234350851822 368806657841893518))) (.seq (.seq (.w4 354311186310172826 301531965200731270 47227183379979722 37792111000101502) (.w4 127835783802987394 64105936836959066 287320523892655686 307726321683991790)) (.seq (.w4 340940794250858962 140249182818338154 32309679932768258 193454490658997422) (.seq (.w4 134479220764641678 149396394023128782 268325223574736018 47227183379975358) (.w4 37792111000101502 340912341172953986 126460469777203202 359093932841569750))))) (.seq (.seq (.seq (.w4 310681508108764478 193453433887989194 368803741558050534 116324084941399634) (.w4 295171179948084358 350790683230406994 106893418879978066 294777016693623154)) (.seq (.w4 104500920425063602 80715550261578406 88597481081472658 86070176386059334) (.w4 133352874196799154 149543342034191410 345169502910750702 336016102946152827))) (.seq (.seq (.w4 61864376240639498 59747172054140850 59610789718461718 319695150071750946) (.w4 86065069560768342 133352874196799154 149538140593662194 37797776217410918)) (.seq (.w4 78893314994447954 129276284445332810 45960180091949210 257057024673911070) (.seq (.w4 150527645159719822 74663627892133122 303079995919108062 62701250512101350) (.w4 12036914398563742 62741670492701002 0 0))))))))
def a11 : List (Nat × Nat) := [(2334,190836766396347675114663345332051156498204712554823819),(1059,1080973873275437115),(984,85740073823378756473320806747826683908),(2142,8855369510466157158524),(1970,8855369510466157101180),(445,258733411697668796160127647390842715069182749740295678342213152220267423644709199458773245969)]
noncomputable def s12 := ReplayFast.carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s11,ReplayFast.get4 s11 0) p11).1 a11 = true := by
  simp only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : ReplayFast.Good4 f s11) : ReplayFast.Good4 f s12 := ReplayFast.splice4 h ok11

def p12 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 134623596025422441 38070119951961322 177366334306454886 126456436740653370) (.w4 299706518138983606 213570944692325410 62702186855074754 120683025512865482)) (.seq (.w4 193454490622304634 149115408409366246 368803741558050542 185114184898389586) (.w4 131241451154515062 224131642388185410 258754297030311954 367114346349792218))) (.seq (.seq (.w4 334753228147854806 309413994819422218 59471731532042310 97181351067059862) (.w4 60167116742264910 268317849113922222 41874653508207930 206538412587290354)) (.seq (.w4 100985227596212054 368806657841898622 319827095625076402 59041182485648814) (.w4 59746046761968686 254569465750824074 165444813900285157 127863751253623090)))) (.seq (.seq (.seq (.w4 190773670721823574 133355073371316890 311390117608359078 284615893947059954) (.w4 28927375737297142 130402794186670734 113086198993981674 45957982108198846)) (.seq (.w4 338409490680974298 327436970340581674 111116346892946902 86071786876111414) (.w4 62982420543113802 60308296591805130 309414286668269230 268319146290517742))) (.seq (.seq (.w4 88316959432443046 276066876619688142 126458781669597842 187959024071808378) (.w4 134484701113685534 93244545441402546 107744492387763858 319689300356957858)) (.seq (.w4 368803741558055290 324298544360007250 38493251453648898 45957500835007794) (.seq (.w4 278881660644428762 114069965663578306 311390117693296442 206542020416704010) (.w4 146582563323709838 97190048599052362 47082593326407114 100985227596205810)))))) (.seq (.seq (.seq (.seq (.w4 132367677404947582 59182959451115662 59746351907800718 368811790390207626) (.w4 345168450539818726 124623400492899395 126460529862705170 254527430914933322)) (.seq (.w4 268317299346051866 199219874209140466 97745267388648110 59463420698233846) (.w4 59322678905996946 325887698373904014 134199498341294974 149115408454454990))) (.seq (.seq (.w4 301539511322089054 319836476038255994 331512185500243487 345302268934691638) (.w4 71428830272234566 165024160526438738 319687084183852250 309415472070600534)) (.seq (.w4 113227787012609402 301536217090825674 133350980035088102 149115408392071410) (.w4 199223675401602098 213856165106460703 80856292109787374 178957872227354266)))) (.seq (.seq (.seq (.w4 86063308517871822 67486325120763618 164883616371348531 44547158128788850) (.w4 44128686798348994 345440184809882750 181913741420076214 95493296025963990)) (.seq (.w4 60589440863898202 355582779884898094 61997073463576446 206543077039345162) (.w4 149115408454454990 136730689879089754 41877591277508126 201469822760719738))) (.seq (.seq (.w4 37792111218205050 63517308515591042 113225261533432470 60874596815637147) (.w4 59181975801105010 112803152115993242 79307909224139214 190779129548278135)) (.seq (.w4 45389568838015518 312515373226852926 10495270174136874 206534864880213750) (.seq (.w4 138284024918903182 41877591277506350 201469822760719738 132365942334099174) (.w4 235244049822288247 634502003359754 235666326799457358 124626789262370194))))))) (.seq (.seq (.seq (.seq (.seq (.w4 85220030338238502 311807382541379158 319689313185236134 133352865660348246) (.w4 193453120368873198 199218087456482178 368811790390202442 330496323925640242)) (.seq (.w4 59182967960970334 110552000883660726 293932255651531150 82546056940947774) (.w4 66222926119641326 59183685185111738 122660372726486114 332355206118582138))) (.seq (.seq (.w4 297452484938760534 265366351979153774 85360218300683186 7530681904597242) (.w4 635133362372714 258750371382371570 88320021771527770 292242024022609418)) (.seq (.w4 41870839564673678 110553405529726410 136730651216645982 146724911241696366) (.w4 86070176284353114 319689308779253426 134199098771711830 345169945188437710)))) (.seq (.seq (.seq (.w4 17807979285291906 204140566754820110 118994502214688622 234934692886676262) (.w4 20204000913991218 283097462953020978 89166843381091514 46235896439965902)) (.seq (.w4 78464746901540582 28360508777105058 316065322733471194 31604506162564857) (.w4 58057845359969598 91974510692435263 89161178240979934 47221372564998350))) (.seq (.seq (.w4 206535736923983538 134199098633424182 296185602902133994 67627792750676554) (.w4 96195892265158626 134625352664417962 112415973766006794 116604537649308457)) (.seq (.w4 67633470742667490 124632990990927522 19921340680282923 316733757221834330) (.seq (.w4 319688634446586970 368806657841632634 117877591602695918 345162798657642786) (.w4 54504023005930370 336578589104997950 336612519195117018 351073609648382097)))))) (.seq (.seq (.seq (.seq (.w4 320674170724617906 206536372402327050 193445449529233102 319689308683446514) (.w4 345168450539818726 354315734522465514 112424013876102818 215437856151841)) (.seq (.w4 494073948866078 46234036816517746 292945084200452902 52256062968627766) (.w4 130398451971195862 68052792621466078 82122826388016266 134342941673465986))) (.seq (.seq (.w4 145316883575409962 15136549338813874 70165216535314998 62425376193190698) (.w4 133352247083599882 46243520066684530 113233069730238182 149401620794117354)) (.seq (.w4 296185602758092370 71004942713818390 81418455987850286 60309211418396306) (.w4 101686471330039470 115626659542011002 244711412016808742 153057136277918005)))) (.seq (.seq (.seq (.w4 22871510468854750 23855727978414082 21181737178432158 318985522528584566) (.w4 59745458361931298 130397142015739550 227503603922273143 49614850325813410)) (.seq (.w4 70392411129382 20204000770458114 114634173955378738 62563863118549746) (.w4 58057845461813454 149396393804629282 59604149605174550 130394148491824442))) (.seq (.seq (.w4 146866340444144503 27097045307433902 292945595260273138 31173961422668670) (.w4 248056328059423134 133354673755195422 134194606154393842 143626985719663850)) (.seq (.w4 298437441368427762 28362033492592562 319829801440846718 244679714895636050) (.seq (.w4 59745127868599510 236615855009891998 161646778831273986 41165910992688638) (.w4 126453584738582826 58057845367839530 244708719118062970 0))))))))
def a12 : List (Nat × Nat) := [(445,1557195078756206514907915650748297665089994494190696333357),(678,6021527911898074912635554272042576153555337296),(785,631425892194611968150288687228),(955,131954818515068),(2011,104498880502011600082803957039962197143270276534893310320354607132),(335,2832367524427264562324756709416877805634183213),(2391,23202765913205003560398143557286931440825432121375),(798,76775644915039418751000714),(1692,1405117107468385343214163735717830687042428973),(1738,179608231647602583870376564101568791476708072351031341)]
noncomputable def s13 := ReplayFast.carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s12,ReplayFast.get4 s12 0) p12).1 a12 = true := by
  simp only [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : ReplayFast.Good4 f s12) : ReplayFast.Good4 f s13 := ReplayFast.splice4 h ok12

def p13 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 134202951392890605 116611542807544882 43952748943319266 116469825986561402) (.w4 41176850171760030 327434904358952458 97603657993227734 58060516917190438)) (.seq (.w4 319689308683441530 149396393785102054 59041182508585114 59604149634271202) (.w4 88597352144512046 132366848694488782 319836475729976106 280606180266544250))) (.seq (.seq (.w4 53698539565947065 17808525694664718 166710497924940270 119002490674021742) (.w4 46243520066684530 37792111172456174 227194436242187138 276057289954627666)) (.seq (.w4 186688839000594042 35537768462750878 5700398963032678 774067138265202) (.w4 141230071712251918 9781562539839430 196969543337050382 122653693921788030)))) (.seq (.seq (.seq (.w4 130404117287603858 206540706192622394 134476081200432754 116605568478022890) (.w4 74101116132986134 119136085686683914 112945693537929686 67626594651544458)) (.seq (.w4 129267990898085026 133351392492724858 59604149596653278 296186427391812654) (.w4 368810055159064406 345168450539818726 775569271661438 168117992931005058))) (.seq (.seq (.w4 148693698625966763 4441050184220674 131241450985029938 29066270963212378) (.w4 129267990975681194 85926741474747002 134476081200432754 287600607369569150)) (.seq (.w4 296186427391807638 92686448940092694 59604149589706674 59041182474635322) (.seq (.w4 244676163004998702 126463888373255290 37798549328568102 129269803604157051) (.w4 126462110248672390 101690302260649766 59745458355768634 319695150073841310)))))) (.seq (.seq (.seq (.seq (.w4 133352865648158550 319836476038251570 341186286858866414 115619954915347734) (.w4 134193803009917734 112389031432356270 113930469648174798 345168450539824982)) (.seq (.w4 215407720758354814 70863140075014826 133359582892069798 319836476038251570) (.w4 337808277897023638 134625679065419698 223255113434728050 55105721262740374))) (.seq (.seq (.w4 498158260520162 10769972162403666 193164008915674302 143910565372168366) (.w4 149396393785099890 79307805981083366 149824065213732211 106331959379173646)) (.seq (.w4 63967578704251946 59181928532741194 299709494716991254 149538140596147570) (.w4 119136515185641190 192007014488279894 227368007617419398 58060834743720034)))) (.seq (.seq (.seq (.w4 118994957644666234 134197299285787430 227406357444756530 192636823220068677) (.w4 193169141306166833 119135149436372258 59182066062134510 102249644631725410)) (.seq (.w4 134197299096390790 133359583094576506 319827095606601970 193200816728516178) (.w4 13159571530912037 86633474063928882 142783608691433670 106331272183357710))) (.seq (.seq (.w4 110692424838220842 295761779601770146 117868125669236938 156855484996982130) (.w4 192601058907588522 206543076862004054 149538140539391286 133351001509530786)) (.seq (.w4 336577339117997270 112382326963244554 37792110999964906 319836476038255994) (.seq (.w4 52854199644300158 71195742249902 19914816340566150 193446798155916638) (.w4 134476081131104498 319827095611188094 112382326976357970 296045698642250587))))))) (.seq (.seq (.seq (.seq (.seq (.w4 85929455974811546 73116245617608570 206543076847584982 345169945188437710) (.w4 149396947841262466 246047435489347302 112810977698319590 245521549153109098)) (.seq (.w4 141375125685993918 35255808433917206 54537458217451534 112802507862648278) (.w4 118854490584819159 59468725149696014 100425786528959726 118997938095986582))) (.seq (.seq (.w4 79309124584146546 100453592157457238 142782530656868177 100425211212531354) (.w4 149538140528381450 63968304530130662 129273260772231982 102249588801081074)) (.seq (.w4 193447773120957674 37792085209588606 354316387569182962 338973703399312175) (.w4 118997023494439210 242987767569024146 224692487678663190 211108412982638)))) (.seq (.seq (.seq (.w4 19914816537698438 337137909743946542 112382004861535038 58063970007846122) (.w4 193444831068360422 100742617924970738 142785159295471193 70862392939584322)) (.seq (.w4 55100541347627022 170371742921326594 141375125959673310 97604177719921942) (.w4 134625696323799050 118997616215926230 116323629420054130 112380780819058838))) (.seq (.seq (.w4 29214283975689362 37797776031813078 340840768567977554 188378943049900233) (.w4 149396788887881934 67485835484926106 336828600164878802 320116022249722538)) (.seq (.w4 118997616078301014 46243520066684530 29206458473451238 319689308735606230) (.seq (.w4 345159843707555506 140111390869660546 136736243135355122 112809701893548042) (.w4 132367411018925202 369228084268673035 293087879041982002 256921415533137418)))))) (.seq (.seq (.seq (.seq (.w4 320111525736284726 118997616078301014 46243520066684530 29206458473451238) (.w4 319689308735606230 345159843707555506 198232859709121410 129275988092593050)) (.seq (.w4 257483515053776719 269309608683447886 70594262800606 281968165672131726) (.w4 141520557585533106 132373376811077554 124624302243784150 149537011013978970))) (.seq (.seq (.w4 206543076849946774 368808491721756366 134202951290258722 112424602528973874) (.w4 340236483724122341 117446716082557886 335598460328025354 46234036722931438)) (.seq (.w4 354316658140193370 329116439834725082 118997075027624742 134482549498127406) (.seq (.w4 319831845845012546 201470192381792326 119144817335281906 177796552570250554) (.w4 345305138084646146 319695437669671958 319830011893978490 332352732293305950))))) (.seq (.seq (.seq (.w4 109707997091669118 115625925131175586 112382988403811922 72415834348430382) (.w4 233985770397175910 124633038218401698 258190694388278502 46234036722926374)) (.seq (.w4 113227404930911982 201470192220573762 95634033237623858 112388327243843234) (.w4 368808891421103482 332636954941432706 243547716214267790 322227458455830534))) (.seq (.seq (.w4 58057845465618866 134202951290258722 146587854615421530 37799270689871454) (.w4 81250549864015442 276203520972228490 355012868067762806 60589410794671738)) (.seq (.w4 95634033253615674 195279568137691738 85922038434826842 73118882907759914) (.seq (.w4 59745892386279118 332355618272519306 188703548147041330 340232953313302757) (.w4 42014617888300710 17382795687142855 338589544297732202 0))))))))
def a13 : List (Nat × Nat) := [(1368,1332100559335782375776192700555),(2300,85407320638660159125477140698380066845),(2395,1550076036641120003390475041351487775677079581),(798,1080977723445575825),(2361,8855337969873790779451),(2289,326704306514125533266523213655018052223007),(1340,594271671605098394665960423476),(2417,154159194099609956908340259666098313708833093842100228),(2405,849323072138023914798605893466986077005931741543918248324749267820549)]
noncomputable def s14 := ReplayFast.carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s13,ReplayFast.get4 s13 0) p13).1 a13 = true := by
  simp only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : ReplayFast.Good4 f s13) : ReplayFast.Good4 f s14 := ReplayFast.splice4 h ok13

def p14 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 46805598090372501 188659490351157170 126456131641216746 334753584475606330) (.w4 118999849595898062 319689308683437682 146443260354432742 59745892346304094)) (.seq (.w4 85922467981108362 37792085414448818 351114609709099250 117165241381621257) (.w4 319695918916640078 133352865648158550 59472843979558638 329116439797106326))) (.seq (.seq (.w4 59885633188334714 37798158311957550 255061558424577618 41870667791007746) (.w4 229762005190778534 88464049152132418 133358526352663850 201470192209036914)) (.seq (.w4 332355618471349370 37798059520492690 319837197429444334 360366109912966738) (.w4 124623937453889442 134476442095264906 201475475018814842 345159843733638266)))) (.seq (.seq (.seq (.w4 339673267571565707 339707322336086222 151229124996695401 306988262627673378) (.w4 246652225836221446 206535899890255314 41908811386916150 54541384065287685)) (.seq (.w4 41448329731870006 38498624407674062 183732793198183466 41166606765196594) (.w4 62005229581438422 46236334598589962 138278763564829842 146582563276001118))) (.seq (.seq (.w4 329118789220509270 58060362480422986 134197299331536250 319695738504283186) (.w4 145178988251942010 61012572638873282 73115180431378066 88320022035891926)) (.seq (.w4 345301762068385590 136734349177983178 146582571931995270 112385032985579586) (.seq (.w4 133355073411163006 368808491792926322 345168450539818726 44404170293546107) (.w4 320816960893943814 320847700028884442 318845214507863061 320815212933092110)))))) (.seq (.seq (.seq (.seq (.w4 340095252397491962 20619453065006682 95634028984994426 38075793520133794) (.w4 126457196829150442 112382567495968086 368808491792926322 345168450802355942)) (.seq (.w4 47185149698049074 132366513565404474 133350958695518430 61859664557048890) (.w4 116329479177963170 336296087729016050 120693209122802966 193447781639720058))) (.seq (.seq (.w4 319835698430683378 334859933102712402 336296031629417062 193447781639720170) (.w4 112382567405398258 319827095611188094 54824142228923986 276064599967073646)) (.seq (.w4 206533129813828894 134476081200432754 319688634442908234 146588125316058854) (.w4 368812851247124554 246755095992665138 71712074718978690 134478301710722902)))) (.seq (.seq (.seq (.w4 69315014808898682 325879473261054666 232432001515588770 345169945188437710) (.w4 332918386851947394 254670834524460638 41166606772539974 207239754798661962)) (.seq (.w4 336298376887215350 319685834137077362 134196624790586426 319837197429441586) (.w4 89443824902579794 138282036541559487 46233130565182366 124628197877285450))) (.seq (.seq (.w4 260016368986292554 134476442095258858 112382567421650262 206536333823119078) (.w4 319836476024760562 85922149100520498 124628197877288626 260019774791418186)) (.seq (.w4 206543077039344874 38073594495438542 37792110979386726 345168450848101754) (.seq (.w4 215687851439269206 40186984902237558 211460574348374 48913503486541826) (.w4 147712010826351978 258331539131142238 136730689871486130 201470183630639178))))))) (.seq (.seq (.seq (.seq (.seq (.w4 38079753529528014 46235694568505930 37792110999963250 319696459953280378) (.w4 130228617457771394 177682614547586086 39199391544311814 133774575492335714)) (.seq (.w4 103375424155625782 318563396127098634 100284013954668282 64250273478938198) (.w4 59746240035489974 59041182474634910 60167116740823802 115617674248391342))) (.seq (.seq (.w4 94930891291036950 68056635577304814 156439371426505042 176558686235594774) (.w4 1903531883302194 276063895593360738 3167673724774714 119135201214005254)) (.seq (.w4 94366446723474302 65092907338631138 149396423799670426 62419973146479418) (.w4 262127783387011074 143767727435745378 118301002533249250 59041182485648814)))) (.seq (.seq (.seq (.w4 354317882199844434 117169346248811394 39200186133188650 155448719870591682) (.w4 63408150641577642 79593365711034010 64250831821015842 59746240023038134)) (.seq (.w4 101123482527663774 317048281798872210 129840054855868689 195418424385543966) (.w4 94367773812787926 98869904543910958 96195909445553058 149538140541093546))) (.seq (.seq (.w4 193480767022893882 200764172667783693 1623706049651866 117170742992896014) (.w4 371344287827034190 211202902263362 371198726997610354 27946066082595670)) (.seq (.w4 319691804086703482 137997314381521794 59745230702451994 59322666026075806) (.seq (.w4 59041182485648814 365146942174995502 143767903806229794 117876685390024678) (.w4 71568468459856162 22598074876135150 122513179785764146 316311587599751018)))))) (.seq (.seq (.seq (.seq (.w4 193732885914913922 19496916052415394 118299619573566658 64248465228107602) (.w4 149535400351828878 71576267878894738 156465433120016110 156436008434736805)) (.seq (.w4 159139445514904446 264667195613452573 133776370828905730 107742860412526930) (.w4 325879473261054586 101123482694257926 133914780422704274 68056635760681250))) (.seq (.seq (.w4 127722846537323006 139967695070897982 115759240757710454 51722747121180222) (.w4 19211871939527942 31595572578287982 280282799361696526 137862130281941794)) (.seq (.w4 59745230718175010 60167116757468830 96195883674961722 93244545358300842) (.seq (.w4 345168635243202194 296186427391283350 354315734506867990 71567909889576098) (.w4 319694879227053806 272443848155801738 27520421839576053 13440960603030742))))) (.seq (.seq (.seq (.w4 233272389096898766 217936482741722198 276063947473096578 27944738725757774) (.w4 319694879227059774 262127783405888386 368806198495218902 317057189750574358)) (.seq (.w4 157136981444596633 123501889950262114 206964198344037762 136589698944534742) (.w4 75511565961206642 78463110708536190 59604149629028986 59041182485648814))) (.seq (.seq (.w4 365146993714603054 143626977129729314 298436930101256418 368805485296035670) (.w4 139404740734158834 500339224191794 264661784160571446 113650909994093826)) (.seq (.w4 115762088340169042 45248680959218090 31595572578288162 280282799361696526) (.seq (.w4 262133332499696418 59745943682746290 60167116757468830 195275092657506990) (.w4 159140716751686234 0 0 0))))))))
def a14 : List (Nat × Nat) := [(2413,2676394351056194936102630886430672966929965136),(297,5245758634958550359749670597158897308757300176776054367955274057994289157),(1305,25912660694939112646665384928436012297327190835384381268393994),(2279,21923940827443611241126278609991494496257369808900),(1199,2843671721107704511310808285359510307887734864),(2620,16107765932),(536,717039805379064557815283313001241557259785674680857684526808958816886360052817966),(1374,289611075830658374562954916994615844344147124427489326),(1111,525603403624676944293718606357402318450677342447252950311372297553435813652795264633332424746),(2252,154914060442450730918349420198603591678807838814740510),(1756,154914060442450730918349420198603591678807838613159966),(1130,7995253432372579019512880101419404962618463368272448811136359958456989732127940290003802847653404344107888864356286433976362)]
noncomputable def s15 := ReplayFast.carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s14,ReplayFast.get4 s14 0) p14).1 a14 = true := by
  simp only [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : ReplayFast.Good4 f s14) : ReplayFast.Good4 f s15 := ReplayFast.splice4 h ok14

def p15 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 143210927957025837 101123482694258674 71567910114107682 319685666615002862) (.w4 159150170029762698 247210253774956761 319694879342923626 117878901569562762)) (.seq (.w4 219454604535603490 189932501261946922 59465426457528050 94367258416711318) (.w4 97746963902303034 261142968806606498 53280075532307974 261142646883296954))) (.seq (.seq (.w4 27939451863764510 319694879330602522 59746351848432514 60167116757468830) (.w4 195275092657506990 325879456080661082 365146941962790482 296186427601390882)) (.seq (.w4 317057189750574358 77591611173840033 89166920666648898 104077767203952074) (.w4 149395930130483430 59745024517542766 261177049404999326 25835037907819825)))) (.seq (.seq (.seq (.w4 111680575679071322 316311269913726754 210900454327000098 118299619573568114) (.w4 175010504988102482 112945289794750190 13451685159576398 253545767552254446)) (.seq (.w4 347417364315575510 147986738283349082 353465795039137570 139692765642560898) (.w4 137855979873963902 59041182642933586 59604149629028130 116040956209860762))) (.seq (.seq (.w4 88884744576272614 130967157330479678 187674130171888414 51722554074661294) (.w4 12878684963538182 371204761296502786 364441631077109546 92686448960021374)) (.seq (.w4 59604149598226210 60167116740822714 59041182485648814 113789856478078546) (.seq (.w4 80153540907306130 149395930130483230 317021262189504754 118301002558808962) (.w4 101128924275347606 317057632184246562 261177534701571693 176276764571668189)))))) (.seq (.seq (.seq (.seq (.w4 193451647352902158 59604149629029666 119277918430760198 160229632656184535) (.w4 130253509705275770 138002867770428974 22633307285425342 12596913818117089)) (.seq (.w4 87049643409606246 265222947327904986 262133332468375326 59604149629029366) (.w4 96195909445552890 93244545358300842 345168635243202194 117876685390023942))) (.seq (.seq (.w4 94938248753777466 365153169570204990 131916075770645794 205548130507227838) (.w4 136311621284470590 12596604383465258 133912572774778494 319690932152116194)) (.seq (.w4 109708048545424258 93244545358038690 345168635243202194 143626977106012298) (.w4 298436930101256418 280244553749440342 126315772265958178 107745802595664830)))) (.seq (.seq (.seq (.w4 60309031030294178 59885633188333230 59041182485648814 298437424234177582) (.w4 317022005376389106 181349284197991359 136309637224011334 62422417004627550)) (.seq (.w4 181625605040187510 119276050093909154 319829397677089586 71005239063415370) (.w4 66218837310113442 104780861874440966 96203150760281778 117314641596712618))) (.seq (.seq (.w4 143204781849907350 354315734506873058 21181706331072754 131097926080070330) (.w4 179939091732434650 62842464752045238 15556381377400406 20060385650089638)) (.seq (.w4 120545633936150062 138145100080423806 348688459918251003 56365894682346326) (.seq (.w4 70478278886054 319696533069430790 216246211116345174 138004362404367638) (.w4 21185842289286426 160199298467431242 128564470866454458 7252831938877082))))))) (.seq (.seq (.seq (.seq (.seq (.w4 302382918634897850 2182588582134110 129974779386726138 319835698505649890) (.w4 78465361101918038 280282305204922506 100277288017660590 60309031318266146)) (.seq (.w4 354315665826973358 59041182485648814 59604149632443986 12042883413287982) (.w4 2182588885704366 319835698417962614 348685211750600534 70478413897310))) (.seq (.seq (.w4 371204761325731846 319685666617894742 29773342652797351 158967084166873646) (.w4 280281364696859054 262133332672711458 60167116757470198 195275092657506990)) (.seq (.w4 365145215331797594 117872029855190306 296187393733370146 61864659708487510) (.w4 325879473261053874 348713229072634279 203579150010884369 59746411806918858)))) (.seq (.seq (.seq (.w4 60309211455489694 101124448925189806 51413459077892822 775587390494834) (.w4 212585013427372038 372047073229472486 136588711286083138 113091005182715574)) (.seq (.w4 15552589834162566 276061112590476994 12318045943437574 87468415620153922) (.w4 115761435462536570 138143605431669622 69321212520107854 98871433578743990))) (.seq (.seq (.w4 60167116735056802 59041182485648814 118301002362981638 296186414512279702) (.w4 354315734506867990 61864659708487922 159008122521716386 348680187825557021)) (.seq (.w4 126315548786885402 107744307946918310 60309031030294178 59885633188333230) (.seq (.w4 59041182485648814 118301002576765998 296186427535862002 23402459973625686) (.w4 21185151720161978 295904595964003194 119138847434675866 13159480430921466)))))) (.seq (.seq (.seq (.seq (.w4 114356087798432314 89159116648287418 319689166980453834 59745458594587522) (.w4 59041182496786078 297450517793672098 354308454499027630 346284957617920263)) (.seq (.w4 17387958216105646 211108383359654 354310262970065678 37938509132009302) (.w4 175400974624558458 223708888497848866 228353749856489346 129830794974134834))) (.seq (.seq (.w4 89441996142482890 234120980248201942 130956299521956102 115759227837680798) (.w4 71711099882904486 137856585652315006 78463265273614162 143766954615049262)) (.seq (.w4 101123482694258674 113797514627064098 59744951766422566 213118621509420702) (.seq (.w4 225398679074048422 69323746720158118 59604149595080414 118301002362987566) (.w4 296186427391813874 17350747974346582 276062074771277374 127719882876846722))))) (.seq (.seq (.seq (.w4 3589233324532426 57354205144485594 319835698359380278 59604149660756210) (.w4 60167116762975150 59041182485648814 60027474670724690 149538140815296166)) (.seq (.w4 13169875264766595 276060506876084946 2182051931300554 121532926502575334) (.w4 280281364517949154 118299619573566242 59604149632438102 60309211455490990))) (.seq (.seq (.w4 59182959451113134 96203151025702542 117315509180106410 101123482557681814) (.w4 372005056619030770 1200230863675666 140246004516985558 349521554479192258)) (.seq (.w4 276060609955300170 136312089435903698 12596071798738730 133915424633063038) (.seq (.w4 319690554288702082 69321212520244098 104782077397239990 365145249692584014) (.w4 143204957943434530 101123482694258674 21078306 0))))))))
def a15 : List (Nat × Nat) := [(2344,958242063857377587513519513745),(2260,47137620518263621456369123550501526928728137080840),(1855,628933993332287332672130842670),(1333,19435402868764127133778867833762441680907654373451204508844078),(2296,2821326054648528907617643181749583423604367407),(2252,34397831298754257748238832195995279390),(1525,189335986501064695590913246877665544892571704460017710),(2477,314466089270703598898222833681),(2116,526799478024621000849678860358146682109998),(1129,34397831298754257489939379167787851806),(160,225453559737466832210752567985825015833370985817972543520202563661)]
noncomputable def s16 := ReplayFast.carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s15,ReplayFast.get4 s15 0) p15).1 a15 = true := by
  simp only [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : ReplayFast.Good4 f s15) : ReplayFast.Good4 f s16 := ReplayFast.splice4 h ok15

def p16 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 181492246525969025 59604149589714514 100284012827878446 22592221732478690) (.w4 59746351947785090 60167116757468830 195275092657506990 325879456080661082)) (.seq (.w4 143631714454021714 158972667841159394 160229632656179843 13167379754065254) (.w4 99153479722668866 215265911710058 319688840834647646 60310229614142338))) (.seq (.seq (.w4 59182959451113134 96203151025702542 119285834017081002 12033057701789799) (.w4 139119043893461030 19780585917324966 196262389632933550 97604177913516070)) (.seq (.w4 37928862851469098 121389552014524478 197673402447497630 319835698372481910) (.w4 69321212520107862 118301002357475510 143767907896862962 298437441368428530)))) (.seq (.seq (.seq (.w4 345164228657751894 325879473261053662 127018235581470195 158963682623691678) (.w4 69323746720162610 59604149595080414 118301002362987566 296186427391813874)) (.seq (.w4 6832671566702422 114074226162474662 124484612702405774 121634679744565078) (.w4 114069360073713330 194859129592423198 123930690842207070 75516981916931230))) (.seq (.seq (.w4 137856585464616962 104077333535461202 33991000498703162 4022346394568258) (.w4 117877282256781542 59885633188339486 60167116757469986 185740119231237110)) (.seq (.w4 149402497120011465 148555266535297178 127719865747968830 139546504814339762) (.seq (.w4 124482379355461482 113226889481228114 315744557288849790 164065691284475070) (.w4 348826212207241161 319690872037904950 105203233442308994 96202626995260322)))))) (.seq (.seq (.seq (.seq (.w4 368805648455108266 195275101247703802 345160491985341018 3168412462287862) (.w4 212439852843554 3212590550034742 216245455135901229 56373363591417122)) (.seq (.w4 70616050499590 124449429511676686 264663557993332930 15130244243198454) (.w4 634154105112674 219762947465740298 176558806350762674 115196308003299666))) (.seq (.seq (.w4 137862130454954074 115618537568800594 317021184855969782 96202626776369802) (.w4 98871145789589162 296186427313948338 59041182485648814 59604149632443986)) (.seq (.w4 371195132032132142 118301002533244182 124447222118689010 173007041186300706) (.w4 276056667175322622 33994810210324566 1337098522532034 8092656836083718)))) (.seq (.seq (.seq (.w4 134056286632749358 138136905245982810 59746351848427346 60167116757468830) (.w4 195275092657506990 325879456080661082 117876685390030418 317016675376111906)) (.seq (.w4 319837197359458442 3203682783535998 194434743889497897 8233145216467910) (.w4 125327092355629286 319835698308648670 59041182485648814 118301002576765998))) (.seq (.seq (.w4 296186427391289586 317022005378485526 276056783298134107 2323420753369190) (.w4 31599365153301418 137997314381514342 228241483616558362 370920425923739877)) (.seq (.w4 134056286839833422 115199022364432726 87612713736408258 265228930357597062) (.seq (.w4 262127783370628894 88175212670815222 60309031030294178 59885633188333230) (.w4 59041182485648814 149396372526277678 101123482694258674 319831425143218466))))))) (.seq (.seq (.seq (.seq (.seq (.w4 15132782655113866 368806198495224702 8094121626605911 19633788356598270) (.w4 228209924146267750 3172320933773742 138002867943311086 59182959451118874)) (.seq (.w4 365153947248690830 143626977339313442 354315734522470626 346569862902817586) (.w4 370917298236263778 70615879591606 210303957505483534 252841166347764114))) (.seq (.seq (.w4 115193649449213438 8525551015370406 20347199590307798 11762268649227318) (.w4 125471179575198862 100284014093078242 59746351732821846 60167116757468830)) (.seq (.w4 195275092657506990 325879456080661082 117876685390030418 365148896393634082) (.w4 319694965455785250 90286077490931375 358954926284801786 125330437800666850)))) (.seq (.seq (.seq (.w4 117306953615609566 162377636153829339 26534262885128381 15551692199232258) (.w4 355854986524164098 134056286734985518 87612713708360198 348399292655411514)) (.seq (.w4 3177547895480094 98870776466968406 60027474449729202 59182959451113126) (.w4 296186427579369102 115623425431637270 325879473261053826 365153088119056214))) (.seq (.seq (.w4 319694965455785250 127156323170549851 100284013888085730 126315669045979438) (.w4 107744307946913882 60309031030294178 59885633188333230 59041182485648814)) (.seq (.w4 365146993714603054 296186427601390882 317022005378485526 119989285295259739) (.seq (.w4 6826607876153059 212028785177067534 161785819686443294 56373853103260546) (.w4 262134900038238754 350229205251493078 196263364693265790 299281801708900390)))))) (.seq (.seq (.seq (.seq (.w4 100278860180823410 59604149632436406 96195909445552890 143632551919158954) (.w4 161822034824470754 129836322475152901 28228443098386218 109707266733968762)) (.seq (.w4 265122333371570059 346566273704467817 71204140162414 219762947465347082) (.w4 15130244270854842 371196420728881158 117871175057346386 121537509341955255))) (.seq (.seq (.w4 145458183586647534 265228930161380658 100278860180820470 78463110706829194) (.w4 98869904543910902 60027474449729202 143631714648262310 346569717068439778)) (.seq (.w4 100284014187843102 212024799454364450 319694879517900890 59604149632443266) (.seq (.w4 96195909445552890 93244545358300842 345168635243202194 143627166084573322) (.w4 354315734506873058 371343174428895474 7112617242762522 3173193034178230))))) (.seq (.seq (.seq (.w4 137997322993603106 161954951097163034 119284884924996861 94930612134159234) (.w4 59885633188339486 98879340809358114 296186427313948338 59182959451121494)) (.seq (.w4 59746351925757582 161893160750352030 211396175791682 145599628960311606) (.w4 62563609853889034 358529664386795734 156580319516626658 319835698399092510))) (.seq (.seq (.w4 90848443232880282 59745943673441270 60167116757468830 195275092657506990) (.w4 325879456080661082 365146941962790482 143626977134972194 298436930101256418)) (.seq (.w4 368805485296691030 7146063569396707 58482879946231217 213291823583530662) (.seq (.w4 148830110958822154 371478509923540910 358529093062954602 94937299412781494) (.w4 78469149432554366 59463575334620046 117872016765945494 323242359268641594))))))))
def a16 : List (Nat × Nat) := [(1276,60453375233056891585650733),(1333,272257798173062072039597940901337417351227),(1621,23203568828510717550980130053795098316842948059181),(1976,272254807410071555978883907335451518132270),(1883,85740337672991149815894041539738198044),(301,104089965538314596160159458524585009235264177274705389604330496045),(2252,512567628901429691547866734622),(22,34896986958490822679429481748452999861304358846523),(1150,285876117520940245045802753027861235737668345240330271),(2509,2832491387707568273224102925048912986411212831),(50,4421879764219876734855067889786911),(2296,1015352567623007488006317764770825208491824297779789250431835977922768399338266655)]
noncomputable def s17 := ReplayFast.carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s16,ReplayFast.get4 s16 0) p16).1 a16 = true := by
  simp only [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : ReplayFast.Good4 f s16) : ReplayFast.Good4 f s17 := ReplayFast.splice4 h ok16

def p17 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 113934588479346601 118301002362987314 69317596092115186 59604149589714514) (.w4 354315665827111982 37937225120916451 276064664636686338 264836984332822846)) (.seq (.w4 264977597500296573 121359453928890141 264946875381000418 113513208938700134) (.w4 199780345860008254 319835698411676642 98870342675271510 60027474449729202))) (.seq (.seq (.w4 59182959451113126 143626187043309198 248762618255974626 365146942148775078) (.w4 67635176078380322 323248771432384162 350087399390780669 124488035900263202)) (.seq (.w4 119145607902990046 371095055056440610 129973499358420621 125471561836078814) (.w4 94930891302964486 79588959034187111 133922661609705066 113226206583922462)))) (.seq (.seq (.seq (.w4 107736349129903394 60309031030294178 59885633188333230 113930593968006190) (.w4 133922958065048935 371062469276540702 319835698606711898 59604149629029366)) (.seq (.w4 96195909445552890 93244545358300842 345168635243202194 143211649473521802) (.w4 298437441368428530 353718357370414934 129830928057303470 237926445842762894))) (.seq (.seq (.w4 326444764050953106 118292755992749218 59322666209578838 149394662863473550) (.w4 211071634530044730 148132917595545833 216243170237023318 42439059437454586)) (.seq (.w4 115759236425257658 137856585601458490 59746351848427346 31745342516168350) (.seq (.w4 57356966860752046 214716481473854 298437479857072438 174132606363176198) (.w4 121386421119950174 57350816611635898 31747081844755774 138137454851729718)))))) (.seq (.seq (.seq (.seq (.w4 298437441201841198 371485024215076006 123356543844948758 128430408042090150) (.w4 115765885142893098 276623358229284894 129830795042816894 186269667303429634)) (.seq (.w4 80160069296393298 92679847426074194 104077260349966258 59885633188339974) (.w4 296186427391807638 248762618240371990 59745127646301350 211039405292848798))) (.seq (.seq (.w4 118301002550551522 319694965442291954 287176560835989059 125473576421892046) (.w4 2187961577578194 265223505590815138 107738762950156062 60309031030294178)) (.seq (.w4 59885633188333230 59041182485648814 199749775397692462 59183586532984742) (.w4 59744951509517966 143626994479203998 68893253437654951 89297938695130266)))) (.seq (.seq (.seq (.w4 276060545783761106 11058697084669010 136585799056168898 211039783193480570) (.w4 113934588479343842 345168450802361138 73959613948825430 325879473261054410)) (.seq (.w4 118301002362981638 117876685390031090 144582260730568994 140252141245795642) (.w4 12174697178015498 316313717863812778 276064252194136926 62418852133148718))) (.seq (.seq (.w4 64250879063035618 118995365378721974 323204507481998634 353425687285014) (.w4 190070515708003762 39199906916540650 129130603402831974 316316595486526862)) (.seq (.w4 114917556048956282 276056641405518302 138137454819350574 59041182642933586) (.seq (.w4 118998109904111394 323204507481998634 195418424308337942 94929254869961338) (.w4 319837197593938746 162626107692262270 118300963711682166 94370449639279502))))))) (.seq (.seq (.seq (.seq (.seq (.w4 101122782394255010 319694965455792406 51721029263730791 171207161027953926) (.w4 143210339526711510 1900417895964898 217799688000183270 298437441171165014)) (.seq (.w4 28360023501121366 118301002553041714 51585062424127730 52993738668999938) (.w4 156429720479668418 329681034817896966 206115379722265374 217799687809997798))) (.seq (.seq (.w4 64250879242471774 65092907338631138 149402788941203098 101123482694258662) (.w4 46517371626266914 71566917941920550 118301002553033134 17387368877238514)) (.seq (.w4 257345273025724418 326443926504410334 114771883622206782 116183218441496678) (.w4 94368701543552434 149394662863473710 46516826111283174 138002970942833446)))) (.seq (.seq (.seq (.w4 370072122829901078 365154226396013362 319837197552782626 159673485000549246) (.w4 13440445170386462 1900430883102110 84378770838199974 126318400581077430)) (.seq (.w4 345168450664078238 61856241532079958 59604149614217090 143626994283389998) (.w4 354315734522470626 317012057999609142 368806198495224702 75648876160914179))) (.seq (.seq (.w4 193732903085877174 124485815397453358 251293075592778594 84378770988007478) (.w4 262127787682374530 81418486093907746 59041182485648814 94928683626997330)) (.seq (.w4 118994411921680626 115617665658194378 87372551928874734 154325431344890349) (.seq (.w4 124485815399022658 119276797654141974 145314959286798770 97607412075401238) (.w4 59604149634271866 234118231459958934 117871857823196130 368813881940057370)))))) (.seq (.seq (.seq (.seq (.w4 370889761176363906 123639659500084006 171217147170328070 143773289673204610) (.w4 298437441368428518 40885659964745558 365153169851351846 121496863067671842)) (.seq (.w4 319835698430552170 174588751258560082 276058501389287866 364583038620208726) (.w4 118997143743041366 2182296543495466 62848379195397555 59746411806920278))) (.seq (.seq (.w4 74805172756088478 149538140541355698 19780791121971926 205558206394998446) (.w4 2187394685406938 138144378525912418 59604149634273106 101128924275352622)) (.seq (.w4 370072204216567082 354315734522471394 319696459871103114 297874550307267378) (.seq (.w4 15555154085480186 217799687809997798 120543435084335454 325881870118626178) (.w4 46517371572129766 117877510234637094 118301002585284898 120586517860002034))))) (.seq (.seq (.seq (.w4 120545513848507721 345168450802356994 155446923648672562 129977059911077914) (.w4 80153085649291446 94929396606374766 56225452417715346 21182639142536718)) (.seq (.w4 132088349972956550 321940541601161426 136455056027223950 354171801608456294) (.w4 149396372314983186 116041690637995286 62419285920909962 111713789602735955))) (.seq (.seq (.w4 51586725726724945 174589065532736770 7249078247924563 71582280123874) (.w4 117167367239443282 275504441875698586 347137860625829054 15556820385730118)) (.seq (.w4 319828517323218598 104078252507598678 81418958505052302 65092924519024894) (.seq (.w4 93244545357776538 296186431607867026 28359851634920250 319694312387060706) (.w4 175010504996358154 298718774423783150 345168394974996598 278235106))))))))
def a17 : List (Nat × Nat) := [(1882,2832466898011318797276249627684082252014526495),(1991,84415755007608313004662451831828086991),(489,527424119073590261104730308746),(2252,62569290637381554144026701),(2296,38388006936217795667910701),(2629,5152227273378024109843741911294029),(2585,35352914526025279397564990640084883392733093822510),(1216,512567629639452584580160790558),(793,1228111783495770857967537430673),(2122,8317988748924990077889730331079401047234986238950707377585738155197012021808332382267)]
noncomputable def s18 := ReplayFast.carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s17,ReplayFast.get4 s17 0) p17).1 a17 = true := by
  simp only [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : ReplayFast.Good4 f s17) : ReplayFast.Good4 f s18 := ReplayFast.splice4 h ok17

def p18 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 106330000748257577 115625791736186530 119004801476405386 304318751668118322) (.w4 327854101768511706 181625892802990994 364448842275292778 72411342739809370)) (.seq (.w4 92686169787147086 59745230714767138 99292318873224862 60309211418396306) (.w4 60027474670716590 149396424047920806 296186414506905754 117877321212431162))) (.seq (.seq (.w4 118301002585284898 368805485296034686 54537492784785527 49758113149945314) (.w4 126034262699344474 319832447242799518 61856241489880658 116038924628200758)) (.seq (.w4 67635175842585502 110981454620460706 31077556586752242 121808642144145737) (.w4 327429540086874298 174588687903556466 84378770988007478 143765305136195154)))) (.seq (.seq (.seq (.w4 118996632614277106 116038924622955818 125749407629118090 104081057163056642) (.w4 117877321212431902 59745458581086498 364449486712800926 118301002553037570)) (.seq (.w4 70898127841522 115905746445735650 281405203116792978 31034379384596630) (.w4 144754556352004526 110977194123268122 94929882218958366 78465365589959554))) (.seq (.seq (.w4 325879473261054862 28360023484473570 365153088252746238 138004362404373374) (.w4 262134384919907606 51415490672790754 177646645268382394 136445744618604874)) (.seq (.w4 295909590968898478 128567181026727578 220470603431084038 148412219162165690) (.seq (.w4 217797914107780774 138143605473479006 78469149263204174 105203757239699106) (.w4 60167116762974462 59041182485648814 60027474670724690 149396372508313254)))))) (.seq (.seq (.seq (.seq (.w4 119002585296998554 323204507481998634 354315734522471218 2192686141483146) (.w4 174552142795449214 302382918324263110 300970144772063802 80998064587083558)) (.seq (.w4 319829650993775670 60310225104080726 59182959451113134 96203151025702542) (.w4 149402788941727402 28359851634921626 298437441387832290 368806198495225686))) (.seq (.seq (.w4 81040730897851262 114920880281684853 493094665520158 55098784687652866) (.w4 217792919196861966 138145099892722014 28359851634920758 244118181512061822)) (.seq (.w4 59745892117189502 59041182496786078 116039895303654306 42862988783225938) (.w4 37929365307203986 137856585466187298 28360023501115218 174590414251531035)))) (.seq (.seq (.seq (.w4 219731964901532542 78793363886166 244114733403669698 117871857841677186) (.w4 46517371626266914 365153169851351846 363286092855184674 119841637346250806)) (.seq (.w4 244109240126082386 175292010013329630 69317428823263142 28367642801541270) (.w4 61864659878876198 317021056016124946 319688815059209494 308571382250539834))) (.seq (.seq (.w4 80997403210484206 59745458581086498 368807813366351518 125197126420565011) (.w4 345168450802355574 20062713767176319 127298216042496330 319835698417438146)) (.seq (.w4 222970988548793938 182184899882976830 298437441094359834 317012057999615830) (.seq (.w4 368806198495224702 19492745691698235 249744233178799250 319829260489397118) (.w4 105209272050716502 46522778715096722 319695068217934986 78465588789586038))))))) (.seq (.seq (.seq (.seq (.seq (.w4 118857226629482090 97604796184732226 101125110286453842 365154226396007702) (.w4 59746240278629666 108764568843912862 175579244479188513 119982666637313078)) (.seq (.w4 108720184362475174 144754496444892778 89448090676301862 319687676656159446) (.w4 137997314381521794 59746411830773942 59041182496786078 296185654503875630))) (.seq (.seq (.w4 354315734506867990 364444951219087602 125613566446962943 15558955131537002) (.w4 11619267565788182 68891067237083010 81002016021613898 345168450664081526)) (.seq (.w4 59604149595082582 325879456080661422 46517371572128982 317021055939183754) (.w4 365154226396007702 171252095318035746 62563730026337177 358530527675222230)))) (.seq (.seq (.seq (.w4 264942412931074698 97743987456675106 325879473261054586 296186414512147718) (.w4 117877510000806714 250696737588715810 222999823806170110 210896348231172098)) (.seq (.w4 6974646824009742 46517371424800822 133737021328000138 144935176992392810) (.w4 62563760062406285 59745024514393746 275250239911823006 123919700000971393))) (.seq (.seq (.w4 350088300448157270 327434165806639054 296186414482269778 144897668914678950) (.w4 59746240181904138 94930522133169822 319686624312234754 354315734522471218)) (.seq (.w4 319837197359458442 115196302723616598 275212633110026154 345168321790549670) (.seq (.w4 104077260341448534 296186427391805898 119002653976759574 113934588204746026) (.w4 59604149595081942 317016417594844206 319836754977826954 264984761251210110)))))) (.seq (.seq (.seq (.seq (.w4 230845888281248881 371483504794075398 127688509181470490 42859893126798890) (.w4 276056641405518022 319834027860103190 298437441396084566 28360023501121366)) (.seq (.w4 118301002553041714 190038880160917746 363606002086779566 143626994419835778) (.w4 354315734522470626 28359851634920758 118301002553041714 264943546762733810))) (.seq (.seq (.w4 368246924805046571 46523500224381246 87474853742583146 298437441129876682) (.w4 317014824212955942 171210631591954890 368806198495218902 345160805596596098)) (.seq (.w4 325879473261053662 87514346240937974 52988761978248149 58206047809504418) (.seq (.w4 1900430693173686 365151413043012482 143626994519182626 319686624615801058) (.w4 171210631655523466 352206178628640106 138141930178158246 319694879239374122))))) (.seq (.seq (.seq (.w4 113938251895613578 77173292897026 53980263570938634 39197153637368542) (.w4 40887872032018214 205689035606629131 205726981669847774 9504648947503489)) (.seq (.w4 205696281238634502 177825143098248414 59041182642933590 136869026399849518) (.w4 350757818944651706 295199542640445754 59745754690160862 60167116762973854))) (.seq (.seq (.w4 123191193066081506 220840784762346 276623353984911390 57776696904984286) (.w4 350791516324694498 186270491936888322 319829350570855506 104077767211689554)) (.seq (.w4 66218807245474862 96203150759233170 115626659319842474 101124272831664278) (.seq (.w4 137996717553424894 368805485296688410 42859893148421322 28362201049530566) (.w4 319685679394784554 196827401270106891 90987076437216806 91028475321977314))))))))
def a18 : List (Nat × Nat) := [(174,7626800067922752086707510505300021),(567,64306576922159462201755571635675799709),(1734,2308399382855654144684845485007928176859627532),(2591,337593342215030748214815220609905494597709),(1216,62569290637381552331923486),(284,2535563673064079493594762119995403),(1882,62569290727472239328632909),(1461,222155570258871859611088145252024420962097462297769076020769783839),(1730,2372478964595948553331497134611455577463815650350198939659),(646,2380882284996973229173733369873419900867236514694325458703177157788455914403083322416829377270203448645861390)]
noncomputable def s19 := ReplayFast.carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s18,ReplayFast.get4 s18 0) p18).1 a18 = true := by
  simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : ReplayFast.Good4 f s18) : ReplayFast.Good4 f s19 := ReplayFast.splice4 h ok18

def p19 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 267481339820706329 350092944221081022 127300444964982802 243555945377108898) (.w4 15551705104061282 138144378525909046 66220164457105330 65092890158238470)) (.seq (.w4 96203150759495322 149538140541093546 296186427391283190 28360023501114170) (.w4 298437441387832290 171210631591961470 354310237194620118 325879473261053826))) (.seq (.seq (.w4 368805034307423458 181343978783087978 145035795131344098 181631691007134994) (.w4 9221945687087526 226242159099314482 80157432316373310 137997323140663946)) (.seq (.w4 88175212656003658 59183144008353442 59322666052683406 149538140593005614) (.w4 101123482694258662 46517371626266914 365153169851351846 116043284320161058)))) (.seq (.seq (.seq (.w4 56224872711691626 11056364843376610 1904171716382190 273104577310133631) (.w4 59745892098049690 199046328472372894 92007960001185250 364722964203243005)) (.seq (.w4 244109175863313934 273104633142250038 87190380990106706 40041123361915358) (.w4 319826000284025030 59041182496786890 40885659964738822 117877321212429094))) (.seq (.seq (.w4 243548326283125026 171210631591959914 368806198495218902 325879473261053826) (.w4 317056910629740770 276063114148777285 264945754333979442 117872871431412638)) (.seq (.w4 319835698581545250 67628578995119698 115625791736186530 171253594028320906) (.seq (.w4 255656702121024549 53276872650725378 264662174955536942 56365774271882530) (.w4 211108422157758 135330423057882654 138004362404374358 262127693137380122)))))) (.seq (.seq (.seq (.seq (.w4 15551550572798850 19644107963474814 62279093891147995 367968701101705430) (.w4 235852101370976814 322508022702081457 114920450694784598 51722747416484506)) (.seq (.w4 271271515247412206 137856499800802134 60027474670718802 319686057680111270) (.w4 319833941789836926 241718352401177243 302807243917034318 326023552311827098))) (.seq (.seq (.w4 146864102574985346 139545482662317326 136867265422105134 109707266745772274) (.w4 60027474449204898 59464447435933350 58486182455871126 139586164633702142)) (.seq (.w4 302800835835537721 361793065258986 216244510289238058 147149391549113942) (.w4 118299615110831782 78465361102186738 96195892265159726 93670795092625066)))) (.seq (.seq (.seq (.w4 135039404691097242 162450505765821722 225254097736633582 217513269335492330) (.w4 253404434306377302 16683828631634478 45107939434894178 13440960597918738)) (.seq (.w4 53129318985302018 138004362404368134 135039404741296922 46095846323854618) (.w4 319685262908654014 302801076600472027 78464652378052650 98869904543910958))) (.seq (.seq (.w4 60027474449729202 323066650995164838 214587314865094 19633788345982610) (.w4 1900465236682326 27939250044340002 319833941789836926 355436785344384950)) (.seq (.w4 354308437318634758 77064308587962010 171210682955400866 325888909358737546) (.seq (.w4 352574954644350 50314414469224086 90005092111680246 59745230929990430) (.w4 126596899394750110 355154798462075734 122830427627259902 62282981076313137))))))) (.seq (.seq (.seq (.seq (.seq (.w4 59745458357995734 59322666052683422 251961931886699566 217661063462061382) (.w4 27938012816674210 139541698718926462 59322666074711926 345168721344276310)) (.seq (.w4 115617665658194062 368806198495224878 276061048163607422 319831167233098202) (.w4 33534455162019098 17382112900749302 29773355393548670 135325329520263726))) (.seq (.seq (.w4 16685817085365666 135039404765807038 137997323172783990 59464447435934982) (.w4 345168721344267926 325879473261054094 365147487340399830 126603127137307938)) (.seq (.w4 139584403750851330 276060713305709101 354316387450561506 59469588335372530) (.w4 59604149605172886 319686624311840006 118153950310925942 282817821966541186)))) (.seq (.seq (.seq (.w4 262123630077482742 59746239991187122 245206201629869726 131385229389009526) (.w4 47788836342663686 62279944294701150 345300520893090006 146301105560688746)) (.seq (.w4 37090639893172278 45670777459900922 492600554357830 54537458268831746) (.w4 141512023479363366 186830263533902382 138143600968929026 100982324096339790))) (.seq (.seq (.w4 275636207098596090 59745415622894718 365146942157031070 126597444895575330) (.w4 139584403750851330 90287473462158385 113091005383385502 349099561089700230)) (.seq (.w4 355433001561032318 270431209316884134 20336943216010934 139544906935764022) (.seq (.w4 78465365598473742 59604149634271374 117306524108655278 327577037860441302) (.w4 325879464670857830 171216915021759258 368806198495223066 116467887794791294)))))) (.seq (.seq (.seq (.seq (.w4 101411202535719862 114920450694784598 58480015202915014 15551705189915510) (.w4 135327519917670454 118300392376576318 100982324151920882 60309031030294178)) (.seq (.w4 59322666052683438 59885633188339974 319686057459394390 319830016091816254) (.w4 254112162334088474 165690964047630086 90145915499387830 345302797241622246))) (.seq (.seq (.w4 58487767379804718 345168450835648254 100982324267395314 60167116757470254) (.w4 59322666052691038 261560963856007962 59604149623131302 55356359560596742)) (.seq (.w4 305340742053331926 1907711002349314 141512457465963394 149224677963661758) (.seq (.w4 72698272267179582 322784524169718082 5710406106418950 80919662363822) (.w4 244957723914739722 352202134029672970 145878862845120594 15699984772173882))))) (.seq (.seq (.seq (.w4 354317160627504414 59465795879250162 95634299530315414 59182959324759714) (.w4 319686057459385998 319830016091816254 213999774559345946 248753852230477502)) (.seq (.w4 319689278705568934 262127787902182274 325879473261053826 368806198495218902) (.w4 133535225643869310 53274424409266433 103520499487547762 111395055673090698))) (.seq (.seq (.w4 277186608632106222 283942296181474178 319835698431727570 100982324267394902) (.w4 96618104730225502 59182959451114414 118301002364552846 59322666052691038)) (.seq (.w4 98878619283038538 116048004201776818 345303501799753958 183461264578941698) (.seq (.w4 86908648433458434 89444186748167338 104077436456864850 59604149634271202) (.w4 168272990 0 0 0))))))))
def a19 : List (Nat × Nat) := [(1940,64306597147609315460606487557081104528),(653,10425468053326155240608251852963866),(1216,7637852861008490274893),(2614,425884018422356966088835981357),(1451,64306576937016254236373073942826705041),(948,7379562415179537588301),(2210,42207045778946932130513764738539298822),(1283,22800805996857355155722511117433148877495995024098710485286942)]
noncomputable def s20 := ReplayFast.carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s19,ReplayFast.get4 s19 0) p19).1 a19 = true := by
  simp only [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : ReplayFast.Good4 f s19) : ReplayFast.Good4 f s20 := ReplayFast.splice4 h ok19

def p20 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 59322666052686861 60309031280910666 180673960740325038 214140723615434005) (.w4 47503220952466434 319689381944559078 345310682751772810 93670795162886022)) (.seq (.w4 105204221095904922 98878116744989958 195281264525641394 325879456080661082) (.w4 311145162854180434 27515040120767221 40322559577106238 39337457524480182))) (.seq (.seq (.w4 147004797298999658 253687747338899510 31604025182331530 180640696114945926) (.w4 334746326135407022 354316383058200806 104079583982587734 59604149627456310)) (.seq (.w4 93244545400507066 115619426594129554 327577759219001482 299843029325122150) (.w4 60309031296246910 133493049209063086 262133332534431246 86915975532553515)))) (.seq (.seq (.seq (.w4 135181757201714394 262127701950009358 115617665658194894 71711100010796095) (.w4 330251204568091046 303791955667264570 69322969136564718 109708048359950518)) (.seq (.w4 327568340301712122 275636181328005734 365146941925303422 126597444895575330) (.w4 171215154258709866 61864659851220006 303826998039348898 135181009811346697))) (.seq (.seq (.w4 117024473588501978 59604149632441626 189540014236437082 345304790130429697) (.w4 355865539250556378 46097310813327442 297594983521914806 2182588846116614)) (.seq (.w4 319689068433968490 92683635788555138 96618104730225614 59182959451114414) (.seq (.w4 365146941962782350 93670795380329762 328701554536941210 60309031296242434) (.w4 334783374505215662 262127701937301301 163331165218639110 19211747674104290)))))) (.seq (.seq (.seq (.seq (.w4 211396154818958 262127748923989426 31465512392658086 230845059466731190) (.w4 276067920185852166 350088309840478574 119143490373232214 118299619573573430)) (.seq (.w4 262127783405889778 105204221142829966 195275101247703802 345160491985341018) (.w4 59322666052691038 97745662682402018 354310206845290146 118157579667606674))) (.seq (.seq (.w4 1906624295406830 262134827345055538 59604149626145678 141513380695968506) (.w4 141547697726227742 345303235499200257 283798595146557190 189507346917171070)) (.seq (.w4 135328177026434534 138144657698792318 59746308898754382 195276475671053982) (.w4 117306498338064986 59464447435934934 353183173119641238 328701554606023978)))) (.seq (.seq (.seq (.w4 60167116757476946 368806198495220482 180359645156451374 103519782392237010) (.w4 104077488020329406 59746411832871582 59041182485644958 59322666052691038)) (.seq (.w4 60167116757475658 219870060790484282 212285238221542 116750171423572514) (.w4 151085299678118254 350088309840480926 353183675803706966 319835698411145446))) (.seq (.seq (.w4 104083372143742806 59464447435934766 345168721366812310 116039895303654138) (.w4 365146942085205714 261562686183640354 59746046973381798 354310207093278366)) (.seq (.w4 31746020242854658 301681627585776958 11058697147713746 353184414292449218) (.seq (.w4 133499723390852362 365148638671742046 345168450802355462 262134827133773654) (.w4 59746411830774490 60167116757468830 325879464670857830 285771758771932423))))))) (.seq (.seq (.seq (.seq (.seq (.w4 195140557061293546 4996329120268890 38215491618675234 50033751527326646) (.w4 22730137343165506 271278490274304078 135467776193660310 118996606847093626)) (.seq (.w4 60309031071715150 113224162027046574 15551550572792458 216245579689960318) (.w4 137996717362187454 316311256755674394 203580790813427490 62559632548235446))) (.seq (.seq (.w4 161366785639129950 345169503047454694 117314641595926162 159675258685727618) (.w4 228768789605844494 46515348419973774 319690129002270478 325879456080668242)) (.seq (.w4 30051630895402982 216246731011071758 354315734522465470 262127783620709666) (.w4 118292919317725891 54540649639876291 167132748891361358 127017002776462938)))) (.seq (.seq (.seq (.w4 216243909093299906 118299615087757526 59746240179277650 101123482721912478) (.w4 368805485520560418 319834478562971442 22453282666548486 5562603277189342)) (.seq (.w4 138138833456535258 30047511771942734 4046449754571310 219765399856420005) (.w4 117167947232125758 145315367459033462 260303118124911922 17385969635888446))) (.seq (.seq (.w4 46518002656546574 367965166473907482 161357435337900590 137997314381522514) (.w4 107736349129907482 59604149629028986 296186427391288366 354315734506867990)) (.seq (.w4 368805485296026394 30057209796558902 24843746847825678 260722689263573707) (.seq (.w4 127015830485798058 229473894380142594 186410640898205914 345159607190100682) (.w4 298437441221110002 319834478561011542 15551550550772998 161359409851769726)))))) (.seq (.seq (.seq (.seq (.w4 84237723155926802 272966511327514378 318565517684973786 78466073996234334) (.w4 104782270624106146 93244545358562994 149538140540307090 57214660837344086)) (.seq (.w4 79593305403098410 24144809515617782 54535787475568198 216243153046930678) (.w4 226242305301878886 276061069639360094 319688101979292354 137856585464620626))) (.seq (.seq (.w4 59041182642933586 297450500613278606 325879481851251374 101123482694258662) (.w4 279727013397995810 128107058020164482 160233764410827466 271271510968575266)) (.seq (.w4 105212527805277054 195275101247703970 345160491985341018 59885633188339974) (.w4 149538140594578478 24182476483136790 13159730736075209 24144423086788154)))) (.seq (.seq (.seq (.w4 319835698386767490 104782270912072994 93244545358562994 297459215101265554) (.w4 325879481851251374 117872210039475462 16783683476988194 135601989570333022)) (.seq (.w4 349384626788827822 69322973440836162 298437441368427782 345164228577797974) (.w4 325879473261053662 30057209796558902 121246147340702583 71402009330614))) (.seq (.seq (.w4 160800859101661190 331369386413591650 368813121805683334 143210339453306514) (.w4 354315734522470626 319685679520482074 117314457117852502 222998771725538167)) (.seq (.w4 199780346116898818 248757163863117242 59041182426796918 325879473261053826) (.seq (.w4 354315734522470626 319834478561004758 15555669342096646 84372636607161214) (.w4 119278416679994666 135745188040615114 1900430849943314 163292754))))))))
def a20 : List (Nat × Nat) := [(1283,2843673081240007801881881994317158864034807838),(91,1784209356242346436961078131356531716314497035),(679,19435470298568199331353317751459014070946973366391398556999834),(833,900814492735905869),(1456,1228112992421590487442266914992),(1714,735052120162995210631295003087358143299614),(176,42207187820193085360300302578477391902),(171,104502245617079924994951963432051126786080268964256188740013473804),(1245,87529549187415462499808517298283479612480965910642696007462061500850025775115)]
noncomputable def s21 := ReplayFast.carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s20,ReplayFast.get4 s20 0) p20).1 a20 = true := by
  simp only [s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : ReplayFast.Good4 f s20) : ReplayFast.Good4 f s21 := ReplayFast.splice4 h ok20

def p21 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 117877591657621745 279716610987204898 24849922822185858 77478403562443639) (.w4 328131582317103266 16824226679033018 305896742830014802 2182052017672598)) (.seq (.w4 319829891622569722 59745458306090642 60167116735055518 296186607755797550) (.w4 145875259574782778 354315734522469982 70899175859070 137856581196521822))) (.seq (.seq (.w4 20340270550454354 114072022972568450 119278416702539310 158402936113007310) (.w4 59041182720271234 296186414482269230 319693552269465886 33855365669522722)) (.seq (.w4 56515273477391886 117874353130504202 222577255139451170 147004513636126806) (.w4 123641364777177495 119697854794371350 319835698453224350 59745127593608850)))) (.seq (.seq (.seq (.w4 354315665996711582 3452524629134550 137997598000611330 160762231270215502) (.w4 153899336267664554 351918232246878786 300544908533502358 145878862845775958)) (.seq (.w4 319685963024113318 137856585697928786 325879456080662354 279726570962227174) (.w4 171594941921960834 319131482718276846 114631158931725990 135461599999628130))) (.seq (.seq (.w4 372050290262605886 297880615881874982 367968039702824698 276482934165931306) (.w4 24843802571906846 319835698566202138 78465361101918038 59746411821730806)) (.seq (.w4 74805172756088478 60027474449729202 59182959451113126 117315230254958222) (.seq (.w4 143204781849907350 101123482694258674 24886606358585634 94937157698916557) (.w4 170647290661766946 89159116682889426 59745458433888282 111399173561484958)))))) (.seq (.seq (.seq (.seq (.w4 24565126819188022 148412219116160442 271278490400391170 131528213065962414) (.w4 84377452295296666 216245068700127382 262127783387401406 46517882580176058)) (.seq (.w4 116044362139763494 91832471895442299 326164457248069830 135463386719784506) (.w4 119276758841625470 149537191425016698 196261925845403858 135601435509591826))) (.seq (.seq (.w4 128107255587477230 174588013379390210 238620942046004818 226244684471664642) (.w4 31322515874320470 178670379711398694 135745926868697150 114635110364681734)) (.seq (.w4 62845277965587186 276768708420896978 319685962968930030 137856585464619906) (.w4 107736941866585938 59604149634272142 104780861874441134 297450517793671246)))) (.seq (.seq (.seq (.w4 325879481851251374 101123482694257926 24886606358585634 237919483716769885) (.w4 114773850616042774 90848443232880282 156573352844921466 149394662863473370)) (.seq (.w4 24144148043303447 360077463221376938 368813121727041118 143772451890726834) (.w4 113934588454178802 59745127868599510 8092463865988766 27944115937280494))) (.seq (.seq (.w4 117314457117852498 24840379593327034 176312292462864379 308324417440386849) (.w4 199080158886435257 176283112339998298 318565904300447430 118293361582606066)) (.seq (.w4 64254662939316046 117869465471880078 33851542893562682 29907569062248450) (.seq (.w4 242394548526055866 118857342392539578 111256465894612910 107738754367300074) (.w4 143210339453830818 29915823863439586 148559213570133810 267475842194675010))))))) (.seq (.seq (.seq (.seq (.seq (.w4 319834384063998170 15551550689447766 148696227166921598 52707935478684006) (.w4 360086272367464042 29916661400675922 6976261706288946 319834478664554498)) (.seq (.w4 298437441115720966 138004362404374358 33852585743850778 91972272964173826) (.w4 176277872545828646 62567535423329990 360080830485825750 64247138034585458))) (.seq (.seq (.w4 325879473261054862 354315734506867990 279716671084495642 94928194066654082) (.w4 114075135949777138 355986225828314 231021946601538738 276061074007988326)) (.seq (.w4 137997323164264442 143210339453306514 354315734522470626 117314457117852498) (.w4 360123303379403458 253402707754554617 33848742537273110 15551705149800450)))) (.seq (.seq (.seq (.w4 27944390943510322 92008900434658130 300549779023267341 276061069639358750) (.w4 135460594952636982 114495927723167386 129410549405000542 280282846303955162)) (.seq (.w4 319688102089922134 137997314381516066 59746240035489974 60167116757468830) (.w4 195275092657506990 325879456080661082 117876685390030418 368813401093245754))) (.seq (.seq (.w4 117314457117852354 228773325170321403 121387692225010410 136871453285226498) (.w4 262127783405620514 120970011224900434 117876182768232674 360086620305301794)) (.seq (.w4 325888187803313026 42298664495458546 351918335464773918 279716671122122978) (.seq (.w4 138145100080423806 117871226656329554 29942659039306018 56788210267266509) (.w4 16819214379320406 492600537322338 27655764734050898 253117186703426318)))))) (.seq (.seq (.seq (.seq (.w4 118299619305391578 262127783405627634 136868072904789206 6976261706285110) (.w4 148271460148609927 267471603070603702 198232701600210614 135748452370288666)) (.seq (.w4 136867682025931654 137997322952975230 59746240008232218 24843643580515998) (.w4 329963179724704914 149403656747289402 206535844360168494 7011450386713826))) (.seq (.seq (.w4 119276544102172293 356703526781202 71728152118922 300551613023585410) (.w4 276061069639358750 135601989543461062 138137455038506146 117314641669459790)) (.seq (.w4 298436930101252246 206533022566655830 7011450386713826 139686211554580017) (.seq (.w4 232005751708778722 10344272094626234 6404416989765330 157977832833847171) (.w4 276061074007990622 211396290088834 277605556927797982 120967683026911526))))) (.seq (.seq (.seq (.w4 116044362019964838 24843643702412114 345168450802355414 67628574498557782) (.w4 117314641596450466 354315734522470626 40602767745647299 15277686383772142)) (.seq (.w4 28782236099478062 62428106868490294 101128322970095198 75226474671539951) (.w4 260157089132120466 51588237342084538 50318181130109890 121812168297618974))) (.seq (.seq (.w4 359800768534875646 318561678066127218 57212127700256498 161359411019845110) (.w4 250308222315337302 262127783387402034 59746240008226594 93244545378354846)) (.seq (.w4 101123482473399954 62455157518566194 137997314306153085 225923778646836354) (.seq (.w4 198514039216865346 132649225581303186 201191602562113202 38352131810731266) (.w4 147150216182824962 62454165532774482 0 0))))))))
def a21 : List (Nat × Nat) := [(1075,7849889274744161762592107485454481),(1269,153542914269591616054010049),(645,35352903375652680051151018254103546087612546687038),(1252,1228111783495770867314392899729),(992,212360125861752919519680162174614032752651),(176,7637852861008490111035),(1778,283135700737547288826418145567187576946699),(1146,314474552895323690803411779591),(443,1361875566322029684083103303709391275543985758621402048707016518719213550947413940202953590351940378568212169406957092868)]
noncomputable def s22 := ReplayFast.carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s21,ReplayFast.get4 s21 0) p21).1 a21 = true := by
  simp only [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : ReplayFast.Good4 f s21) : ReplayFast.Good4 f s22 := ReplayFast.splice4 h ok21

def p22 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 137856585464612589 59041182642933586 59604149598227066 28782235965137966) (.w4 135426816143068306 318562944931008858 118293907089860626 118995365378722702)) (.seq (.w4 322335048311578382 111536695120567258 42292648335053274 271279886138674434) (.w4 59041182427579994 325879473261054698 296186431686248418 216243209137890898))) (.seq (.seq (.w4 360221056835066826 117877402625049282 368806198485131554 371725136556789586) (.w4 132085622597419310 157144385943702750 62568798025226334 129975135754062038)) (.seq (.w4 250312637670950954 59604149605178650 113226395425645614 279717925023320714) (.w4 143201152573450238 354315734688534518 319836476038253830 30616817410351998)))) (.seq (.seq (.seq (.w4 115906180081162071 62563300467084606 133211861763033302 210202453489684078) (.w4 357979099693514 71728108865038 300551613012056574 147004797186150890)) (.seq (.w4 250310047754293310 138144378294176934 78469149263204174 297450500613278442) (.w4 325879481851251374 296186427391283190 354315734506867990 279716636470349110))) (.seq (.seq (.w4 360227357572932482 71048502319317698 11473857239518985 177684890909215030) (.w4 130685836881103250 128149912324614346 358671853526781106 129410459235845882)) (.seq (.w4 59604149605175122 60308296611203130 59182959451113134 149544115088328334) (.seq (.w4 101123482694258678 46517371626266914 368806198490628914 117314456880484026) (.w4 235069250165736002 137997322857029294 368665992334508086 177683538028463706)))))) (.seq (.seq (.seq (.seq (.w4 276482843993375298 325879473261055022 354315734506867990 319834478561789226) (.w4 118290617359863046 319685262847322354 33286020493904115 358811027797122034)) (.seq (.w4 120404621644598594 28782235965137794 118300851984737150 368813121951042658) (.w4 122344002140966058 118997603116851694 262131185049833155 49336629937669722))) (.seq (.seq (.w4 184437494377546702 121671379357083850 262127783575096766 319685825423675186) (.w4 41313730852725715 79168326966649810 89590357134485542 62846639522779170)) (.seq (.w4 88174916309813430 28782235966180154 20340623754592310 345168802795823998) (.w4 368806198490629722 122058644744375574 132930339591102958 78470910313562690)))) (.seq (.seq (.seq (.w4 319685262892010774 111538069777090138 114078989595256010 209882719897978874) (.w4 160796061759252614 59604149853555406 143210339453306514 354315734522470626)) (.seq (.w4 279719368049371134 1902123013055362 368805047192200062 11477675295939811) (.w4 59745127603178666 143626994479203998 251712625360152711 86205484977560238))) (.seq (.seq (.w4 125619420486510670 30473512596346666 76642701639486686 119697854634462710) (.w4 137994853478895106 88174100266027190 59041182485648814 101123482694258678)) (.seq (.w4 46517371626266914 117314457117852466 368806198178293758 61864659605591078) (.seq (.w4 1909901145081506 305615223965983614 125471634945804294 368524753347088858) (.w4 133208653659704014 201192179178737182 345168446284696198 143210339453306514))))))) (.seq (.seq (.seq (.seq (.seq (.w4 354315734522470626 118290617359863094 117314457117862130 194010296748705762) (.w4 170223012473537222 160795984313781622 94789037126127934 120967545697672826)) (.seq (.w4 33855034915493890 57218067565969902 262127783598687086 98307530115450514) (.w4 143210339453830818 298436930101256418 319834478561797974 24851159961242886))) (.seq (.seq (.w4 80574379237903650 326168004914873947 77759826769546086 78465730481033750) (.w4 59746411827104126 60167116735055518 106188773667967130 293932259983854070)) (.seq (.w4 363179456066029854 73679539185456138 69317025029493710 73959613942139062) (.w4 60589307711261742 104780861874440026 96203150760281778 143773289407514282)))) (.seq (.seq (.seq (.w4 76634648619323378 135744045838306250 361592050159521374 89722405937814414) (.w4 129412263110052810 88174100266028730 28784448093495586 360227357761543950)) (.seq (.w4 345164228895247650 325879473261053662 920138904406519 371723684857840354) (.w4 132083058652680326 262124364603004298 138142316653904450 72979956546637422))) (.seq (.seq (.w4 59745127603178658 143626994479203998 165862667269081115 240316942921567538) (.w4 72976216906728598 85500418648378806 296186414455129986 61859664603319098)) (.seq (.w4 1904133004002978 201188304911534210 28781437156919798 117871256753079594) (.seq (.w4 10916911695733026 80575689119966994 325888187803305954 319826700402501874) (.w4 193586131109185995 125475126686454382 99716279444244506 128573829683413730)))))) (.seq (.seq (.seq (.seq (.w4 117168539781243242 57919264018075430 129973409187958078 89723041674366666) (.w4 10915627336014222 113928743055589954 138138021678221554 104078428599552182)) (.seq (.w4 195275101247703118 297450483432884826 149394671453670062 117876685390024858) (.w4 46524552759544634 117314457117852466 118290617359868798 345160857171470578))) (.seq (.seq (.w4 325879473261053662 124906571948788511 97324879186726586 10918294453684086) (.w4 224975912721517738 161366269967139394 181484047360528438 319834478561789922)) (.seq (.w4 137997314381522514 61856241458546322 117314641596450466 298437441368428518) (.seq (.w4 24851159706838870 71047003609042210 223708875663809837 253401861536547534) (.w4 45107939322565638 271275320588437898 122935933402153090 128144891501154058))))) (.seq (.seq (.seq (.w4 92683635586960674 59604149629028274 116044362147374126 23407343162429234) (.w4 211529333670566 131523316881231058 151647124122048726 180359079310337898)) (.seq (.w4 235105786188858170 114490541887266106 137997314359108458 81418898378394186) (.w4 59041182485648814 60027474670724690 296186431692015270 360219021026331926))) (.seq (.seq (.w4 361064472447880482 15270075597266614 129416566626001790 59604149605181510) (.w4 132655895633011758 116044362356949698 319026462151870434 280983561622855609)) (.seq (.w4 74850576696386 32308988404899758 117876685389634842 113226919637353770) (.seq (.w4 276764486618778250 362754825472511794 325879473261054134 24844215031374114) (.w4 297117938 0 0 0))))))))
def a22 : List (Nat × Nat) := [(2564,2372483456338732766032098014422642426416821078814875926574),(1493,411110615214664171317219042583397382864906),(1262,28580592672079448012191325458196996107),(1772,21104029924948409323334738054968647692),(2593,296761618707319265625422298671074689400849),(184,196015438626414422946830455502120058732550),(518,557138911994614751457952497802),(504,7637852872005888589901),(2266,167635610189976808861116945392512425634363271947853835)]
noncomputable def s23 := ReplayFast.carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s22,ReplayFast.get4 s22 0) p22).1 a22 = true := by
  simp only [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : ReplayFast.Good4 f s22) : ReplayFast.Good4 f s23 := ReplayFast.splice4 h ok22

def p23 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 71005604268155753 319026458045517062 7958748398026981 41307344043838634) (.w4 207382755849213454 135744694182939594 319685262795416426 92677437875889746)) (.seq (.w4 276623143617891374 362759322417696350 325879473261054134 206536312498102562) (.w4 116049314408628930 236192748997380066 114072040133042646 42299292704904398))) (.seq (.seq (.w4 138142286707360662 39056012376080658 232112671732596754 124908096660638890) (.w4 106192763699795474 44829032640481750 219761590250046526 147004797186154846)) (.seq (.w4 129408178781884474 94938506510147258 138144378525781138 59188113358524238) (.w4 109707266703558286 149402788941465250 354315734506867990 132656337846872062)))) (.seq (.seq (.seq (.w4 24842333613790958 191159522977588098 116046505459648250 10351775390271227) (.w4 59745127603178666 10382866845730462 9081701957966825 295901550671238062)) (.seq (.w4 119137760849497754 262127783387404290 194045353462795870 153900431417611121) (.w4 326159741297174378 72835402058501690 85922339258436766 69321212689321122))) (.seq (.seq (.w4 59041182496786306 60167116735056802 59885633188339974 360221198619840662) (.w4 138142316749851938 181484682817110310 143624494826195530 88315151483211766)) (.seq (.w4 78461907943360642 79456257228867234 117308237937053278 298436930057610114) (.seq (.w4 161463509441914710 53551827855148030 7951915274797058 124905781515452594) (.w4 211691427693866 236516176238811866 113646125319913906 136867398615763154)))))) (.seq (.seq (.seq (.seq (.w4 360221198609092430 277614451801132322 132647000487432022 368804982957343426) (.w4 345161518596427118 325879473261053662 143624773785687790 354310207065624566)) (.seq (.w4 208647235986629506 32159128242556570 276063590862881686 101123482716143794) (.w4 62839604359405266 78470257259384506 92681174554978546 59604149589714514))) (.seq (.seq (.w4 71005604268155950 117313735436734450 81100170162415446 355018743524559186) (.w4 29066103250553054 276062006050360538 301956230507206786 88597489780332050)) (.seq (.w4 10344396646583378 120963937871929042 206536312254436390 360219020998282466) (.w4 143204777525445314 149542620414152694 354316387545452694 137997323186277666)))) (.seq (.seq (.seq (.w4 59746411791452342 98870570277209758 93662634655157154 93244545357776538) (.w4 345168635243202194 68196939301227782 327435862112668386 79592992010346882)) (.seq (.w4 98871261757769450 59464447186896562 72553076603029142 297451681955386558) (.w4 60027474737178454 59746145767327398 127967523316893342 30753583179700034))) (.seq (.seq (.w4 64257201444815406 111538589159460606 301398486161624382 319688106117112214) (.w4 59041182742285602 102389604514466538 59464447186372258 60027474670716566)) (.seq (.w4 134762018797979302 345168721366813958 325879490441448186 262133332472565262) (.seq (.w4 107174735160838159 71849445165179234 275643452768461250 135181886206320002) (.w4 368806198452889598 62983026174003382 59604149631125646 195275101247703802))))))) (.seq (.seq (.seq (.seq (.seq (.w4 297450483432884826 325879481851251374 192469049039333206 120826997185384182) (.w4 119142283567237134 16784868655572566 46517371374862778 52565454255851871)) (.seq (.w4 41313786647090558 84383340682084678 2185646730190502 283517884459975234) (.w4 60309031280910666 345161535789139630 297450483432885166 354308454499027630))) (.seq (.seq (.w4 59322666052691038 28782235966186542 104783172690977662 240354206161247514) (.w4 55381118801619149 18084769401868942 136867690625040878 72553862495535166)) (.seq (.w4 328701554745740602 195275101247703802 59183324662925914 60027474670716558) (.w4 93670795366827686 119003491456452250 192468271370929450 117312696018341622)))) (.seq (.seq (.seq (.w4 240351779444302722 11474359808501965 276064209329262866 118994965917932206) (.w4 2185642413330262 319687418967294530 98878116744994682 93244545358562994)) (.seq (.w4 59041182496794194 319829522268231006 59885633188339974 104789056861054806) (.w4 325879464670857830 288722959819905711 15137391301303234 135180279589176150))) (.seq (.seq (.w4 118298511398086654 195276475709729010 297450483432884826 354308454499027630) (.w4 59322666052691038 98878619283038538 2191376122316466 319687418967294530)) (.seq (.w4 262126769790457182 276028734065151238 124771417742056966 118300852057352414) (.seq (.w4 60027474670717674 2187304767260326 207527964539560830 117308809199161094) (.w4 59322666052691038 59746411851753714 72553862780094110 138137042668036994)))))) (.seq (.seq (.seq (.seq (.w4 251287887347490479 46514360845669306 153728191691686706 116749415511955594) (.w4 151085299482960946 186838205147843438 276341689807341166 110837105278002774)) (.seq (.w4 20343900850031314 126595584943783998 138145099892728702 97182411929227086) (.w4 59746411832871734 59041182496786078 59885633188339974 59464447435941718))) (.seq (.seq (.w4 262127684672226966 328701554779557126 60309031296240546 276024366089045678) (.w4 120823466938015238 360221727009089550 138145099892728702 134762018789467262)) (.seq (.w4 319829522386848674 26110709536492234 280002998303171534 74897925669826) (.w4 137997314505513318 271307636030381338 136875485989775153 117031258652515610)))) (.seq (.seq (.seq (.w4 72604325448418 161366729746353626 322504131679033494 186973359062585086) (.w4 170507107231141638 79595547517198022 138145099892722318 97745185825951566)) (.seq (.w4 60167116757470094 297450492023081574 354308454499027630 28782235945864358) (.w4 262127684672234366 118999248271379718 345161888100720002 325879473261054774))) (.seq (.seq (.w4 10908098325159659 276060172074779503 116468546172165854 301111019633578174) (.w4 135322477434839054 2182051702440814 28786518197079402 118299615228398902)) (.seq (.w4 104079583982856434 59746411832871734 59041182496786078 59885633188339974) (.seq (.w4 59464447435941718 262127684672226966 328701554779557126 60309031296240546) (.w4 109743022523483822 135038653043382081 172899408206171906 232889282))))))))
def a23 : List (Nat × Nat) := [(744,932355085572325453),(456,38884482914098523473438108051475005470),(599,234135538625101888535591397046932113293323),(690,900814492735741982),(219,2576175527947803863463587550994444),(779,900816144285384781),(1776,7285484537427338434366662886758617317560144912806586986180512001844190024039139713038)]
noncomputable def s24 := ReplayFast.carry4 6 s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s23,ReplayFast.get4 s23 0) p23).1 a23 = true := by
  simp only [s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : ReplayFast.Good4 f s23) : ReplayFast.Good4 f s24 := ReplayFast.splice4 h ok23

def p24 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 186979092950490049 124766019236859654 80013168668387310 368806198243697858) (.w4 100982324114295530 105203091519900510 59041182485648814 59885633188339974)) (.seq (.w4 59464447435941718 345168721366812310 325879490441448186 19637095393594534) (.w4 109715409903756158 262126769790457182 325915804631633158 17392072971328853))) (.seq (.seq (.w4 276056585881452978 2181764184480858 19633814084455786 113930345072238262) (.w4 104783172690971338 118299619573566726 117347880421501170 127019670088912549)) (.seq (.w4 194993725092471910 59181962896410458 371344369316207522 222579973612178578) (.w4 101546584070099030 118296458313926870 212826611060562 331621214303496502)))) (.seq (.seq (.seq (.w4 101546661320525998 190491830733277255 127019669985101834 194998015764793046) (.w4 74522306203945410 94931651533415298 118300852039124710 143765687603103958)) (.seq (.w4 345163082071216110 228488581646853974 122479074609401110 195032457130088062) (.w4 356421453824988797 94931045997289086 2331873152374183 315050520804002954))) (.seq (.seq (.w4 103795729556771170 280421251654944538 113227868721454658 79590148541713034) (.w4 8380853508049518 117874636598345738 2330300258553014 315043588712500690)) (.seq (.w4 100284395320084198 280423300399435286 371339481588900430 74528817396254250) (.seq (.w4 41587934298441282 228493911907831790 319689596512968926 262134384963429250) (.w4 222579973612179606 360221808494448726 117308869241802018 368805017133715286)))))) (.seq (.seq (.seq (.seq (.w4 39203695062591799 131100709195546946 313358230787919578 131135790604161174) (.w4 149539807065351377 79590148541713034 133915721048040659 196262776462020239)) (.seq (.w4 313353768146867659 315046857140014734 149538140613971758 79590685412625034) (.w4 127018983038815887 143491990590787078 239467114989685662 60589440896273326))) (.seq (.seq (.w4 299709494496659098 149544836637206838 345169502910750702 371233945708332774) (.w4 8379998815587725 128845181499937094 266487793564322298 101122945760827742)) (.seq (.w4 137856585464614166 129660530440211550 114499509775837090 193270967543729466) (.seq (.w4 17385011854508802 127307063506310726 106892770373077934 367118125817602314) (.w4 170084448084628334 63967209329986538 59744470423242426 295769433233229466))))) (.seq (.seq (.seq (.w4 28223984875282634 315044267265425474 125752908027463690 319835698651401814) (.w4 149401620794118202 94930891518322518 222579973631444710 360221808494448726)) (.seq (.w4 136730956374019362 200878909433777414 200521219175940290 124203545822826821) (.w4 6829545724515702 183173373785871950 103234119597362158 115619456707660578))) (.seq (.seq (.w4 28218074908234839 183170436183264475 296046321263512714 143907678972611362) (.w4 113227868757495074 72409899497228938 211691592453214 47499995600585234)) (.seq (.w4 111399312226190622 118299473433660906 115758480488730686 146022903027532558) (.seq (.w4 15137279698341054 137997597927998338 138138017518391118 228073112346728003) (.w4 228104499889639250 86914167335360189 127019356473198622 228068606907321862))))))) (.seq (.seq (.seq (.seq (.seq (.w4 254242287771913434 114772385988028050 319688840696244534 137863182745674626) (.w4 147004762859835218 138137424803336278 118300852039127190 94229500696176882)) (.seq (.w4 100284473724176026 248896054286818378 129129735885883910 262127182106529506) (.w4 62138498203586710 136590867357272583 142639834890045082 59182066212214218))) (.seq (.seq (.w4 149395943019322274 72412334819709082 279860848840055883 101263601514783458) (.w4 90285308777926254 90321180212924566 254842853097410133 77621073552546865)) (.seq (.w4 74663628030678910 178111673417402010 89299742454778758 127019420888274274) (.w4 254807978007268870 94931999437557026 107596684338628326 93945501329990086)))) (.seq (.seq (.seq (.w4 210895244417078627 211525008556198 233562110446862354 315607298821918426) (.w4 142643670062405074 46094695062509066 295346877170779802 41033518577426758)) (.seq (.w4 261845187404955714 133915811293760978 146161497455267662 138138017518522450) (.w4 94930891336126614 202600459066246886 128566536741259118 104219556864655370))) (.seq (.seq (.w4 164314846659674666 229057235417369462 101122945726882014 137996717386435862) (.w4 149397059526925594 15131176314670226 25831622493440010 136445340899278958)) (.seq (.w4 289887870707245102 327855690924363433 150528803802943046 200062263444316206) (.seq (.w4 41025839195425186 142364269612572938 318000742381587594 65093250979402606) (.w4 63967209336279778 59463412086671034 295346645480441490 118297849928687942)))))) (.seq (.seq (.seq (.seq (.w4 136730960569634642 113227872923750230 72412966132320906 314028512767316978) (.w4 366272292087859822 72417428672678718 113233843082564594 90283560546798218)) (.seq (.w4 319694965442284806 179697843329640446 79510690011341 189088273832283306) (.w4 215402524828566670 198515980709072862 69034905664431826 299709494496659098))) (.seq (.seq (.w4 117869053193685718 80157853090778850 138003640907009218 149397059526925594) (.w4 90283560577339546 319694965442284806 179697843329640446 177971837697330057)) (.seq (.w4 94931045909072830 206361774464240446 126034262670639798 11332084460232194) (.seq (.w4 75654768820292142 75685357609487542 84661757841315289 63404547227984998) (.w4 126315351239364758 5103670043021302 5847041811743454 211525008566422))))) (.seq (.seq (.seq (.w4 270290063681192490 114069974354959138 2323420567111434 65102253297700282) (.w4 99293465731470306 92396010148267866 314620461307462942 80155430883631306)) (.seq (.w4 126315772101200978 90283560656244254 345168450802358454 262127783405627222) (.w4 147004771341767790 149397059526922326 117306592860639386 146202321101072382))) (.seq (.seq (.w4 266213985196121489 276764409119183534 319830402868518670 117308903794615890) (.w4 146194521469554838 315044649584889297 63967578947001418 59462231265051130)) (.seq (.w4 211108380477074 54537458496512202 175714351261358138 319829578111977046) (.seq (.w4 149397059526928214 117306592860639386 118301040936420490 267025348741245170) (.w4 188485025368049798 295346864286141046 254809163611048070 120298778))))))))
def a24 : List (Nat × Nat) := [(833,109962706632781),(2356,735081367113774122718288854789197936025646),(1394,8722426554447065039636106904215691),(822,777463220266303735857127178269),(1620,42014858051406648788230186),(1810,72845160126627745066647598),(2059,919018299021438867875466833369976146375658292782269222005668821827388141841326092),(1264,5172640919437505943920230473539708),(1038,4543772318846875636180928204111902),(2595,281787033999399831233323831004670942773278),(545,2687563784286824432890611672005665874478997550),(917,472486234357742072875717419654029519993940521072198759464854034950210296536743966)]
noncomputable def s25 := ReplayFast.carry4 6 s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s24,ReplayFast.get4 s24 0) p24).1 a24 = true := by
  simp only [s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : ReplayFast.Good4 f s24) : ReplayFast.Good4 f s25 := ReplayFast.splice4 h ok24

def p25 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 94931999437557333 134055436312577766 365706619235765847 6826363038536870) (.w4 229057235396658418 136730926094290766 366410512770731270 124482379660725538)) (.seq (.w4 266739900919784322 170373645364823418 193731210883567574 60590656363105142) (.w4 295345902213203610 2329343410512198 262127783570640338 118995442720903322))) (.seq (.seq (.w4 101261488345646378 149396934936436498 117315844252041646 366419807249180502) (.w4 294044339506056482 113788443490064018 115904138953459626 17384560882950466)) (.seq (.w4 124482379493350178 188522227324095650 59181928564856330 117876792905507254) (.w4 15137820647693458 134055547978321494 138003920234029954 138137424803339546)))) (.seq (.seq (.seq (.w4 118996443499139222 28362132257309994 319696459871103150 91800118945982606) (.w4 89160967999129958 129975234469107326 89448261479271918 57772749715084926)) (.seq (.w4 228493958848253246 117870732519086446 113227525019602210 80150865097591434) (.w4 78326400716605450 59181928598144794 202600760895416490 117315509422203774))) (.seq (.seq (.w4 366413682467213462 166111604654017826 17663364440326778 357519545665050) (.w4 228488671751372994 118997753453549934 15130145541784874 49330170247741506)) (.seq (.w4 119283867024956830 158262456289268642 117870092507876642 19180313649547098) (.seq (.w4 19498522596541974 70308969093336286 118153715248862794 70871029998096786) (.w4 66219309787842362 271414052382377754 185988188175802570 345168450621472834)))))) (.seq (.seq (.seq (.seq (.w4 147008306092248910 149397059526922326 40885659964739738 80159613970088742) (.w4 94938248585086694 319685666615011570 89441541032937587 76071703026141910)) (.seq (.w4 80152209672443518 113234122302230242 118997126317542026 368806198496399418) (.w4 347703129864448143 21051307624040218 211108380477074 221029889813193030))) (.seq (.seq (.w4 57074413904533562 137863182535168014 118997762024083246 118301040936420490) (.w4 319829797318371570 89307512183490135 73397183618289142 218917564829602466)) (.seq (.w4 114491598380144934 54958433773880718 351846208835094 44544770175993450) (.w4 296048297027508270 110982687354588438 80151741346024254 40885106143333894)))) (.seq (.seq (.seq (.w4 354317160639703214 184018477368413474 138137424803336254 119004801454641302) (.w4 366454991459517738 71146440545733169 135744904609733246 63967179450288314)) (.seq (.w4 59749521582786234 142639250520343358 124912649273675726 315048991845851862) (.w4 72412940399217126 276487332379298022 319689665165994158 118300671864284034))) (.seq (.seq (.w4 138138017510002510 94930891336126614 146194645942216946 44554747336001093) (.w4 262127783490557954 216281971048517422 121667931282941805 331652888697441766)) (.seq (.w4 94931045932404162 128672962898495258 127306294742288810 194715261043674730) (.seq (.w4 121669605301749462 59745015939008690 295346645242545818 216246747907694918) (.w4 138138017711465346 94930891336126614 57632854140192486 118300852276757334))))))) (.seq (.seq (.seq (.seq (.seq (.w4 121712499182741746 121668157845215569 118300852040704894 79596662988843250) (.w4 62138498185367022 215407279471891871 69175488535661550 194716373278721690)) (.seq (.w4 44543425809688878 93951308154212338 149401620788874518 123498050133729263) (.w4 207943669998886118 129981191776178734 62138498174488362 129799318071871258))) (.seq (.seq (.w4 215404672585770706 94930891335993330 273392224182900131 17949529667345962) (.w4 41034600730395014 46092006440632386 349665659495323570 147008306092254082)) (.seq (.w4 62139816746618966 63967037738648346 78329558457715590 101263519918003438) (.w4 94235003600572374 149544394232759962 302911260599718038 194860052852836566)))) (.seq (.seq (.seq (.w4 97607506401365974 78323287877552958 63967295235622986 299709494496659098) (.w4 345168450802360302 138138017625614166 62138498203586710 368806198490631430)) (.seq (.w4 90538167360097666 125469655138637386 303643224036443878 63692748005385938) (.w4 71571586530084818 63967084773969042 299702287583086506 149542594421786590))) (.seq (.seq (.w4 22032006545510550 63546470054565726 63965787710887590 24701214027187983) (.w4 123785100174240074 200764133879515362 113653938084581546 26812654132201614)) (.seq (.w4 59746669537072718 27233363329353370 159390705444127206 360990128808150) (.seq (.w4 35818221246414854 19355001726895598 273530972987785762 15130188608906850) (.w4 121676335555740206 138003920234029954 147004771341638938 149538140613971758)))))) (.seq (.seq (.seq (.seq (.w4 116041639062080138 118300851957468374 121712499209611506 143062725812098945) (.w4 78327673243507762 60589440896276134 299709494496659098 216246924096505558)) (.seq (.w4 119136042709887274 149396454139175806 117306592860639386 125751374744064058) (.w4 103901210984653698 105767373088951282 101545707855874850 84094490165349442))) (.seq (.seq (.w4 60450232381151266 29625612926915842 126040421708006086 331650917312433686) (.w4 78323558467178478 103801205609531466 59181928536672090 110411787561803978)) (.seq (.w4 101544526706052638 345168450802355702 138138017491658582 368805485329846422) (.seq (.w4 57671646286382822 125610864992128505 63553646913199578 200903582915169438) (.w4 27234510135692730 299705981334389222 127157950685315078 70955116987678))))) (.seq (.seq (.seq (.w4 345729987626212322 19633341362281174 319829655405004390 262127783607215698) (.w4 136730956166795318 62138498203586390 360218454104149254 319689665466141986)) (.seq (.w4 63974841561156995 248899000592829862 131519193689293038 266487793595908290) (.w4 117870706875111774 101544994943078394 213537015565584598 87618168367549226))) (.seq (.seq (.w4 87893836613487566 299709507381560994 354317160452786978 115620410225790214) (.w4 135611825102333950 319829754073124446 94229500596560766 105773235770033818)) (.seq (.w4 115197162660891350 79596664065564066 262134384762489670 62138498203586710) (.seq (.w4 360218454104542470 319689665466141986 319829655413006002 124906567531532047) (.w4 97606948221422730 117869053225796078 1407887933442 0))))))))
def a25 : List (Nat × Nat) := [(808,49328490453293376483168968146715422139815367368764),(1321,28581221473827648599733356034479464477),(1038,554659706890487748554087989278),(1536,23097932889662804518100347487443705902),(86,316949223642061811270023323655),(1383,23204026029185128552896956103213449845591605755932),(751,5172640919437505898884233059229835),(864,4543772318846875636180929546395678),(963,4543772318846875636180928203964446),(327,7816653416025613961839863464251833137065179174221033456492910572510355010725070848030)]
noncomputable def s26 := ReplayFast.carry4 6 s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s25,ReplayFast.get4 s25 0) p25).1 a25 = true := by
  simp only [s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : ReplayFast.Good4 f s25) : ReplayFast.Good4 f s26 := ReplayFast.splice4 h ok25

def p26 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.w4 29773355436416605 276482934093316526 319835698641177986 368806198485132882) (.w4 117308869241806106 127272868023963478 79589491574907022 118152740164799682)) (.seq (.w4 147001223762085426 56366903942909154 221454073820151814 46518664209960782) (.seq (.w4 357266049481802546 319829548007105106 136730960462424306 309168713363033350) (.w4 80010278085135905 309135809596950742 30055551935651386 219903418857884830)))) (.seq (.seq (.w4 45671267099941038 59461814351758442 295345902158153362 161218389996937542) (.w4 319829578183545322 112805308260624214 94931999437557842 46517371404364018)) (.seq (.w4 43700194904310922 218213482189882778 138137424803333750 146165638010700594) (.seq (.w4 118187911515899459 45676025891067197 117869310797481030 137859403094884798) (.w4 118997762042171474 352340082957190442 349246019531901062 353520956155954))))) (.seq (.seq (.seq (.w4 229052321806746866 117870732519087882 46517371354156178 230462299497240722) (.w4 218213482182151454 262127787699540054 28782064110865698 133218888379173691)) (.seq (.w4 32440362701327983 122099737727275946 211607955645335550 97607506401365982) (.seq (.w4 94227092206979902 59463575318497458 230462299463033034 354316387300216094) (.w4 149397334521613602 62146856159088794 212572994471050 117308869159098426)))) (.seq (.seq (.w4 319696197794729814 71575940329869370 361591513289133550 88037872529508222) (.w4 94225563141998970 362057846807926282 353520956149042 143767727410580666)) (.seq (.w4 93951308154215570 345168450638646550 118997087744108374 137859123718194474) (.seq (.w4 251008847523554914 19221711913026094 28782592540868614 117308869240890238) (.w4 368806198283669334 61578619266434627 59463751451609074 67488184913436874)))))) (.seq (.seq (.seq (.seq (.w4 357407153339533183 2322527512887514 133212063617977838 138138017518391118) (.w4 299702287545993866 17106191284078363 17810282350586034 70383817916802)) (.seq (.w4 177129195129210398 114069918607016882 142921056236537654 63968278777370122) (.seq (.w4 65093250968128554 30189911661676186 361917002126658782 354316387278324270) (.w4 262127783620709666 149538140621574198 40885659961984742 33988689829238930)))) (.seq (.seq (.w4 218213482178085986 138137424803333750 146165638010700594 271414052507518171) (.w4 119139208182571334 117308869448378198 46517371404357462 192849180480176946)) (.seq (.w4 362057846870574806 61150449478993414 78327402384393458 355724548220062318) (.seq (.w4 118156154625527298 101544526763331102 354317160639696374 94931926528101666) (.w4 40885659964745970 212573092255890 117308869159098426 319696197794729814))))) (.seq (.seq (.seq (.w4 33258988756602938 123648812170684482 54959645249840838 143767727410577418) (.w4 143907679154149742 46517371404357782 33992310564390026 146307169850032686)) (.seq (.w4 58201610781917730 138138017517470514 118855439772457107 54958390832729594) (.seq (.w4 351845985358498 44544770201160890 118296849304460434 146302235059228498) (.w4 94931651533410390 127159411001330998 149401869818595710 125859063500968090)))) (.seq (.seq (.w4 272686990607844742 215821954258896062 250727411230248470 17811390642586086) (.w4 7389892849238402 54537458217451534 362469974687813578 67344767365480886)) (.seq (.w4 113226751926537658 46517371404356234 51722407834223754 146307169850035390) (.seq (.w4 265505152379587806 126034906962530390 262124171443503962 218213482155288622) (.w4 136730925992576630 4212417695574 0 0)))))))
def a26 : List (Nat × Nat) := [(2559,554659706890487748557242212382),(839,110621361578709332299202606),(1637,2819571885340629807305920858251309),(923,2832522711299441878223829825880687646431723566),(310,4543772318846875699242869201674270),(846,2654093606190032159130997045841800110937841729),(2271,4543772318846875636166084796989470),(1572,11802287753553020798139758893377853537417788120592304369410078),(980,944956631277380453968856270353673615697271338676485794483115043499647079008157724)]
noncomputable def s27 := ReplayFast.carry4 6 s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s26,ReplayFast.get4 s26 0) p26).1 a26 = true := by
  simp only [s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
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
  let v : Nat := (if page < 54 then (if page < 27 then (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x28165028a049408280e5018a02940428065008a00940027fe4ff89fe93fc27f64fe89fc93f827ee4fd89fa93f4214241288240ff01f943da86af8cf0151e2a345438a8414e828c04cd096f11e222303f287200e2418b82d8857e0a7414e028f84ec08760c0417c82b103e207240c98141027a012c00c8016 else (if page < 2 then 0x28965128a249448288e5118a22944428865108a209440287e50f8a1e943c287650e8a1c9438286e50d8a1a9434286650c8a189430285e50b8a16942c285650a8a149428284e5098a12942428465088a109420283e5078a0e941c28365068a0c9418282e5058a0a941428265048a089410281e5038a06940c else 0x29165228a449488290e5218a42948429065208a40948028fe51f8a3e947c28f651e8a3c947828ee51d8a3a947428e651c8a38947028de51b8a36946c28d651a8a34946828ce5198a32946428c65188a30946028be5178a2e945c28b65168a2c945828ae5158a2a945428a65148a289450289e5138a26944c)) else (if page < 4 then 0x29965328a6494c8298e5318a6294c429865308a6094c0297e52f8a5e94bc297652e8a5c94b8296e52d8a5a94b4296652c8a5894b0295e52b8a5694ac295652a8a5494a8294e5298a5294a429465288a5094a0293e5278a4e949c29365268a4c9498292e5258a4a949429265248a489490291e5238a46948c else (if page < 5 then 0x2a165428a8495082a0e5418a8295042a065408a80950029fe53f8a7e94fc29f653e8a7c94f829ee53d8a7a94f429e653c8a7894f029de53b8a7694ec29d653a8a7494e829ce5398a7294e429c65388a7094e029be5378a6e94dc29b65368a6c94d829ae5358a6a94d429a65348a6894d0299e5338a6694cc else 0x2a9a5530aa5954a2a925520aa395462a8a5510aa195422a825500a9f953e2a7a54f0a9d953a2a7254dca9b15342a6654c8a9895302a5e54b8a96952c2a5654a8a9495282a4e5498a9295242a465488a9095202a3e5478a8e951c2a365468a8c95182a2e5458a8a95142a265448a8895102a1e5438a86950c))) else (if page < 9 then (if page < 7 then 0x2b225640ac7158d2b18562cac515892b10561cac315852b08560cac115812b0055fcabf157d2af855ecabd15792af055dcabb15752ae855ccab915712ae055bcab7156d2ad655a8ab415672acc5594ab215632ac45584ab0155f2abc5574aae155b2ab45564aac15572aaa5550aa995522aa25540aa7954e else (if page < 8 then 0x2ba25740ae795ce2b9a5730ae595ca2b925720ae395c62b8a5710ae195c22b825700adf95be2b7a56f0add95ba2b7256e0adb95b62b6a56d0ad995b22b6256c0ad795ae2b5a56b0ad595aa2b5256a0ad395a62b4a5690ad195a22b425680acf959e2b3a5670acd959a2b325660acb95962b2a5650ac99592 else 0x2c245844b08160f2c1c5834b06160b2c145824b0416072c0c5814b0216032c045804b0015ff2bfc57f0afd95fa2bf257e0afb95f62bea57d0af995f22be257c0af795ee2bda57b0af595ea2bd257a0af395e62bca5790af195e22bc25780aef95de2bba5770aed95da2bb25760aeb95d62baa5750ae995d2)) else (if page < 11 then (if page < 10 then 0x2ca65948b2896502c9e5938b26964c2c965928b2496482c8e5918b2296442c865908b2096402c7e58f8b1e963c2c7658e8b1c96382c6e58d8b1a96342c6658c8b1896302c5e58b8b16162b2c5458a4b1416272c4c5894b1216232c445884b10161f2c3c5874b0e161b2c345864b0c16172c2c5854b0a1613 else 0x2d285a4cb4916912d205a3cb47168d2d185a2cb4516892d105a1cb4316852d085a0cb4116812d0059fcb3f167d2cf859ecb3c96782cee59d8b3a96742ce659c8b3896702cde59b8b36966c2cd659a8b3496682cce5998b3296642cc65988b3096602cbe5978b2e965c2cb65968b2c96582cae5958b2a9654) else (if page < 12 then 0x2da85b4cb6916d12da05b3cb6716cd2d985b2cb6516c92d905b1cb6316c52d885b0cb6116c12d805afcb5f16bd2d785aecb5d16b92d705adcb5b16b52d685accb5916b12d605abcb5716ad2d585aacb5516a92d505a9cb5316a52d485a8cb5116a12d405a7cb4f169d2d385a6cb4d16992d305a5cb4b1695 else 0x2e285c4cb8917112e205c3cb87170d2e185c2cb8517092e105c1cb8317052e085c0cb8117012e005bfcb7f16fd2df85becb7d16f92df05bdcb7b16f52de85bccb7916f12de05bbcb7716ed2dd85bacb7516e92dd05b9cb7316e52dc85b8cb7116e12dc05b7cb6f16dd2db85b6cb6d16d92db05b5cb6b16d5)))) else (if page < 20 then (if page < 16 then (if page < 14 then 0x2ea85d4cba917512ea05d3cba7174d2e985d2cba517492e905d1cba317452e885d0cba117412e805cfcb9f173d2e785cecb9d17392e705cdcb9b17352e685cccb9917312e605cbcb97172d2e585cacb9517292e505c9cb9317252e485c8cb9117212e405c7cb8f171d2e385c6cb8d17192e305c5cb8b1715 else (if page < 15 then 0x2f2a5e50bc997922f225e40bc7978e2f1a5e30bc5978a2f105e1cbc317852f085e0cbc117812f005dfcbbf177d2ef85decbbd17792ef05ddcbbb17752ee85dccbb917712ee05dbcbb7176d2ed85dacbb517692ed05d9cbb317652ec85d8cbb117612ec05d7cbaf175d2eb85d6cbad17592eb05d5cbab1755 else 0x2fae5f58bea97d42fa65f48be897d02f9e5f38be697cc2f965f28be497c82f8e5f18be297c42f865f08be097c02f7e5ef8bde97bc2f765ee8bdc97b72f6c5ed4bda17b32f645ec4bd817af2f5c5eb4bd617ab2f545ea4bd417a72f4c5e94bd217a32f445e84bcf979e2f3a5e70bcd979a2f325e60bcb9796)) else (if page < 18 then (if page < 17 then 0x302e6058c0a981430266048c089810301e6038c06980c30166028c049808300e6018c02980430066008c0098002ffe5ff8bfe97fc2ff65fe8bfc97f82fee5fd8bfa97f42fe65fc8bf897f02fde5fb8bf697ec2fd65fa8bf497e82fce5f98bf297e42fc65f88bf097e02fbe5f78bee97dc2fb65f68bec97d8 else 0x30b26160c2b985630aa6150c29985230a26140c27984e309a6130c2598493090611cc23184430866108c209840307e60f8c1e983c307660e8c1c9838306e60d8c1a9834306660c8c189830305e60b8c16982c305660a8c149828304e6098c12982430466088c109820303e6078c0e981c30366068c0c9818) else (if page < 19 then 0x31326260c4b9896312a6250c49989231226240c47988e311a6230c45988a31126220c439886310a6210c41988231026200c3f987e30fa61f0c3d987a30f261e0c3b987630ea61d0c39987230e261c0c37986e30da61b0c35986a30d261a0c33986630ca6190c31986230c26180c2f985e30ba6170c2d985a else 0x31b46364c6c18d731ac6354c6a18d331a46344c6818cf319c6334c6618cb31946324c6418c7318c6314c6218c331846304c6018bf317c62f4c5e18bb317462e4c5c18b7316c62d4c5a18b2316262c0c5798ae315a62b0c5598aa315262a0c5398a6314a6290c5198a231426280c4f989e313a6270c4d989a))) else (if page < 23 then (if page < 21 then 0x32346464c8c1917322c6454c8a191332246444c88190f321c6434c86190b32146424c841907320c6414c82190332046404c8018ff31fc63f4c7e18fb31f463e4c7c18f731ec63d4c7a18f331e463c4c7818ef31dc63b4c7618eb31d463a4c7418e731cc6394c7218e331c46384c7018df31bc6374c6e18db else (if page < 22 then 0x32c0657ccaf195d32b8656ccac995832ae6558caa995432a66548ca89950329e6538ca6994c32966528ca49948328e6518ca2994432846504ca0193f327c64f4c9e193b327464e4c9c1937326c64d4c991931326064b8c96992c325664a8c949928324e6498c92992432466488c909920323e6474c8e191b else 0x33466688cd099a0333e6678cce999b33346664ccc1996332a6650cc9999233226640cc7998e331a6630cc5998a33126620cc39986330a6610cc1998233026600cbf997e32fa65f0cbd997a32f265e0cbb997632ea65d0cb9997232e265c0cb7996e32da65b0cb5996932d0659ccb3196532c8658ccb11961)) else (if page < 25 then (if page < 24 then 0x33c66788cf099e033be6778cee99dc33b66768cec99d833ae6758cea99d433a66748ce899d0339e6738ce699cc33966728ce499c8338e6718ce299c433866708ce099c0337e66f8cde99bc337666e8cdc99b8336e66d8cda99b4336666c8cd899b0335e66b8cd699ac335666a8cd499a8334e6698cd299a4 else 0x344e6898d129a2434466888d109a20343e6878d0e9a1c34366868d0c9a18342e6858d0a9a1434266848d089a10341e6838d069a0c34146824d041a07340c6814d021a0334046804d0019ff33fc67f4cfe19fb33f467e4cfc19f733ec67d4cfa19f333e467c4cf819ef33dc67b4cf619eb33ce6798cf299e4) else (if page < 26 then 0x34ce6998d329a6434c66988d309a6034be6978d2e9a5c34b66968d2c9a5834ae6958d2a9a5434a66948d289a50349e6938d269a4c34966928d249a48348e6918d229a4434866908d209a40347e68f8d1e9a3c347668e8d1c9a38346e68d8d1a9a34346668c8d189a30345e68b8d169a2c345668a8d149a28 else 0x35506a9cd531aa535486a8cd511aa135406a7cd4f1a9d35386a6cd4d1a9935306a5cd4b1a9535286a4cd491a9135206a3cd471a8d35186a2cd451a8935106a1cd431a8535086a0cd411a81350069fcd3f1a7d34f869ecd3d1a7934f069dcd3b1a7534e869ccd391a7134e069bcd369a6c34d669a8d349a68))))) else (if page < 40 then (if page < 33 then (if page < 30 then (if page < 28 then 0x35d46ba4d741ae735cc6b94d721ae335c26b80d6f9ade35ba6b70d6d9ada35b26b60d6b9ad635a86b4cd691ad135a06b3cd671acd35986b2cd651ac935906b1cd631ac535886b0cd611ac135806afcd5f1abd35786aecd5d1ab935706adcd5b1ab535686accd591ab135606abcd571aad35586aacd551aa9 else (if page < 29 then 0x36546ca4d941b27364c6c94d921b2336446c84d901b1f363c6c74d8e1b1b36346c64d8c1b17362c6c54d8a1b1336246c44d881b0f361c6c34d861b0b36146c24d841b07360c6c14d821b0336046c04d801aff35fc6bf4d7e1afb35f46be4d7c1af735ec6bd4d7a1af335e46bc4d781aef35dc6bb4d761aeb else 0x36d86dacdb51b6936d06d9cdb31b6536c86d8cdb11b6136c06d7cdaf1b5d36b86d6cdad1b5936b06d5cdab1b5536a86d4cda91b5136a06d3cda71b4c36966d24da41b47368c6d14da21b4336846d04da01b3f367c6cf4d9e1b3b36746ce4d9c1b37366c6cd4d9a1b3336646cc4d981b2f365c6cb4d961b2b)) else (if page < 31 then 0x37586eacdd51ba937506e9cdd31ba537486e8cdd11ba137406e7cdcf1b9d37386e6cdcd1b9937306e5cdcb1b9537286e4cdc91b9137206e3cdc71b8d37186e2cdc51b8937106e1cdc31b8537086e0cdc11b8137006dfcdbf1b7d36f86decdbd1b7936f06ddcdbb1b7536e86dccdb91b7136e06dbcdb71b6d else (if page < 32 then 0x37dc6fb4df61beb37d46fa4df41be737cc6f94df21be337c46f84df01bdf37bc6f74dee1bda37b26f60deb9bd637aa6f50de99bd237a26f40de79bce379a6f30de59bca37926f20de39bc6378a6f10de19bc237826f00ddf9bbe377a6eecddd1bb937706edcddb1bb537686eccdd91bb137606ebcdd71bad else 0x385e70b8e169c2c385670a8e149c28384e7098e129c2438467088e109c20383e7078e0e9c1c38367068e0c9c18382e7058e0a9c1438267048e089c10381e7038e069c0c38167028e049c08380e7018e029c0438067008e009bff37fc6ff4dfe1bfb37f46fe4dfc1bf737ec6fd4dfa1bf337e46fc4df81bef))) else (if page < 36 then (if page < 34 then 0x38e071bce371c6d38d871ace351c6938d0719ce331c6538c8718ce311c6138c0717ce2f1c5d38b8716ce2d1c5938b0715ce2b1c5538a8714ce291c5138a0713ce271c4d3898712ce251c493890711ce231c453888710ce211c41388070fce1f1c3c387670e8e1c9c38386e70d8e1a9c34386670c8e189c30 else (if page < 35 then 0x396072bce571cad395872ace551ca93950729ce531ca53948728ce511ca13940727ce4f1c9d3938726ce4d1c993930725ce4b1c953928724ce491c913920723ce471c8d3918722ce451c893910721ce431c853908720ce411c81390071fce3f1c7d38f871ece3d1c7938f071dce3b1c7538e871cce391c71 else 0x39e073bce771ced39d873ace751ce939d0739ce731ce539c8738ce711ce139c0737ce6f1cdd39b8736ce6d1cd939b0735ce6b1cd539a8734ce691cd139a0733ce671ccd3998732ce651cc93990731ce631cc53988730ce611cc1398072fce5f1cbd397872ece5d1cb9397072dce5b1cb5396872cce591cb1)) else (if page < 38 then (if page < 37 then 0x3a6274c0e979d2e3a5a74b0e959d2a3a5274a0e939d263a4a7490e919d223a427480e8f9d1e3a3a7470e8d9d1a3a327460e8b9d163a2a7450e899d123a227440e879d0e3a1a7430e859d0a3a127420e839d063a0a7410e819d023a027400e7f9cfd39f873ece7d1cf939f073dce7b1cf539e873cce791cf1 else 0x3ae675c8eb89d703ade75b8eb69d6c3ad675a8eb49d683ace7598eb29d643ac67588eb09d603abe7578eae9d5c3ab67564eac1d573aac7554eaa1d533aa47544ea81d4f3a9a7530ea59d4a3a927520ea39d463a8a7510ea19d423a827500e9f9d3e3a7a74f0e9d9d3a3a7274e0e9b9d363a6a74d0e999d32) else (if page < 39 then 0x3b6876cced91db13b6076bced71dad3b5876aced51da93b50769ced31da53b48768ced11da13b40767cecf1d9d3b38766cecd1d993b30765ceca9d943b267648ec89d903b1e7638ec69d8c3b167628ec49d883b0e7618ec29d843b067608ec09d803afe75f8ebe9d7c3af675e8ebc9d783aee75d8eba9d74 else 0x3bea77d0ef99df23be277c0ef79dee3bda77b0ef59dea3bd2779cef31de53bc8778cef11de13bc0777ceef1ddd3bb8776ceed1dd93bb0775ceeb1dd53ba8774cee91dd13ba0773cee71dcd3b98772cee51dc93b90771cee31dc53b88770cee11dc13b8076fcedf1dbd3b7876ecedd1db93b7076dcedb1db5)))) else (if page < 47 then (if page < 43 then (if page < 41 then 0x3c6e78d8f1a9e343c6678c8f189e303c5e78b8f169e2c3c5678a8f149e273c4c7894f121e233c447884f101e1f3c3c7874f0e1e1b3c347864f0b9e163c2a7850f099e123c227840f079e0e3c1a7830f059e0a3c127820f039e063c0a7810f019e023c027800eff9dfe3bfa77f0efd9dfa3bf277e0efb9df6 else (if page < 42 then 0x3cf479e4f3c1e773cec79d4f3a1e733ce479c4f381e6f3cdc79b4f361e6b3cd479a4f341e673cca7990f319e623cc27980f2f9e5e3cba7970f2d9e5a3cb27960f2b9e563caa7950f299e523ca27940f279e4e3c9a7930f259e4a3c927920f239e463c8a7910f219e423c827900f1f9e3d3c7878e8f1c9e38 else 0x3d7a7af0f5d9eba3d727ae0f5b9eb63d687accf591eb13d607abcf571ead3d587aacf551ea93d507a9cf531ea53d467a88f509ea03d3e7a78f4e9e9c3d367a68f4c9e983d2e7a58f4a9e943d267a48f489e903d1c7a34f461e8b3d147a24f441e873d0c7a14f421e833d047a04f401e7f3cfc79f4f3e1e7b)) else (if page < 45 then (if page < 44 then 0x3e007bfcf7f1efd3df47be4f7c1ef73dec7bd4f7a1ef33de47bc4f781eef3ddc7bb4f761eeb3dd27ba0f739ee63dca7b90f719ee23dc27b80f6f9ede3dba7b70f6d9eda3db27b60f6b9ed63daa7b50f699ed23da27b40f679ece3d9a7b30f659eca3d927b20f639ec63d8a7b10f619ec23d827b00f5f9ebe else 0x3e887d0cfa11f413e807cfcf9f1f3c3e767ce8f9c9f383e6e7cd8f9a9f343e667cc8f981f2f3e5c7cb4f961f2b3e527ca0f939f263e4a7c90f919f223e427c80f8f1f1d3e387c6cf8d1f193e307c5cf8b1f153e287c4cf891f113e207c3cf871f0d3e187c2cf851f093e107c1cf831f053e087c0cf811f01) else (if page < 46 then 0x3f0c7e14fc21f833f047e04fc01f7f3efc7df4fbe1f7b3ef47de4fbc1f773eec7dd4fb99f723ee27dc0fb79f6e3eda7db0fb59f6a3ed27da0fb39f663eca7d90fb19f623ec27d80faf9f5e3eba7d70fad9f5a3eb27d60fab9f563ea87d4cfa91f513ea07d3cfa71f4d3e987d2cfa51f493e907d1cfa31f45 else 0x3f8e7f18fe29fc43f867f08fe09fc03f7e7ef8fde9fbc3f767ee8fdc9fb83f6e7ed8fda9fb43f667ec8fd89fb03f5e7eb8fd69fac3f567ea8fd49fa83f4e7e94fd21fa33f447e84fd01f9f3f3c7e74fce1f9b3f347e64fcc1f973f2c7e54fca1f933f247e44fc81f8f3f1c7e34fc61f8b3f147e24fc41f87))) else (if page < 50 then (if page < 48 then 0x40128021003a0054008800d001200140007ffcfff1ffd3ff87fecffd1ff93ff07fdcffb1ff53fe67fc8ff89ff03fde7fb8ff69fec3fd67fa8ff49fe83fce7f98ff29fe43fc67f88ff09fe03fbe7f78fee9fdc3fb67f68fec9fd83fae7f58fea9fd43fa67f48fe89fd03f9e7f38fe69fcc3f967f28fe49fc8 else (if page < 49 then 0x40928121023a046408a8111021a0424082810101fa03e407a80f101da03a407280e101ba036406a80d1019a032406280c1017a02e405a80b1015a02a405280a1013a026404a8091011a0224042808100fa01e403a807100da01a4032806100ba016402a8051009a01240228041007a00e401a8031005a00a else 0x411c8235046208b4110821d04320854108820d0412081410081fd03f207d40f881ed03d207940f081dd03b207540e881cd039207140e081bd037206d40d881ad035206940d0819d033206540c8818d031206140c0817d02e205b40b4816502c205740ac815502a205340a48145028204f409c8131025a04a)) else (if page < 52 then (if page < 51 then 0x41a28341067a0ce419a8331065a0ca41928321063a0c6418a8311061a0c24182830105fa0be417a82f105da0ba417282e105ba0b6416a82d1059a0b2416282c1057a0ae415a82b1055a0aa415282a1052a0a441468289050a0a0413e827904ea09b4134826504c2097412c825504a209341248245048208f else 0x42228441087a10e421a8431085a10a42128421083a106420a8411081a1024202840107fa0fe41fa83f107da0fa41f283e107ba0f641ea83d1079a0f241e283c1077a0ee41da83b1075a0ea41d283a1073a0e641ca8391071a0e241c2838106fa0de41ba837106da0da41b2836106ba0d641aa8351069a0d2) else (if page < 53 then 0x42a685490a8a150429e85390a6a14c429685290a4a148428e85190a2a144428685090a0a140427e84f909ea13c427684e909ca138426e84d909aa134426684c9098a130425e84b9096a12c425684a9094a128424c849509221234244848108fa11e423a847108da11a4232846108ba116422a8451089a112 else 0x432686490c8a190431e86390c6a18c431686290c4a188430e86190c2a184430686090c0a18042fe85f90bea17c42f685e90bca17842ee85d90baa17442e685c90b8a17042de85b90b6a16c42d685a90b4a16842ce85990b2a16442c685890b0a16042be85790aea15c42b685690aca15842ae85590aaa154)))))) else (if page < 81 then (if page < 67 then (if page < 60 then (if page < 57 then (if page < 55 then 0x43a8874d0e921d143a0873d0e721cd4398872d0e521c94390871d0e321c54388870d0e121c1438086fd0df21bc437686e90dca1b8436e86d90daa1b4436686c90d8a1b0435e86b90d6a1ac435686a90d4a1a8434e86990d2a1a4434686890d0a1a0433e86790cea19c433686690cca198432e86590caa194 else (if page < 56 then 0x442a8851109a21244228841107a20e441a8831105a20a44128821103a206440a8811101a202440288010ffa1fe43fa87f10fda1fa43f287e10fba1f643ea87d10f9a1f243e287c10f7a1ee43da87b10f5a1ea43d287a10f3a1e643ca87910f1a1e243c287810efa1de43ba87710eda1da43b0875d0eb21d5 else 0x44b8896d12d225944b0895d12aa25344a48945128224f449c8935126224b449489251242247448a89111212241447e88f911ea23c447688e911ca238446e88d511a2233446288c1117a22e445a88b1115a22a445288a1113a226444a8891111a2224442888110fa21e443a887110da21a4432886110ba216)) else (if page < 58 then 0x453e8a7914e229b45348a6514c2297452c8a55149a29245228a41147a28e451a8a31145a28a45128a21143a286450a8a11141a28245028a0113fa27e44fa89f113da27a44f289e113b227544e889cd139227144e089bd137226d44d889ad135226944d0899d133226544c8898d131226144c0897d12f225d else (if page < 59 then 0x45c28b8116fa2de45ba8b7116da2da45b28b6116ba2d645aa8b51169a2d245a28b41167a2ce459a8b31165a2ca45928b21163a2c645888b09160a2c0457e8af915ea2bc45768ae915ca2b8456e8ad915aa2b445668ac9158a2b0455e8ab9156a2ac45568aa9154a2a8454e8a99152a2a445468a89150a2a0 else 0x46428c8118fa31e463a8c7118da31a46328c6118ba316462a8c51189a31246228c41187a30e461a8c31185a30a46128c21183a306460a8c11181a30246028c0117fa2fe45fa8bf117da2fa45f28be117ba2f645ea8bd1179a2f245e28bc1177a2ee45da8bb1175a2ea45d28ba1173a2e645ca8b91171a2e2))) else (if page < 63 then (if page < 61 then 0x46c68d891b0a36046be8d791aea35c46b68d691aca35846ae8d591aaa35346a48d451a8234f469a8d311a5a34a46928d211a3a346468a8d111a1a34246828d0119fa33e467a8cf119da33a46728ce119ba336466a8cd1199a33246628cc1197a32e465a8cb1195a32a46528ca1193a326464a8c91191a322 else (if page < 62 then 0x47488e8d1d123a147408e7d1cf239d47388e6d1cd239947308e5d1cb239547288e4d1c9239147208e3d1c7238d47188e2d1c5238947108e1d1c3238447068e091c0a38046fe8df91bea37c46f68de91bca37846ee8dd91baa37446e68dc91b8a37046de8db91b6a36c46d68da91b4a36846ce8d991b2a364 else 0x47ca8f911f1a3e247c28f811efa3de47ba8f711eda3da47b28f611eba3d647aa8f511e9a3d247a28f411e7a3ce479a8f311e5a3c947908f1d1e323c547888f0d1e123c147808efd1df23bd47788eed1dd23b947708edd1db23b547688ecd1d923b147608ebd1d723ad47588ead1d523a947508e9d1d323a5)) else (if page < 65 then (if page < 64 then 0x484a9091211a4224842908120fa41e483a907120da41a4832906120ba416482a9051209a41248229041207a40e481a9031205a40a48129021203a406480a9011201a402480290011ffa3fe47fa8ff11fda3fa47f28fe11fba3f647ea8fd11f9a3f247e28fc11f7a3ee47da8fb11f5a3ea47d28fa11f3a3e6 else 0x48d0919d233246548c8918d231246148c0917d22f245d48b8916d22d245948b0915d22b245548a8914d229245148a09139226a44c48969129224a448488e9119222a44448869109220a440487e90f921ea43c487690e921ca438486e90d921aa434486690c9218a430485e90b9216a42c485690a9214a427) else (if page < 66 then 0x4950929d25324a54948928d25124a14940927d24f249d4938926d24d24994930925d24b24954928924d24924914920923d247248d4918922d24524894910921d24324854908920d2412481490091fd23f247d48f891ed23d247948f091dd23b247548e891cd239247148e091bd237246d48d891ad2352469 else 0x49d493a527424e749cc939527224e349c4938527024df49bc937526e24db49b2935d26b24d549a8934d26924d149a0933d26724cd4998932d26524c94990931d26324c54988930d26124c1498092fd25f24bd497892ed25d24b9497092dd25b24b5496892cd25924b1496092bd25724ad495892ad25524a9)))) else (if page < 74 then (if page < 70 then (if page < 68 then 0x4a5894ad29525294a50949d29325254a48948d29125214a40947d28f251d4a38946928ca5184a2e945928aa5144a269449288a5104a1e9439286a50c4a169429284a5084a0e9419282a5044a069409280a50049fe93f927ea4fc49f693e927ca4f849ee93d927aa4f449e693c527824ef49dc93b527624eb else (if page < 69 then 0x4adc95b52b6256b4ad495a52b425674acc95952b225624ac295812afa55e4aba95712ada55a4ab295612aba5564aa8954d2a925514aa0953d2a7254d4a98952d2a525494a90951d2a325454a88950d2a125414a8094fd29f253d4a7894ed29d25394a7094dd29b25354a6894cd29925314a6094bd297252d else 0x4b7296e12dba5b64b6696c92d8a5b04b5e96b92d6a5ac4b5696a92d4a5a84b4e96992d2a5a44b4696892d0a5a04b3e96792cea59c4b3696692cca5984b2e96592caa5944b2696492c8a58f4b1c96312c525894b0e96192c225834b0496052c0257f4afc95f52be257a4af295e12bba5764ae895cd2b92570)) else (if page < 72 then (if page < 71 then 0x4c0097fd2ff25fd4bf897ed2fd25f94bf097dd2fb25f54be897cd2f925f14be097bd2f6a5eb4bd297a12f3a5e64bca978d2f125e14bc0977d2ef25dc4bb697692eca5d84bae97592eaa5d44ba697492e8a5d04b9e97392e6a5cc4b9697292e425c64b8a97112e1a5c24b8297012dfa5be4b7a96f12dda5ba else 0x4c849905320263f4c7c98f531e263b4c7498e531c26374c6c98d531a26334c6498c5318262f4c5c98b5316262b4c5498a531426264c4a9891311a6224c42988130fa61e4c3a987130da61a4c32986130ba6164c2a9851309a6114c20983d307260d4c18982d30526094c10981d30326054c08980d3012601) else (if page < 73 then 0x4d069a09340a6804cfe99f933ea67c4cf699e933ca6784cee99d933aa6744ce699c9338a6704cde99b9336a66c4cd699a9334a6684cce999533226634cc49985330265f4cbc997532e265b4cb4996532c26574cac995532a26534ca49945328264f4c9c9935326264b4c94992532426474c8c99153222643 else 0x4d869b09360a6c04d7e9af935ea6bc4d769ae935ca6b84d6e9ad935aa6b44d669ac9358a6b04d5e9ab9356a6ac4d569aa9354a6a84d4e9a99352a6a44d469a89350a6a04d3e9a7934ea69c4d369a6934ca6984d2e9a5934aa6944d269a49348a6904d1e9a39346a68c4d169a29344a6884d0e9a19342a684))) else (if page < 77 then (if page < 75 then 0x4e069c09380a7004dfe9bf937ea6fc4df69be937ca6f84dee9bd937aa6f44de69bc9378a6f04dde9bb9376a6ec4dd69ba9374a6e84dce9b99372a6e44dc69b89370a6e04dbe9b7936ea6dc4db69b6936ca6d84dae9b5936aa6d44da69b49368a6d04d9e9b39366a6cc4d969b29364a6c84d8e9b19362a6c4 else (if page < 76 then 0x4e889d0d3a127414e809cfd39f273d4e789ced39d27394e709cdd39b27354e689ccd39927304e5e9cb9396a72c4e569ca9394a7284e4e9c99392a7244e469c89390a7204e3e9c7938ea71c4e369c6938ca7184e2e9c5938aa7144e269c49388a7104e1e9c39386a70c4e169c29384a7084e0e9c19382a704 else 0x4f089e0d3c127814f009dfd3bf277d4ef89ded3bd27794ef09ddd3bb27754ee89dcd3b927714ee09dbd3b7276d4ed89dad3b527694ed09d9d3b327654ec89d8d3b127614ec09d7d3af275d4eb89d6d3ad27594eb09d5d3ab27554ea89d4d3a927514ea09d3d3a7274d4e989d2d3a527494e909d1d3a32745)) else (if page < 79 then (if page < 78 then 0x4f889f0d3e127c14f809efd3df27bd4f789eed3dd27b94f709edd3db27b54f689ecd3d927b14f609ebd3d727ad4f589ead3d527a94f509e9d3d327a54f489e8d3d127a14f409e7d3cf279d4f389e6d3cd27994f309e5d3cb27954f289e4d3c927914f209e3d3c7278d4f189e2d3c527894f109e1d3c32785 else 0x5008a00d401280150009ffd3ff27fd4ff89fed3fd27f94ff09fdd3fb27f54fe89fcd3f927f14fe09fbd3f727ed4fd89fad3f527e94fd09f9d3f327e54fc89f8d3f127e14fc09f7d3ef27dd4fb89f6d3ed27d94fb09f5d3eb27d54fa89f4d3e927d14fa09f3d3e727cd4f989f2d3e527c94f909f1d3e327c5) else (if page < 80 then 0x5088a10d42128415080a0fd41f283d5078a0ed41d28395070a0dd41b28355068a0cd41928315060a0bd417282d5058a0ad41528295050a09d41328255048a08d41128215040a07d40f281d5038a06d40d28195030a05d40b28155028a04d40928115020a03d407280d5018a02d40528095010a01d4032805 else 0x5108a20d44128815100a1fd43f287d50f8a1ed43d287950f0a1dd43b287550e8a1cd439287150e0a1bd437286d50d8a1ad435286950d0a19d433286550c8a18d431286150c0a17d42f285d50b8a16d42d285950b0a15d42b285550a8a14d429285150a0a13d427284d5098a12d42528495090a11d4232845))))) else (if page < 94 then (if page < 87 then (if page < 84 then (if page < 82 then 0x5188a30d46128c15180a2fd45f28bd5178a2ed45d28b95170a2dd45b28b55168a2cd45928b15160a2bd45728ad5158a2ad45528a95150a29d45328a55148a28d45128a15140a27d44f289d5138a26d44d28995130a25d44b28955128a24d44928915120a23d447288d5118a22d44528895110a21d4432885 else (if page < 83 then 0x5208a40d48129015200a3fd47f28fd51f8a3ed47d28f951f0a3dd47b28f551e8a3cd47928f151e0a3bd47728ed51d8a3ad47528e951d0a39d47328e551c8a38d47128e151c0a37d46f28dd51b8a36d46d28d951b0a35d46b28d551a8a34d46928d151a0a33d46728cd5198a32d46528c95190a31d46328c5 else 0x5288a50d4a129415280a4fd49f293d5278a4ed49d29395270a4dd49b29355268a4cd49929315260a4bd497292d5258a4ad49529295250a49d49329255248a48d49129215240a47d48f291d5238a46d48d29195230a45d48b29155228a44d48929115220a43d487290d5218a42d48529095210a41d4832905)) else (if page < 85 then 0x5324a6454c8298f531ca6354c6298b5314a6254c42987530ca6154c229835304a6054c0297f52fca5f54be297b52f2a5e14bba97652eaa5d14b9a97252e2a5c14b7a96e52daa5b14b5296952d0a59d4b2a96452c4a5854b0295e52b8a55d4ab295452a4a5454a7a94d5298a52d4a529495290a51d4a32945 else (if page < 86 then 0x53b0a75d4eb29d553a8a74d4e929d153a0a73d4e729cd5398a72d4e529c95390a71d4e329c55388a70d4e129c15380a6fd4df29bd5378a6ed4dd29b95370a6dd4db29b55368a6cd4d929b15360a6bd4d729ad5358a6a94d429a65348a6894d0a9a0533ea6794cea99c5336a6694cca998532ea6594caa994 else 0x5432a86150baa16542aa851509aa125422a841507aa0e541aa831505aa0a5412a821503aa06540aa811501aa025402a8014ffa9fe53faa7f14fda9fa53f2a7e14fba9f653eaa7d14f9a9f253e2a7c14f7a9ee53daa7b14f5a9ea53d2a7a14f329e553c8a78d4f129e153c0a77d4ef29dd53b8a76d4ed29d9))) else (if page < 90 then (if page < 88 then 0x54baa97152daa5a54b2a96152baa5654aaa951529aa5254a2a941527aa4e549aa931525aa4a5492a921523aa46548aa911521aa425482a90151faa3e547aa8f151daa3a5472a8e151baa36546aa8d1519aa325462a8c1517aa2e5458a8ad5152a28544ea899512aa245446a889510aa1f543ca87550daa1a else (if page < 89 then 0x553caa7554e2a9b5534aa6554c2a97552caa5554a2a935524aa455482a8f551caa355462a8b5514aa255442a86550aaa11541aa825502aa0153faa7e54faa9f153daa7a54f2a9e153baa7654eaa9d1539aa7254e2a9c1537aa6e54daa9b1535aa6a54d2a9a1533aa6654caa991531aa6254c2a98152faa5e else 0x55beab7956eaadc55b6ab6956caad855aeab5956aaad455a6ab49568aad0559eab39566aacc5594ab255642ac7558cab155622ac35584ab055602abf557caaf555e2abb5574aae555c2ab7556caad555a2ab35564aac55582aaf555caab55562aab5554aaa55542aa7554caa955522aa35544aa855502a9f)) else (if page < 92 then (if page < 91 then 0x5648ac8d5912b215640ac7d58f2b1d5638ac6d58d2b195630ac5d58b2b155628ac4d5892b115620ac3d586ab0c5616ac29583ab06560aac11581ab025602ac0157faafe55faabf157daafa55f2abe157baaf655eaabd1579aaf255e0abbd5772aed55d8abad5752ae955d0ab9d5732ae555c8ab8d5712ae1 else 0x56c8ad8d5b12b6156c0ad7d5af2b5d56b8ad6d5ad2b5956b0ad5d5ab2b5556a8ad4d5a92b5156a0ad3d5a72b4d5698ad2d5a52b495690ad1d5a32b455688ad0d5a12b415680acfd59f2b3d5678aced59d2b395670acdd59b2b355668accd5992b315660acbd5972b2d5658acad5952b295650ac9d5932b25) else (if page < 93 then 0x5756aea95d4aba8574eae995d2aba45746ae895d0aba0573eae795ceab9c5736ae695ccab98572eae595caab945726ae495c8ab90571eae395c6ab8c5716ae295c42b87570cae155c22b835704ae055c02b7f56fcadf55bdab7a56f2ade15bbab7656eaadd15b8ab7056dcadb55b62b6b56d4ada15b32b65 else 0x57d8afad5f52be957d0af9d5f32be557c8af8d5f0abe057beaf795eeabdc57b6af695ecabd857aeaf595eaabd457a6af495e8abd0579eaf395e6abcc5796af295e4abc8578eaf195e2abc45786af095e0abc0577eaef95deabbc5776aee95dcabb8576eaed95daabb45766aec95d8abb0575eaeb95d6abac)))) else (if page < 101 then (if page < 97 then (if page < 95 then 0x585ab0b1615ac2a5852b0a1613ac26584ab091611ac225842b08160f2c1d5838b06d60d2c195830b05d60b2c155828b04d6092c115820b03d6072c0d5818b02d6052c095810b01d6032c055808b00d6012c015800affd5ff2bfd57f8afed5fd2bf957f0afdd5fb2bf557e8afcd5f92bf157e0afbd5f72bed else (if page < 96 then 0x58e0b1bd636ac6c58d4b1a56342c6758ccb1956322c6358c4b1856302c5f58bcb17562e2c5b58b4b16562c2c5758acb15562a2c5358a4b1456282c4f589cb1356262c4b5894b1256242c47588cb1156222c435882b10161fac3e587ab0f161dac3a5872b0e161bac36586ab0d1619ac325862b0c1617ac2e else 0x5970b2dd65b2cb55968b2cd6592cb15960b2bd6572cad5958b2ad6552ca95950b29d6532ca55948b28d6512ca15940b27d64f2c9c5936b26964c2c97592cb25564a2c935924b2456482c8f591cb2356462c8a5912b21d642ac845906b209640ac8058feb1f963e2c7b58f4b1e563c2c7658e8b1cd6392c71)) else (if page < 99 then (if page < 98 then 0x5a02b40167facfd59f8b3ed67d2cf959eeb3d967aacf459e6b3c96782cef59dcb3b56762ceb59d2b39d672ace459c4b38166facde59bab37166dacda59b2b36166b2cd559a8b34d6692cd159a0b33d6672ccd5998b32d6652cc95990b31d6632cc55988b30d6612cc15980b2fd65f2cbd5978b2ed65d2cb9 else 0x5a9ab52d6a52d495a90b51d6a32d455a88b50d6a12d415a80b4fd69f2d3d5a76b4e969c2d365a68b4cd6992d2f5a5cb4b56962d2b5a54b4a5693ad265a4ab491691ad225a42b48168fad1d5a38b46d68d2d185a2eb45968aad145a26b449688ad105a1eb439686ad0c5a16b429684ad085a0ab411681ad02) else (if page < 100 then 0x5b1eb6396c6ad8c5b16b6296c4ad885b0eb6196c2ad845b06b6096c0ad805afeb5f96bead7c5af6b5e96bcad785aeeb5d96baad745ae6b5c96b8ad705adeb5b96b62d6b5ad4b5a56b42d675accb5956b22d635ac4b5856b02d5f5abcb5756ae2d5b5ab4b5656abad565aaab5516a9ad525aa2b5416a7ad4e else 0x5bacb7556e92dd15b9eb7356e62dcb5b94b7256e42dc75b8cb7156e22dc35b82b7016dfadbe5b7ab6f16ddadba5b72b6e16dbadb65b6ab6d16d9adb25b62b6c16d7adae5b5ab6b16d5adaa5b52b6a16d3ada65b4ab6916d1ada25b40b67d6cf2d9d5b38b66d6cd2d995b30b65d6caad945b26b6496c8ad90))) else (if page < 104 then (if page < 102 then 0x5c44b8857102e1f5c3cb87570e2e1b5c34b86570c2e175c2cb855709ae125c22b841707ae0e5c1ab8317052e095c10b81d7032e055c08b8097002dfe5bfab7f16fdadfa5bf2b7e16fbadf65beab7d16f9adf25be2b7c16f7adee5bdab7b16f5adea5bd2b7a16f3ade55bc8b7856efadde5bb8b76d6ecadd8 else (if page < 103 then 0x5cd8b9ad7352e695cd0b99d732ae645cc6b989730ae605cbeb97972eae5c5cb6b96972c2e575cacb95572a2e535ca4b9457282e4f5c9ab931725ae4a5c92b921723ae455c88b90d720ae405c7eb8f171dae3a5c72b8e171bae365c6ab8d1719ae325c62b8c1717ae2e5c56b8a9714ae285c4eb8957122e23 else 0x5d88bb0d7612ec15d80bafd75f2ebd5d78baed75d2eb95d70bad975aaeb45d66bac57582eaf5d5cbab57562eab5d54baa57542ea65d4aba91751aea15d3eba7574e2e9b5d34ba5d74b2e955d28ba4d7482e8f5d1cba357462e8a5d10ba197422e825d00b9fd73dae795cf0b9d57392e715ce0b9bd7372e6d)) else (if page < 106 then (if page < 105 then 0x5e22bc41787af0e5e1abc31785af0a5e12bc21783af065e0abc11781af025e02bc0177faefe5dfabbf177daefa5df2bbe177baef65de8bbcd7792ef15de0bbb9776aeec5dd6bba57742ee75dccbb91771aee05dbebb7976eaedb5db4bb5d76b2ed55da6bb457682ecf5d9cbb357652ec95d90bb1d7632ec5 else 0x6954d3b9ba932346b36dd21b443a0b6e36de7dccc38f061d0e3d1b4e34f06f54e419840b10f5e9abd2d7a42f475e8cbd157a22f435e84bd057a02f3f5e7cbcf579caf385e6ebcd579a2f335e64bcc57982f2f5e5cbcb1794af275e4cbc95791af225e42bc8178f2f1d5e38bc6978caf165e2abc51789af12) else (if page < 107 then 0x6972d585cf6374a6ad6c3498f6b064659ee73dcfdb8ae633eddf57f434345f98dc45bb7360b69d6dfe9cb1b6f571bce7c9a32b89d699ec37dc91b9277222e2c9b2931056f22cb1d92e338e71a8e28d96934617218cdd1c35b7426f24cee5a3f384b62fecb0d9dab76b6b32d205889b63a6cbcd70db553741 else 0xce29aed38956608c3b19a8b61b65fae6d5952b00c6b6ccf11a6fb2de63aed299b64360a65d8d4a1c7532f76122c8358bf31bc60dce75db5134a46b16e6e9a1833966934c8eda55b3e96cd0d59992eb011)))))))
  (v >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := outDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet) i)
noncomputable def outRhs (i : Nat) : Nat :=
  let r := outRef i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r)
  else if r<12214 then prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet) (r-5054)) else get4 s27 (r-12214)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg1 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg2 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg3 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg4 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg5 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg6 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg7 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg8 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg9 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg10 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg11 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg12 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg13 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg14 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg15 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg16 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg17 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg18 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg19 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg20 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg21 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg22 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg23 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg24 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg25 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg26 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg27 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg28 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg29 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg30 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg31 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg32 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg33 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg34 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg35 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg36 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg37 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg38 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg39 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg40 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg41 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg42 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg43 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg44 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg45 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg46 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg47 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg48 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg49 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg50 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg51 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg52 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg53 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg54 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg55 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg56 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg57 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg58 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg59 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg60 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg61 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg62 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg63 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg65 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg66 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg67 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg68 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg69 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg70 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg71 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg72 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg73 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg74 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg75 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg76 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg77 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg78 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg79 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg80 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg81 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg82 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg83 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg84 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg85 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg86 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg87 : ∀ i : Fin 64, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg88 : ∀ i : Fin 64, wantedMask (5632+i.val)=outRhs (5632+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg89 : ∀ i : Fin 64, wantedMask (5696+i.val)=outRhs (5696+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg90 : ∀ i : Fin 64, wantedMask (5760+i.val)=outRhs (5760+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg91 : ∀ i : Fin 64, wantedMask (5824+i.val)=outRhs (5824+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg92 : ∀ i : Fin 64, wantedMask (5888+i.val)=outRhs (5888+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg93 : ∀ i : Fin 64, wantedMask (5952+i.val)=outRhs (5952+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg94 : ∀ i : Fin 64, wantedMask (6016+i.val)=outRhs (6016+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg95 : ∀ i : Fin 64, wantedMask (6080+i.val)=outRhs (6080+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg96 : ∀ i : Fin 64, wantedMask (6144+i.val)=outRhs (6144+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg97 : ∀ i : Fin 64, wantedMask (6208+i.val)=outRhs (6208+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg98 : ∀ i : Fin 64, wantedMask (6272+i.val)=outRhs (6272+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg99 : ∀ i : Fin 64, wantedMask (6336+i.val)=outRhs (6336+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg100 : ∀ i : Fin 64, wantedMask (6400+i.val)=outRhs (6400+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg101 : ∀ i : Fin 64, wantedMask (6464+i.val)=outRhs (6464+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg102 : ∀ i : Fin 64, wantedMask (6528+i.val)=outRhs (6528+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg103 : ∀ i : Fin 64, wantedMask (6592+i.val)=outRhs (6592+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg104 : ∀ i : Fin 64, wantedMask (6656+i.val)=outRhs (6656+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg105 : ∀ i : Fin 64, wantedMask (6720+i.val)=outRhs (6720+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg106 : ∀ i : Fin 64, wantedMask (6784+i.val)=outRhs (6784+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg107 : ∀ i : Fin 43, wantedMask (6848+i.val)=outRhs (6848+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outEq (i : Nat) (hi : i<6891) : wantedMask i=outRhs i := by
  by_cases he0_54 : i<3456
  · by_cases he0_27 : i<1728
    · by_cases he0_13 : i<832
      · by_cases he0_6 : i<384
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
          · by_cases he3_4 : i<256
            · have h := outPg3 ⟨i-192,by omega⟩
              rw [show 192+(i-192)=i by omega] at h
              exact h
            · by_cases he4_5 : i<320
              · have h := outPg4 ⟨i-256,by omega⟩
                rw [show 256+(i-256)=i by omega] at h
                exact h
              · have h := outPg5 ⟨i-320,by omega⟩
                rw [show 320+(i-320)=i by omega] at h
                exact h
        · by_cases he6_9 : i<576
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
              · have h := outPg12 ⟨i-768,by omega⟩
                rw [show 768+(i-768)=i by omega] at h
                exact h
      · by_cases he13_20 : i<1280
        · by_cases he13_16 : i<1024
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
          · by_cases he16_18 : i<1152
            · by_cases he16_17 : i<1088
              · have h := outPg16 ⟨i-1024,by omega⟩
                rw [show 1024+(i-1024)=i by omega] at h
                exact h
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
        · by_cases he20_23 : i<1472
          · by_cases he20_21 : i<1344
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
              · have h := outPg26 ⟨i-1664,by omega⟩
                rw [show 1664+(i-1664)=i by omega] at h
                exact h
    · by_cases he27_40 : i<2560
      · by_cases he27_33 : i<2112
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
          · by_cases he36_38 : i<2432
            · by_cases he36_37 : i<2368
              · have h := outPg36 ⟨i-2304,by omega⟩
                rw [show 2304+(i-2304)=i by omega] at h
                exact h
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
      · by_cases he40_47 : i<3008
        · by_cases he40_43 : i<2752
          · by_cases he40_41 : i<2624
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
              · have h := outPg46 ⟨i-2944,by omega⟩
                rw [show 2944+(i-2944)=i by omega] at h
                exact h
        · by_cases he47_50 : i<3200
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
  · by_cases he54_81 : i<5184
    · by_cases he54_67 : i<4288
      · by_cases he54_60 : i<3840
        · by_cases he54_57 : i<3648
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
        · by_cases he60_63 : i<4032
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
              · have h := outPg66 ⟨i-4224,by omega⟩
                rw [show 4224+(i-4224)=i by omega] at h
                exact h
      · by_cases he67_74 : i<4736
        · by_cases he67_70 : i<4480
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
              · have h := outPg73 ⟨i-4672,by omega⟩
                rw [show 4672+(i-4672)=i by omega] at h
                exact h
        · by_cases he74_77 : i<4928
          · by_cases he74_75 : i<4800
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
          · by_cases he77_79 : i<5056
            · by_cases he77_78 : i<4992
              · have h := outPg77 ⟨i-4928,by omega⟩
                rw [show 4928+(i-4928)=i by omega] at h
                exact h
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
    · by_cases he81_94 : i<6016
      · by_cases he81_87 : i<5568
        · by_cases he81_84 : i<5376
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
        · by_cases he87_90 : i<5760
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
          · by_cases he90_92 : i<5888
            · by_cases he90_91 : i<5824
              · have h := outPg90 ⟨i-5760,by omega⟩
                rw [show 5760+(i-5760)=i by omega] at h
                exact h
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
      · by_cases he94_101 : i<6464
        · by_cases he94_97 : i<6208
          · by_cases he94_95 : i<6080
            · have h := outPg94 ⟨i-6016,by omega⟩
              rw [show 6016+(i-6016)=i by omega] at h
              exact h
            · by_cases he95_96 : i<6144
              · have h := outPg95 ⟨i-6080,by omega⟩
                rw [show 6080+(i-6080)=i by omega] at h
                exact h
              · have h := outPg96 ⟨i-6144,by omega⟩
                rw [show 6144+(i-6144)=i by omega] at h
                exact h
          · by_cases he97_99 : i<6336
            · by_cases he97_98 : i<6272
              · have h := outPg97 ⟨i-6208,by omega⟩
                rw [show 6208+(i-6208)=i by omega] at h
                exact h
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
        · by_cases he101_104 : i<6656
          · by_cases he101_102 : i<6528
            · have h := outPg101 ⟨i-6464,by omega⟩
              rw [show 6464+(i-6464)=i by omega] at h
              exact h
            · by_cases he102_103 : i<6592
              · have h := outPg102 ⟨i-6528,by omega⟩
                rw [show 6528+(i-6528)=i by omega] at h
                exact h
              · have h := outPg103 ⟨i-6592,by omega⟩
                rw [show 6592+(i-6592)=i by omega] at h
                exact h
          · by_cases he104_106 : i<6784
            · by_cases he104_105 : i<6720
              · have h := outPg104 ⟨i-6656,by omega⟩
                rw [show 6656+(i-6656)=i by omega] at h
                exact h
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

end CollectiveLeaf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  unfold OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2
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
