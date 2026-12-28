import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
def prevDec (w : Nat) : Nat := (List.range 34).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
def refAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 19 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x2b80ad02b00a702940a202840a00268095024c0920244090023c08e023408a0224088021c08601fc07901bc06e01b006a01940630188061018005f017805c01680570158055015004d013004901180450110043010404000fc03e00f403c00ec02f00a0026006c01a00640180058014 else 0x50013f04f813d04f013b04e813904e013704d813504d013304c813104c012f04b812d04b012704981250490122048011d042c10a0424108041c104040c102040410003f80fc03e80f903a00dd03700db03680d903600d703540d403480d103400cf03380cc03140c402d80b202c40af) else (if page < 3 then 0x7f41fb07e81f907e01f707d81f507d01f307c41ef07b81ed07b01eb07a81e707941e207841e0072c1c907201c707181c106fc1be06b01a5069019e066819906601970658194064818e063018b060c18105b816c05ac1660590161057c15e056014f053814c052814505101430508141 else 0xab02ab0aa82a90aa02a60a942a40a882a10a8029f0a7829d0a602960a542940a4c27009bc26e09ac26a09a4268099c266098c262098025e096c25a095c2530948249091c243090823908c822e08ac227089821b085c211083820d083020b0828208081c205080c202080420007fc1fe)) else (if page < 6 then (if page < 5 then 0xda03670d983650d8c3620d843600d783510d4034e0d343370cc43300c983130c183050c0c3020c043000bf82fd0bf02fb0be82f90be02f40bbc2ee0bb02e90b842dd0b5c2d60b502d30b482d10b3c2cd0b302cb0b282c90b202c70b182c50b102bd0ad82b50ac82b10ac02af0ab82ad else 0xfd83f50fd03f30fc83f10f7c3de0f6c3da0f643d80f5c3d60f503d20f3c3ce0f343cc0f2c3ca0f243c80f1c3c60f143c30f083c10f003bf0ef43ba0ee43b80edc3b60ed43b40ecc3b20ec43b00ebc3ae0eb43ac0eac3aa0ea439d0e643980e583940e2c38a0e243880e1c3860db0369) else (if page < 7 then 0x1220484120c47e11f047b11e847911e047511d047311c8461117c45b116845911604571154454114c451114044f113844d113044b11284491120444110c442110043f10f843d10f043910e043610d443410cc43210c442f10b442c10ac40c102c40a10244080ff03fb0fe83f90fe03f7 else (if page < 8 then 0x147451c14685191460517145851514505131448511144050f143850d143050b14285091420507141850513f44f013b84ed13b04eb13a84e913a04e713984e4138c4dc132c4c613084c112fc4be12f44bc12e84b912e04b512c84ad12ac4a812884a01268494124c492124048e1234489 else 0x17d45f417cc5f217c05ee17b45d117205c316d85b516d05b316c85b116b45ab16a85a916a059b1658595164c590163458516105831608581160057f15ec57a15e057715b456c15ac5681598560153854d1528546150053e14f053b14e853814dc52f14b052914a0524148c521147c51e)))) else (if page < 14 then (if page < 11 then (if page < 10 then 0x1a506921a406891a146841a0c68119f067419b866a19a0667199866519906631988661198065f197865c196c65a1964658195865519506531948651193464c192c64a1924648191c63d18cc63218c463018bc62e18b462a18a4628189c626189462418805ff17f85fb17e45f817dc5f6 else 0x1cd07321ca87291c9c7261c947231c887201c7c71e1c7471b1c647181c587151c507131c487111c3070b1c247081c187021bfc6fe1bf06fb1bd86f51bc06ef1bb86ed1b986e41b606d51b306cb1b206c71b146c11afc6be1af46bb1ae46b71ad06b31ac86b11aac6a81a986a41a7c696) else (if page < 12 then 0x1f747db1f687d91f607d71f587d51f507d31f487d11f407cf1f387cd1f307cb1f287c81f1c7c61f147c41f0c7c11f007be1ef07ba1ee47a81e887981e587941e487901e3c78e1e3478c1e247881e147841e0c7811e0077e1df07791ddc7761dd07631d887611d8075f1d7875a1d5c756 else (if page < 13 then 0x21c487021bc8612180857215085321448502120847211483620d483420ac82a20a0827209882520908232088821208081f207881d2060814202880720148021ffc7fe1ff47fc1fec7fa1fe47f81fdc7f61fd47f41fcc7f21fc47ef1fb87ed1fb07eb1fa87e71f987e51f907e21f847e0 else 0x24f493824bc92e24b492c24ac92a247491c246c91a2464918245c914244890d241c90023ec8fa23e08f423c48f023b48ec23ac8e523908e323808de236c8da23648d823588d5233c8cb22f88bb22d88ad22ac8aa22a48a8223c88a2224888221c8862210883220888121d487421cc872))) else (if page < 16 then (if page < 15 then 0x27949e2277c9dd27709db27649d8275c9d627549d427309c727049bc26dc9b626d49b026b09aa26949a0267c99e267499c266c99a26609972654994264c97c25cc97225c497025bc96e25b496c25ac96a2598964257495c2568959255c95525509532548951254094f253894d250093f else 0x29aca6a29a4a68299ca662990a632988a612980a5c296ca5a2964a532940a4c2920a472918a452910a432908a4128fca3d28f0a3a28e4a3828dca3628d0a3328c8a3128bca2e28b0a2b28a4a28289ca182854a142848a112840a0f2838a0d2830a0728189fa27e09f427b49ec27ac9e7) else (if page < 17 then 0x2e64b912e3cb8d2e2cb872e14b812dfcb7b2de4b772dbcb6d2dacb692d9cb652d8cb602d78b5c2d64b572d54b4d2d2cb492d1cb452d04b3f2ab4a9b2a3ca8e2a34a8c2a2ca8a2a24a872a18a852a10a832a00a7f29f8a7d29f0a7929e0a7729d8a7529d0a7329c8a7129c0a6f29b8a6c else (if page < 18 then 0x3350c97324cc913234c8b3224c873214c8331dcc6b3154c51313cc45310cc3f30f4c3b30ccc3130b0c2a30a0c203078c1a305cc15304cc0b301cc05300cbff2ff4bf32fc4bef2fb4beb2fa4be72f94be32f84bdf2f74bdb2f64bd72f54bd32f34bc92f04bbc2ee8ba32e84b9f2e74b9b else 0x44c913144b512644911234465117445910d442d10944190fe43f50fc43c90f043bd0e643910e3436d0d9435d0d1433d0cd43210c643150c343050bd42f10ba42e10b542cd0af42b50aa42a50a642950a242850a03cd4f343cccf323cc4f303cbcf2e3cb4f233c78f193c50ed53698d3d))))) else (if page < 29 then (if page < 24 then (if page < 21 then (if page < 20 then 0x4989260497d25e496124e493124a490524048fd23848dd236487d21d487120f483520b47f91fc47e91ee47b11eb477d1dd476d1d1473d1ce47151c347091b846dd1b546cd1af469d1a5468d199465d1964631189462118545f117b45e517545b116b457915c453d14d450d14144ed133 else 0x4d953644d8d3624d713564d513524d213464d1133b4ce53374cc132c4ca93284c8931f4c7931d4c5d3154c513134c4930e4c193044c092f94bd92f44bbd2e64b952e34b752d44b4d2d24b2d2c44b092c04ae52b24ac12ae4a9d2a24a852a04a592944a4928d4a0d28149fd27249c126e) else (if page < 22 then 0x511144150fd43c50e543650d543450c543050bd42e50b542c50ad4285091422507d41e507541c506d41a5061410503d40d503140b5029409502140750094004ffd3fe4ff53fc4fed3fa4fe53f84fdd3f64fd13f34fc93f14fc13b54ec53ab4ea13a44e713934e293824df53724dc536a else (if page < 23 then 0x53254c652e94b952e14b752d94ab52a54a752954a4528d49d5269499526148d523148a52254885219484520d47f51f947d51f147a51e547851dd47351bd46e51b546c51a94655191463518945f517945c51614575159455514d4525145450513d44e513544b512944951214475119445 else 0x559d565559155e556d55a555d554554154a5519545550553c54d953254c1528549d52554915225485520547d51e547551c5469518545d5165455511543d50e543150a541d4f753d94f553d14f053b94ed53b14e4538d4e253854df53714db53694d953614d753594d553514d353394cd))) else (if page < 26 then (if page < 25 then 0x5a0167f59ed67a59e167659c166e59b166b599d6665995661597d65d597165b5951653593d64e5919643590964058e563158b5624588d61e586561158415fe57c55ee57b15e657755db57695d657495d057395c9571d5c657015bf56f959b5665597564158a55fd57c55e556e55b1569 else 0x5dad7605d757585d5d7535d3d7495d217475d197455d0d7425d0573f5cf57325cc57305cb172b5ca57285c8971c5c617155c4d7125c4170e5c197015bfd6fb5bc56ec5ba16e45b8d6d45b4d6c55b056ba5ae56b85ad56b45ac96b15aa96a75a996a55a896a15a516935a4968c5a29685) else (if page < 27 then 0x61998636169859614184b60fd83c60e183660c1826609181e6065816604d80f603180960157fa5fe17f75fcd7ea5f997e05f7d7d85f557d05f397cc5f2d7c65f157be5ef17ba5ec57b05eb97a95ea17a05e7979d5e7179b5e697985e5d7935e457845e0177f5df577b5dd97715db976d else (if page < 28 then 0x67199c066f59b366b5995664d98e661597a65d596d6561956654594b64fd93c64e193564d1929649d9256485920647991d646591864519126441903640590063f98f763bd8ed63b18e363818de63698d963498c462dd8b662a18a66291884620d87e61f587c61ed87961dd86d61ad869 else 0x6b2daca6b1dac26aedab26ac5aaf6aa9aa66a95aa46a69a996a51a906a39a8d6a2da886a1da8169eda7769d9a7169b9a6a699da666995a5a6965a566931a4968f9a3d68eda3568ada276895a22686da156839a0668019ff67f19fa67e59f667d19f267c59ea67a59d867519d367419cc)))) else (if page < 34 then (if page < 31 then (if page < 30 then 0x6fbdbee6fa1be56f85be06f51bd06f3dbc56f01bbe6e9dba46e8dba06e7db976e51b8c6e05b806df5b7b6dddb6a6da1b636d85b606d61b526d09b3c6cedb326cc5b306cb1b2b6ca1b266c95b216c75b1b6c65b176c59b0b6c1db056c0db006ba9ae76b99adf6b6dad56b49acf6b39acc else 0x756dd52752dd477509d3f74f9d3c74e1d3574c5d2c74a1d25748dd157451d137401cfc73d9ced73a5ce8736dcda7361cd27311cbc72b5cac72a9ca7727dc9c7261c967251c937221c8371f5c7771d1c7171a9c57714dc527141c487119c4470f1c2e7081c167049bfb6fe5bf86fd9bf2) else (if page < 32 then 0x7871e017801dff77e5df777d9df477cddf277c5ded77adde9778dde0777dddc7769dd97761dd77759dd57739dcd7731dca7725dc77719dc57709dc076fddbe76e5db876d5db076b1dab76a9da77695da17681d9f7671d9b7659d947649d90763dd8b7609d8175fdd7c75e5d7475bdd66 else (if page < 33 then 0x7ef5fbc7ed1faf7eb9f9f7e75f9c7e65f967e55f917e09f7a7dd1f737db1f607d55f4a7d05f327c65f187c49f067bd5ef27ba9ee87b79ecd7b11ec17b01eb77ad9eb57acdea97a99ea37a75e9a7a39e8c7a1de837a09e7b79cde6b7991e4f7925e457911e427905e4078fde2d78a5e23 else 0x84ba12c84a61218476117842a10584060fe83f20e483820db835a0d5834a0d183260c7831a0c283060bf82da0b382c20a6827609c826609281b20638186048810203d80f203b80e603680d603480ca02d80a20248082017803e00b80160007fd5ff47fcdfee7f79fd57f4dfc67f09fbf))) else (if page < 36 then (if page < 35 then 0x890223f88ea23888de229888e218885e207881220387fa1fb87ea1f587d21ef87ae1ea87a61e787921de876a1d9875e1d587521d387461cd87221c587021bf86ee1b986ce1b086be1a9869219c8632188861e181860217f85ee17a85e617685ce16b85aa168853614484da13284c612f else 0x8b9a2e58b922e38b7e2dd8b6e2da8b622d78b562d28b462c78b1a2b98ae22b78ad62b28aba2ab8aa22a78a9a2a58a8a2a18a8229f8a7a29c8a6a2988a4628e8a2a2868a0e28189f227b89ea26a89a62688996264898625f897a25589522528946250893e24c892a249891a2458912243) else (if page < 37 then 0x8fce3ed8fb23eb8f623be8eee3ba8ed23ad8ea63a68e923a38e8239d8e6e39a8e663988e5e3968e2a3848e063808df637a8de63788dde3758dd23738dc636f8db636c8da63678d9635b8d563538d4234f8ce63358ca23238c8231c8c663158c523118c062fe8bee2f18bb62ea8ba62e7 else (if page < 38 then 0x94aa5229486520947e51a945e5169456514944e512943250b94264f093be4b892da4b592c64aa929e4a4928249e925e48f921647c91e647491ce46e91a64669196462916e45991524529146450913e44a911244090fe43d90ea43990de43590d242f90a64219082415903e3f88fde3f5 else 0x992264698625df977a5db97665d797525d097365cb972a5c9971e5c597125c3970a5c196f65bc96ee5b996da5b396ca5b196c25ae96aa5a8969a5a0967a59d967259b966a5999662595965258e9612583960a581960257295c6553953654c952a53b94c6530))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def rhs (i : Nat) : Nat :=
  let r := refAt i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r) else prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet) (r-5054))

noncomputable def seedValue (i : Nat) : Nat := rhs (if i<2490 then i else 0)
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
theorem inPg0 : ∀ i : Fin 64, refAt (0+i.val)<9801 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg1 : ∀ i : Fin 64, refAt (64+i.val)<9801 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg2 : ∀ i : Fin 64, refAt (128+i.val)<9801 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg3 : ∀ i : Fin 64, refAt (192+i.val)<9801 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg4 : ∀ i : Fin 64, refAt (256+i.val)<9801 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg5 : ∀ i : Fin 64, refAt (320+i.val)<9801 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg6 : ∀ i : Fin 64, refAt (384+i.val)<9801 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg7 : ∀ i : Fin 64, refAt (448+i.val)<9801 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg8 : ∀ i : Fin 64, refAt (512+i.val)<9801 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg9 : ∀ i : Fin 64, refAt (576+i.val)<9801 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg10 : ∀ i : Fin 64, refAt (640+i.val)<9801 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg11 : ∀ i : Fin 64, refAt (704+i.val)<9801 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg12 : ∀ i : Fin 64, refAt (768+i.val)<9801 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg13 : ∀ i : Fin 64, refAt (832+i.val)<9801 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg14 : ∀ i : Fin 64, refAt (896+i.val)<9801 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg15 : ∀ i : Fin 64, refAt (960+i.val)<9801 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg16 : ∀ i : Fin 64, refAt (1024+i.val)<9801 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg17 : ∀ i : Fin 64, refAt (1088+i.val)<9801 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg18 : ∀ i : Fin 64, refAt (1152+i.val)<9801 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg19 : ∀ i : Fin 64, refAt (1216+i.val)<9801 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg20 : ∀ i : Fin 64, refAt (1280+i.val)<9801 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg21 : ∀ i : Fin 64, refAt (1344+i.val)<9801 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg22 : ∀ i : Fin 64, refAt (1408+i.val)<9801 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg23 : ∀ i : Fin 64, refAt (1472+i.val)<9801 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg24 : ∀ i : Fin 64, refAt (1536+i.val)<9801 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg25 : ∀ i : Fin 64, refAt (1600+i.val)<9801 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg26 : ∀ i : Fin 64, refAt (1664+i.val)<9801 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg27 : ∀ i : Fin 64, refAt (1728+i.val)<9801 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg28 : ∀ i : Fin 64, refAt (1792+i.val)<9801 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg29 : ∀ i : Fin 64, refAt (1856+i.val)<9801 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg30 : ∀ i : Fin 64, refAt (1920+i.val)<9801 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg31 : ∀ i : Fin 64, refAt (1984+i.val)<9801 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg32 : ∀ i : Fin 64, refAt (2048+i.val)<9801 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg33 : ∀ i : Fin 64, refAt (2112+i.val)<9801 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg34 : ∀ i : Fin 64, refAt (2176+i.val)<9801 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg35 : ∀ i : Fin 64, refAt (2240+i.val)<9801 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg36 : ∀ i : Fin 64, refAt (2304+i.val)<9801 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg37 : ∀ i : Fin 64, refAt (2368+i.val)<9801 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg38 : ∀ i : Fin 58, refAt (2432+i.val)<9801 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inEq (i : Nat) (hi : i<2490) : refAt i<9801 := by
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
  · by_cases he19_29 : i<1856
    · by_cases he19_24 : i<1536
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
          · by_cases he22_23 : i<1472
            · have h := inPg22 ⟨i-1408,by omega⟩
              rw [show 1408+(i-1408)=i by omega] at h
              exact h
            · have h := inPg23 ⟨i-1472,by omega⟩
              rw [show 1472+(i-1472)=i by omega] at h
              exact h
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
          · by_cases he27_28 : i<1792
            · have h := inPg27 ⟨i-1728,by omega⟩
              rw [show 1728+(i-1728)=i by omega] at h
              exact h
            · have h := inPg28 ⟨i-1792,by omega⟩
              rw [show 1792+(i-1792)=i by omega] at h
              exact h
    · by_cases he29_34 : i<2176
      · by_cases he29_31 : i<1984
        · by_cases he29_30 : i<1920
          · have h := inPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
          · have h := inPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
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
          · by_cases he37_38 : i<2432
            · have h := inPg37 ⟨i-2368,by omega⟩
              rw [show 2368+(i-2368)=i by omega] at h
              exact h
            · have h := inPg38 ⟨i-2432,by omega⟩
              rw [show 2432+(i-2432)=i by omega] at h
              exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedOk (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 4747, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet) j))) (i : Nat) (iok : i<2490) : Sat f (rhs i) := by
  have e := inEq i iok
  unfold rhs
  split
  · exact hr _ (by assumption)
  · exact hi _ (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem seedInit (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 4747, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet) j))) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  split
  · exact seedOk f hr hi _ (by assumption)
  · exact seedOk f hr hi 0 (by decide)

def p0 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 217654209002277245 297593836686743046 75226672236013202 162341906377410782) (.w4 17099778932281858 199921972355072510 163895980119234106 349103770448236546)) (.seq (.w4 163191141576410370 34411713915196818 162908068772251530 147564208201994766) (.w4 69736978174773166 194437376452919306 148132569682481734 163334228335986326))) (.seq (.seq (.w4 164172434245101278 39940578392740390 53271100055028301 163608191487771758) (.w4 145181338679451318 21186852522370754 208645265715036982 256354724461348634)) (.seq (.w4 20484479436007138 69173426904563726 353971924567970 164598426389382418) (.w4 59325371989038894 350089486848952130 163471602869801518 113899637000971890)))) (.seq (.seq (.seq (.w4 17104026655203594 101965936021147622 216811059410962206 162629991103268418) (.w4 31178325154539234 68752374173077602 50878412434900802 347977840338735218)) (.seq (.w4 45112732632027166 62284711958483494 54256374125363214 63966582174713790) (.w4 194437376452788230 208507586387317318 206959487031906850 344742931174950683))) (.seq (.seq (.w4 140254760935724654 65378784925129354 162204909650118790 200205178203210214) (.w4 144189905627059774 163467969455924898 163756440876951154 194293082877400470)) (.seq (.w4 350089486787875398 349105655766256698 239046904207147895 81418632215733918) (.w4 202175516094830130 49051963891878970 162351308151920666 31173553711288270))))) (.seq (.seq (.seq (.seq (.w4 142501708706812430 45117019008339970 274372215669592614 7535384981345610) (.w4 353499473444878 164598426389382418 163332218382915374 63970202984720094)) (.seq (.w4 203866632760039162 110278368524180362 162204909670304010 18366789854630398) (.w4 163614694065115110 25966876206895626 163894919262180914 145181338679447506))) (.seq (.seq (.w4 346289578744817346 194293082877400686 279717156118528214 163754439438701974) (.w4 206965160509773606 246083855894357599 162351307980609910 6554929741238222)) (.seq (.w4 345585865520260718 142079504633631294 144189905627061942 163467969586865826) (.w4 191763201059661426 7535384981345614 12033478351323150 194437376452919306)))) (.seq (.seq (.seq (.w4 208507586387317318 12074555701924386 216950512766749365 120545762840218970) (.w4 65378784709250458 202175516094830130 299387501888605246 102530363487619586)) (.seq (.w4 96338283377396390 73962517366642382 144890324514576250 238769676853907994) (.w4 81982084677706030 347837652532269018 110272784990144646 200205178508349314))) (.seq (.seq (.w4 144189905627059774 45117018819471010 274372215669592614 163191287656682826) (.w4 279717143233238418 163754439438701974 206965160509773606 140817182869127510)) (.seq (.w4 144893708969384582 96338781602778878 17953150347710246 162202199518814002) (.seq (.w4 201050788729131546 142780683831150858 163895980119234106 45112732630978562) (.w4 197388809539228198 194293082867703414 352266817437698 164598426389382418))))))) (.seq (.seq (.seq (.seq (.seq (.w4 163332218382915374 164311385012381406 76782953666651742 246617811529306638) (.w4 345872722144861422 163608174325473746 74664014390828450 73678319357594794)) (.seq (.w4 213716496849242794 203865547205580726 109988690376197954 200345924450980366) (.w4 347977840285258290 274372215541278402 163191287649604142 163332226973635986))) (.seq (.seq (.w4 345616454441051870 309133378665777477 75226672264580242 17948975571209074) (.w4 241298721033355786 26529147702809130 144189905796268770 45117018819471010)) (.seq (.w4 194293083011617318 279717156118528214 163754439438701974 206965160509773606) (.w4 17110240259178838 492811001205254 191760761641960726 163332218424857158)))) (.seq (.seq (.seq (.w4 163471590176794334 291513207753614962 140248268205267922 164314773730037610) (.w4 216388378789873718 163611812282831374 299286247209772630 208647773967417462)) (.seq (.w4 235108088369976882 349103688672416302 50736386523861050 163195685667284702) (.w4 271799402354251154 147987245032605282 71292589495746574 145881761876608962))) (.seq (.seq (.w4 260161431487975978 164321607048436990 270571182277202458 77056590346521246) (.w4 349109959306318350 346289578750054370 210338590988637594 200346620186269726)) (.seq (.w4 126877785839833646 119418016001101082 4156740412708530 202039348401346106) (.seq (.w4 206959478296875550 22448396248194303 296604263151767570 347555086586415042) (.w4 346993287656317106 349243695994835518 163611262374452670 115623816020426898)))))) (.seq (.seq (.seq (.seq (.w4 118012389169237186 210197857883328022 217230570350250042 146863213489491270) (.w4 211183406760793778 163191283177427490 200345924450981266 163893802603188166)) (.seq (.w4 144191872891949606 146161858429134498 15234961022985950 48063851897227142) (.w4 140812871626729090 199925778004250742 143070310903648258 346289578750050790))) (.seq (.seq (.w4 260018550801241870 145599045797220430 208931976388612654 119418015997037234) (.w4 115619482442206402 202034903085418554 211187285144442426 4156779065184802)) (.seq (.w4 3134938698027570 203163401566487898 260153253670355146 66217346915172354) (.w4 293657340213667462 270572247429485082 77056590346521246 163608139820896782)))) (.seq (.seq (.seq (.w4 73960490145746134 204425683745709278 202033107885427934 235106310253647418) (.w4 347977840305181230 195699938064017090 350086050635517922 207523764126683686)) (.seq (.w4 208789048481355570 115657346809270854 294356882991949373 116322349597664950) (.w4 200345924450979918 77059700000886726 95633930250390763 348686110459494734))) (.seq (.seq (.w4 73960490107606414 283801485441308946 162626516758501914 50739393019708146) (.w4 144196124739305958 211323452803983010 164598864367654770 146162197559050358)) (.seq (.w4 95606452158015198 338267529067301922 194855418787341886 225815557161158798) (.seq (.w4 235110635231579370 26533979522409702 17101153278562846 347977840475050534) (.w4 211183050357150254 4156779065184802 350088962800161330 71800378))))))))
def a0 : List (Nat × Nat) := [(2487,7379472325041826660369),(29,60452637286717354361888773),(821,61964827727574783943237649),(826,21468113665013550545241769540306509142309065711623),(547,589319911337127766140368707601)]
noncomputable def s1 := ReplayFast.carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s0,ReplayFast.get4 s0 0) p0).1 a0 = true := by
  simp only [s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : ReplayFast.Good4 f s0) : ReplayFast.Good4 f s1 := ReplayFast.splice4 h ok0

def p1 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 163054518566461481 212587942850794046 225815557141235854 162627117876841706) (.w4 200199887061458818 142501708668147262 143064117560807426 211323783689995682)) (.seq (.w4 332357503852941858 4156778978415134 163758635620696550 116326166903625466) (.w4 247349071527086126 356819447390418 278739578663272782 163755242630878778))) (.seq (.seq (.w4 349109959306318386 350086050635518010 208789048481486706 45253027417494086) (.w4 346289578810479134 206959439735886378 73960490311131311 43005625856758298)) (.seq (.w4 200204040294305870 146166535476024894 211323783497197278 163195260507722274) (.w4 17099731689999574 163612327730024998 346539864893497534 292386656937380278)))) (.seq (.seq (.seq (.w4 349389742188335678 105631098042783446 142215320180951314 349103740192101938) (.w4 162485826479919658 163054999840424674 163195260353324430 346289578718727382)) (.seq (.w4 131240261382640174 89863169300301878 146866202744392222 350088962793871222) (.w4 163332300021371442 206954603481339694 53692771362048507 15130952956192386))) (.seq (.seq (.w4 286189684718768246 6553336268783834 225815557161159162 235108088369975374) (.w4 145175068045549238 50740230522480322 211182934399854302 45253474242336630)) (.seq (.w4 164596021099177190 346289578718724214 206963476882854446 164033582350764539) (.seq (.w4 217089214424089898 105625140851182418 163044391150096918 145031190820098562) (.w4 348686222263649826 25971025224998642 332360579007455406 115620826879296774)))))) (.seq (.seq (.seq (.seq (.w4 17101153174753862 163893802603189818 144191872891949606 146166535458596514) (.w4 18371186827437790 130674957790551530 138141702655250378 139125245870282798)) (.seq (.w4 217372531953176202 73537603338702142 85500629153548334 140248847892815098) (.w4 200345924417817662 163470941531741878 145181338679453298 211181096286490682))) (.seq (.seq (.w4 17104559160366966 164002217347585786 162767915514142374 106893401711774582) (.w4 130714372674492462 164178704810583289 293792786300867098 204564488707450270)) (.seq (.w4 130678243558492206 347977840305182266 86344933926834234 349099861855113730) (.w4 206965044545783198 276061588241360606 225396054883638538 133779089532062702)))) (.seq (.seq (.seq (.w4 73961190435393206 114071224041539626 146160883332877486 148128841532253918) (.w4 162484769795148850 349102696533787362 206965095949079046 276058737645227703)) (.seq (.w4 106893401764991546 162484576493178002 109428360182825698 347977840274246710) (.w4 162202590474211358 50605780746048006 350090818355794470 162904529710911107))) (.seq (.seq (.w4 109850022891819546 113229865908506650 343472088852925594 70584856347479022) (.w4 162059778536572898 144190558495903362 81421097472304802 17104559231011222)) (.seq (.w4 346289578749929154 162872447676126970 148130632560089910 342770643333580771) (.seq (.w4 65514844929203258 119282939343707195 85500629142145066 254247244212934946) (.w4 18368241688578018 140809487349781050 257480779108520054 225536775115049366))))))) (.seq (.seq (.seq (.seq (.seq (.w4 46796175000016758 54254527303321534 633333882095498 207523768293720074) (.w4 55522629420259086 47929621121009186 200205178367444230 142501708601694746)) (.seq (.w4 146166535645893158 17104559405995450 259985184217962234 246788196112734642) (.w4 66226422492631102 163046933739937002 119563774248814650 204425134079675714))) (.seq (.seq (.w4 76923708340374826 200345924400519026 347978441600473626 147287753851999678) (.w4 163468136903415406 163187413734073970 162343327856139414 67916491990565350)) (.seq (.w4 203297059846981566 83388875335468922 273530861387059730 144889804821172734) (.w4 70586986723222778 163894914918582086 146160312239853570 50601292626466234)))) (.seq (.seq (.seq (.w4 142929603478491686 81424494808205402 349099861855111574 69737205794539402) (.w4 634746825408514 164598430608066090 208648323900184366 241476661597377058)) (.seq (.w4 302238719081784909 75228536332817982 17104559160363274 200205178429974210) (.w4 164603176498827826 302275256516679470 83391972250163917 238769543576883106))) (.seq (.seq (.w4 208789087120597390 200205706619590442 163893802603189822 347977840475050534) (.w4 257484215286698042 206954998616230294 194574599744104130 235108341781042678)) (.seq (.w4 162906080376038959 69599633930651618 339960008089469450 163754005678070194) (.seq (.w4 164174800770765350 220474017936874191 310400995338951374 66218180412516054) (.w4 83672441964010730 74102675080020114 220754028458870838 215831291522780486)))))) (.seq (.seq (.seq (.seq (.w4 118577572499361322 211178948802448606 55249959084169882 86349078388343998) (.w4 200345924334848266 163893802603188166 195846869036896258 17104559262208058)) (.seq (.w4 257484215148810330 346289578749923442 197777986193135354 231444476849625958) (.w4 164171927347462146 349811108490321742 128848814937935506 211183406763284146))) (.seq (.seq (.w4 163755242630878778 349109959306318386 163191283310727226 17945573944007830) (.w4 350091131716961626 282009058363904550 128990883930252301 246086686125264426)) (.seq (.w4 70580273720660538 336855189267353718 164594178410223002 208649698391041722) (.w4 17945501054210594 200345924467102210 144190558461958682 163189578396673698)))) (.seq (.seq (.seq (.w4 346289578749926550 162875089081014010 113931422889748138 162067981802736498) (.w4 144891299446720298 233836292586276338 67626139132429838 211125559951370)) (.seq (.w4 69596824802494398 231027006159919974 145175716651932954 17104559262209470) (.w4 114349417641742450 202173037780737270 310401536677844854 164172279518531114))) (.seq (.seq (.w4 119418015997042022 128851336211535538 200344275149985986 163331965067137566) (.w4 349109907784664322 347977840354857010 262169440357781594 162061655315912993)) (.seq (.w4 71006420162646550 69601437582695482 211108430415546 197250653320316798) (.seq (.w4 65521300387206650 310401540799792470 131240321704729958 128849064088373302) (.w4 119457388047701682 0 0 0))))))))
def a1 : List (Nat × Nat) := [(121,7379472325038739546129),(928,10491840826303972296435065321122784363454353077735669180040055855773827089),(1806,34897432801892314169702271050075282080257987428407),(1829,596747551572840043943687454737),(2147,4766876350119155853885548414730257),(2443,1594350691798564943),(1543,4888555942484705734578225138728977),(848,610332466977726043798849794625474739456138927401992266207040700736803295972572178966726801224863647546809037924964900874)]
noncomputable def s2 := ReplayFast.carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s1,ReplayFast.get4 s1 0) p1).1 a1 = true := by
  simp only [s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : ReplayFast.Good4 f s1) : ReplayFast.Good4 f s2 := ReplayFast.splice4 h ok1

def p2 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 45106573435015713 200200621428510770 163471594346452542 349109959306323570) (.w4 17104559405994042 257484215148810330 321521596652033786 163046641882801075)) (.seq (.w4 48206801206316910 248054773374714366 116182690145051022 360238247384778) (.w4 343897075811947930 163333833332430638 164314382892344242 163191283361847326))) (.seq (.seq (.w4 200345924450983062 163471594366638618 349109959306323570 17104559405994042) (.w4 138987131581994746 246081759827658750 17945500881462630 92260993647839902)) (.seq (.w4 200346079165091430 109986559884859930 26533979461199554 162351312364311082) (.seq (.w4 346289578749788646 343893738571235722 261426054528700974 208789087120331294) (.w4 163893252814870066 261465752859383546 206253046279772181 336824236548626438))))) (.seq (.seq (.seq (.w4 162204969720547306 163189359309692166 50459412720588186 200205444668919854) (.w4 163893802603189822 146160282173510182 349102696388830942 163608139965859974)) (.seq (.w4 17104559404031126 114774373651289850 129833148470332062 200205242818696882) (.w4 228176892706494014 164179276128520150 144892523712418330 83538181286469790))) (.seq (.seq (.w4 96197017559566394 129833148578073246 346289578889254598 162202590367782770) (.w4 55239474980136654 163332093828341490 349102696453838234 26533979405619718)) (.seq (.w4 350088962847216170 163753069514919938 164141357001938682 162913806963253726) (.seq (.w4 89581587060300642 304631308055813062 91135488955324458 114351822845970658) (.w4 202316412502214702 225819594543138870 54256429960861382 86348824985272338)))))) (.seq (.seq (.seq (.seq (.w4 164594178457929994 194148827882131970 204426182176216466 194574562157467510) (.w4 162627126436759686 163608139840159942 200345924450983062 142501708601694746)) (.seq (.w4 347977840475050534 350090474572031682 257520735083500038 228207540387383165) (.w4 144894254393004570 113934523887716918 71285322472426142 217655540314086342))) (.seq (.seq (.w4 81419272219073338 349526515316494850 163467402351806022 145181338679453298) (.w4 162343040057550530 85641701675827686 73678517053229110 257483716941256738)) (.seq (.w4 163899489057052218 208789048481355326 206959456822039110 346463147243767947) (.seq (.w4 147006553752018501 13730604790120814 7252277765282710 2892001206932026) (.w4 162210325544772898 129417142273386102 347977840305052186 17104559262344898))))) (.seq (.seq (.seq (.w4 163468055203223022 131241884836767346 211183492621077894 208789048481486398) (.w4 146864549294314054 350088962760055958 295660594564240954 144894219991974253)) (.seq (.w4 204711187544481958 285068269013768738 7252277765276038 334462729333314106) (.w4 235106924563857918 349109959306318382 47922495800939966 131241885069546022))) (.seq (.seq (.w4 225815557197729158 163332304316340082 163191047103649582 206959478355726414) (.w4 197566359195815994 164173503796023833 66080775662013606 226381264651361222)) (.seq (.w4 197527549625703674 295624057149264394 144190554086117930 195846868848027298) (.seq (.w4 207805234501849606 225815557151198386 211323972411132130 146161991487787086) (.w4 211182715315758814 194293125833232930 130646208409309726 142918934595306366))))))) (.seq (.seq (.seq (.seq (.seq (.w4 286472581379196798 23995744096027338 26529684635062826 162627143561315994) (.w4 110271178745254462 211183050373009434 207664497191096866 45248565095896878)) (.seq (.w4 163755242596275602 349109959494537766 162351376731280830 257485258830447078) (.w4 162622299112773099 163470941701088914 223003534933698162 200350498541081138))) (.seq (.seq (.w4 75230297356701774 17104559155779050 345163652274427642 345729296056649862) (.w4 276621829098244502 17104559405076434 85646048144722242 208789087140907062)) (.seq (.w4 163894829089100322 146865683310776378 75265687833877654 246089645314212225) (.seq (.w4 76782833456552787 211468596908856902 162351346616966838 238763393192886758) (.w4 223003534803014214 350088962760054250 200206934964901438 4303034575984378))))) (.seq (.seq (.seq (.w4 248057440635523598 246084474185129654 75229137492444506 163755242630484522) (.w4 144196124739309522 195701454330209954 202175567463911942 96342097259728522)) (.seq (.w4 208789087140907062 163894829089100322 146865683310776378 238802649302768790) (.w4 162210553206210933 13585524946442158 216946840771435402 162632778613721222))) (.seq (.seq (.w4 191760684294406898 208787003960005190 223005153963345974 146865592978577010) (.w4 146156403646733462 347977840477677278 200205178509005350 206959478268433982)) (.seq (.w4 347130919897962235 164598855881139758 203016211988715310 142925720582559730) (.seq (.w4 215682714741737918 200770082423379594 200205178292607166 87754185664038998) (.w4 24981782731986483 15272085555675955 38921425294139378 143065590604693814)))))) (.seq (.seq (.seq (.seq (.w4 4891128088561066 13582557316186485 244531852021399558 244567070886396318) (.w4 287774351623657497 279723336634139925 10948702775219738 30646608172620045)) (.seq (.w4 131100829499723281 290592224035540554 286580974622417033 291995866593820682) (.w4 348927050584366733 298972260217061838 337947366146377050 68724204490787010))) (.seq (.seq (.w4 143060835895285218 299844721566979555 268500136174096246 148133742204881257) (.w4 204882964636830082 138388063057026261 213327368626313138 130964412816494213)) (.seq (.w4 48068914410000474 54966654362263394 54113566420305162 208649689618646526) (.seq (.w4 79730336442779139 337560985436850395 146579651051985278 61862116058957054) (.w4 44974292941209602 210615895512483071 194292545971493326 123923617241272363))))) (.seq (.seq (.seq (.w4 116886274507345142 228880597322372810 292634687950750790 208504167434879438) (.w4 292703153012150386 216386282859464905 75120925882783310 77343163582979813)) (.seq (.w4 271737197152378154 245770272654695177 245375813134649214 23968046919652670) (.seq (.w4 144045487404418134 283939693348291183 338694891191705479 234826535139119074) (.w4 45389517243883306 71566273440448514 281833985772195870 234857068884466794)))) (.seq (.seq (.w4 210052279818854297 16255611827815871 45669325757547970 146443767005519630) (.w4 67766489172383126 210052288621249998 125052174570459202 211218234739330362)) (.seq (.w4 197775812749624613 47505316854040102 146195526396352970 54960104721290741) (.seq (.w4 279717298084157271 299981971504432650 48767745361516326 84656036883629579) (.w4 210615904102975874 192740721716989922 104605392138343794 78876518))))))))
def a2 : List (Nat × Nat) := [(2284,42374051305521270183649125625756901522),(1452,40213568950356441942450745388546744366),(1748,163141217664578169709718296472195921940568580999585797),(1470,900814492802580497),(1949,42014378566692061715882013),(1420,2746540341140434989405157096401377926616740997550813831184),(204,713261086354096529331167653867463630782478),(34,2430993581780465985975482438316972623020662789),(1737,956362531746037029844233720103524547164347407232273596428),(2044,871547570758171732196127793184),(77,172883881588731576732251552915646350376974),(217,28685158892372713271670516375396111304992252706830),(2064,347129557522870604564332272939443481092202),(992,154147450979888773274804411),(2074,412456458641535951152515412931085498310670),(845,11034257294892063879145595253956742),(2479,10478043400280478031877),(342,85837312270834131414523909),(2124,1337038113950321012995085418636),(1400,4259831658152691902705889576060619688985747470),(1907,5172623587369671175474063284101262),(1455,91057290342281747311596099023718834318),(1845,311995348418345476556463915042),(1515,18816832016892861202647),(1042,10953135086234309362369270004711629),(384,58654781776913233422379384667248386082),(566,90059659369475793239483295513590202396),(1631,280413940303260351132727984146281864093707),(319,95791385763425881903454300989298548316254104453382148),(1034,2542591243653016002206147054219634001719173126),(1456,3310381203849190459064025080137353497854212322959905521740),(1458,5731464398408496241675565937583354874035453963),(2079,3166878702405244224049277359629107813056487429),(533,2698708707881729685561039580952072020158406672),(1930,7073296035746169894876528063974820236232742800138689193686419497942255938273131331596),(1730,1109252612881075128477039140928),(1743,2832537666109469553046409967713090970575142923),(155,481890012493038047173515062628178706317326),(2017,699654776586489240870222211663952080912395),(2406,563575062445084998686282737827785919807622),(1994,23202754745134564136426219834725076601445051285536),(1668,46953572468141145306788621439561830379329312374790),(367,38387601089832676036435974),(1381,20937653366020444140428393987348602885),(1492,38085369607907421851385934),(1500,162609452016261472885948562),(1037,103971162662587912732344344),(1038,190077058360971306775299545030896415917935219127369754),(1493,10425475487314616763109085802905634),(386,309519467786228262662035488785),(1496,1361011702638167784603148765094771260038485754199304880144),(524,91277957943849736762253323),(601,4432315)]
noncomputable def s3 := ReplayFast.carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s2,ReplayFast.get4 s2 0) p2).1 a2 = true := by
  simp only [s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : ReplayFast.Good4 f s2) : ReplayFast.Good4 f s3 := ReplayFast.splice4 h ok2

def p3 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 307309821402745449 258749989312825703 73961370622173706 202173402906691630) (.w4 255933113525242079 41729955935092758 42328713061276442 70130179431537689)) (.seq (.w4 14568428151047350 148130572332500630 67348972237134955 36952131417474338) (.w4 12884479142860826 8092820095043454 49051530865217502 70581411640841526))) (.seq (.seq (.w4 210166385243264394 222756780212033722 288019276426452341 331936781733011234) (.w4 194154161971987966 191615587207157130 60131654259901870 43850205262975062)) (.seq (.w4 51018698930592670 87895210914156874 207383692349607910 210899874581123026) (.w4 193448417465929678 147004797211285883 210896485870666974 38493526342796659)))) (.seq (.seq (.seq (.w4 156293754942981554 268602021405200270 55239474981836582 155591660802610678) (.w4 258296673668241258 156293449835548542 44693565243855198 289434841892986622)) (.seq (.w4 194012746056667466 154609521944237862 55239474957979618 208649174221526518) (.w4 193448417437225286 16435845737681234 143200697271390345 201331116979717626))) (.seq (.seq (.w4 44547888470103946 210899874574700866 201188592627910139 9963639276901978) (.w4 220051328719196469 147002129854566750 142362951084737758 152357911201646714)) (.seq (.w4 16822658974290106 18933927402340854 85785729190139486 211605284225223862) (.seq (.w4 47359494165038274 79588409158600314 53836614300011710 54263692753962322) (.w4 191620127023759370 156013941995280170 155872925333919118 80994727482431042)))))) (.seq (.seq (.seq (.seq (.w4 11900583574929931 57783242517319994 277749773546754130 43559560653641282) (.w4 353624028939782 194153732659414562 156016896834864370 155591450357208390)) (.seq (.w4 270889237526288234 215541995376938365 142078856286248438 204145944012199510) (.w4 146581815817865550 148275334307842166 307724058079331834 197808225658406406))) (.seq (.seq (.w4 210899874581124422 201751933529559378 18372360556447998 21748453875949191) (.w4 287324389575170158 274935281267179838 4716043797860702 42860928388370374)) (.seq (.w4 47359511355523090 47922757651466086 353499717371290 208649174268970530) (.seq (.w4 194152126353838406 288619876186263874 286759347842254441 286793741806010686) (.w4 156293716304924981 156431872299702374 154608882094513798 42860928388374538))))) (.seq (.seq (.seq (.w4 211042158104873898 50460507946554986 55520958770120018 55239474971215170) (.w4 155591660844291574 155450480941143914 16818573582636646 271275934910578818)) (.seq (.w4 150632576680004762 271275930573809046 321378777120309586 155167846323660294) (.w4 72560433842950490 15411178297952254 55241003969871882 201471562362855978))) (.seq (.seq (.w4 155450480941143650 210899874581124710 148974722487094186 134092166854017306) (.w4 13588595772302665 44549340152534342 99825492881244238 342493965903925038)) (.seq (.w4 222585436857110830 48912429931495926 155309975380496570 142357306592830562) (.seq (.w4 17945376375775598 285627125606975174 154746905056183842 134201306511511630) (.w4 74242845551429834 80856163177400374 335874562257520886 200486691996372934))))))) (.seq (.seq (.seq (.seq (.seq (.w4 211746021789079130 42860932687402382 71991994993018098 336156256270487866) (.w4 155451984079945806 155586833267889766 11198631300241258 7815652159361210)) (.seq (.w4 133490047042388342 104648297722220682 155025687354739646 201612596207363402) (.w4 156293505763841930 156150457530386430 2746556569560402 210899874613495150))) (.seq (.seq (.w4 327711981319688514 335909798104994130 304348896767183637 144889487071585798) (.w4 335874386101207414 148273096710357310 72554910515663194 48906361268408662)) (.seq (.w4 210899874527124230 327711981319688514 43700310076133714 307723916353404942) (.w4 2745873837137678 194011388847526074 155586652773881638 155309975380498282)))) (.seq (.seq (.seq (.w4 86209727413462114 145034631131367778 43840468640925098 230462037519827078) (.w4 131240321524112082 56512159810521242 125328054151745618 205407130946962666)) (.seq (.w4 307723916437553166 164457602873499406 201331095460844854 211042025064699566) (.w4 44544723076191626 201751933545156934 314166278429413694 11896967212502102))) (.seq (.seq (.w4 235946543419556170 130118841115283754 125328990483451538 146861302309392730) (.w4 201612570437555526 201894384674346670 155445915442943854 210899874433799782)) (.seq (.w4 147005063568625982 277888414975436035 110270457187214406 11897091764064566) (.seq (.w4 220045217114161482 58337452145182726 197808225658406210 191618576799569638) (.w4 156013740177036866 194153805677662278 201751933388658474 155586833260679134)))))) (.seq (.seq (.seq (.seq (.w4 333381926517675882 154604621351027933 211886746416909958 210899874428290242) (.w4 327711981319688514 134618582871413070 59325582393936854 201612600355527366)) (.seq (.w4 280278714543047874 155586652879263114 201753037300111210 205410188991859622) (.w4 155309979727237198 241195105000694882 201470080495198937 85642517803243098))) (.seq (.seq (.w4 148410664550565847 142356113356558634 152320524649042246 11615560956578918) (.w4 333484838139922070 220051964588393694 73959966172057158 197811021873090026)) (.seq (.w4 43418857334965786 333345294810021894 204286582707130702 194013068189307218) (.seq (.w4 44544723076322702 164453295076872514 155310254553501814 54964025016034402) (.w4 43418857334972786 194015181165494278 42860412996490638 143771940876360039))))) (.seq (.seq (.seq (.w4 147145762214845854 134335279148244298 156290666738941962 57075345986887422) (.w4 200487533768410694 211042025064699566 208649689661642122 202454749090612466)) (.seq (.w4 194293129973665010 155591450357208878 204149727835395946 72554909483505210) (.w4 155448926099413918 155310254553503334 83249932217328738 148415041097894198))) (.seq (.seq (.w4 333621774659158086 204145944012199510 191615449889444178 201751933529690698) (.w4 155310254553503534 121810849662706786 301248604603059263 47929651319080210)) (.seq (.w4 208508509756132414 194293129973667142 155591450357208878 110313007474481002) (.seq (.w4 333762245860595557 142499337841609010 83670852933981782 73538058644162614) (.w4 210796013678956002 0 0 0))))))))
def a3 : List (Nat × Nat) := [(601,42373929479832633864232487767910858892),(567,676523719408917364368347353502774102933610),(300,17539447065824830594436986960649411067388083945478),(1798,89616640704576),(1818,174245675832672498059312635790743222566923),(2358,10466037830037673730749250014519307),(1582,1272641050697549021994507812898),(363,2576175536713696723859256725708811),(1630,1348161079442497334612836054579900969665012443738176152812769832869932),(348,3040721111878766670145667001241263120191100922213177606156),(1908,3040651512156271435504584306445364896617478570572402491426),(116,3040647019591158384454854099805641949598725393985371734027),(382,67797767690915079932968960826245087276),(70,1837579159624425619),(130,6155279291063961299493704815372630161279426571),(2037,1786246224989800208471200905276685689191216055978738109475325691011083),(952,751376866584956213317102715156485433032715),(1729,705687481815761644185920446475),(2388,425898527045059569254568132619),(1168,42538784828326739958797719743034916875),(1563,675175716432847149971633373752859560345611),(501,1356849990503449917553839841422),(1717,8113560589314472545613832561745931),(2368,28581586611676828119780356380988375051),(1625,18819108411833162047554277870501284567507926089739),(828,91055606649707092664621355896066392076),(1713,479146154292447436041327362356639907414060),(783,11115186361630391834729615234269198),(1497,12706337543226617063446898971103953558651048708089505867472924)]
noncomputable def s4 := ReplayFast.carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s3,ReplayFast.get4 s3 0) p3).1 a3 = true := by
  simp only [s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : ReplayFast.Good4 f s3) : ReplayFast.Good4 f s4 := ReplayFast.splice4 h ok3

def p4 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 204286582716700517 242711756694919015 153902875368300022 61581720213458946) (.w4 48767156910625114 201188704404571502 147283141115319866 56507658642200390)) (.seq (.w4 494481774542850 208508509871342870 125328990456449354 50463780658157262) (.w4 194293130112209234 155591450357208878 155309979727239018 242743217372603490))) (.seq (.seq (.w4 215541995376938365 2748910206257554 242703119647838154 125328990463659398) (.w4 56506116798350554 279725149094875214 201185796576579818 204145944011282014)) (.seq (.w4 201892400399455918 44549778239199086 194293129973667142 155591450357208878) (.w4 242746984016844650 241861464817469645 142219761250667218 61014419436673110)))) (.seq (.seq (.seq (.w4 44122531932609866 155169117539729418 53840200409223246 110270079207017962) (.w4 208649251584415298 44548176346416322 194293130112211698 155591665148694850)) (.seq (.w4 204149727835395946 116605095839042623 150669739816322554 156013736002653246) (.w4 194293130112206066 155591665148694850 242711799644755818 301248604603059263))) (.seq (.seq (.w4 47929651319080210 194011388895104062 164734538115913510 201751933543191954) (.w4 327711981328208198 155163650000722675 144188539879100538 59606580605030698)) (.seq (.w4 248332636230979670 44549340169181054 195562146885993666 44262169913921882) (.seq (.w4 194015163987984398 125328990507964198 47930505867761358 194293130112209234) (.w4 155591450357208878 155309979727239018 248372716906816610 130403627510342925)))))) (.seq (.seq (.seq (.seq (.w4 82546937257724922 148415917076323390 211604962174375510 195559204729722758) (.w4 492811035545786 208508509871342870 73961555258444106 125047502607158762)) (.seq (.w4 47930505867761358 194293130112209234 200486713489299246 156433972521539246) (.w4 210899874618082726 201751933394162010 242706555650249022 154741862770058511))) (.seq (.seq (.w4 107879831182315834 9924585076755438 152358516739868978 146438913608844770) (.w4 83671050389887890 125330549527742506 146859580027503786 307727116196971794)) (.seq (.w4 47922607331548942 200486700595220542 201892688207222362 191620453570516846) (.w4 201751933529690698 155310254553503534 142217762837996642 152352585390035522)))) (.seq (.seq (.seq (.w4 50878159013089630 194293130121385558 155591665148694850 155876769329518442) (.w4 248370844159777522 45530018648891149 37647722678386694 107456325941530934)) (.seq (.w4 208508509756135082 208789993330902210 210899874574700866 82967380129812714) (.w4 248763683430536538 201471854467687690 48772946427713194 156013430941355998))) (.seq (.seq (.w4 155450485244237126 155591660860282470 125328990463661930 155309979727238862) (.w4 248372716906816610 44270386325947613 15551498906174782 145039569240424882)) (.seq (.w4 53135159998746934 206252097190041182 73960752223163790 201894367540481514) (.seq (.w4 333342610432661058 343333876925012894 44548176346419434 194293130112206186) (.w4 155591665148694850 204149727835395946 135886471099483619 43846442817622102))))))) (.seq (.seq (.seq (.seq (.seq (.w4 492591987884470 52996200655947026 321238052692234590 83108117623017706) (.w4 148277116744832346 201471854547114910 146582855283447462 191615449947116938)) (.seq (.w4 208789993330902210 210899874574700866 83672798411954930 73961787238190506) (.w4 201894367540481514 204286582833877310 215514083611969854 139403113036582858))) (.seq (.seq (.w4 51018879420272874 248333838975305126 205410188991859018 211042025109657154) (.w4 201751933529690698 155310254553503534 48772946531394658 92541077021825939)) (.seq (.w4 144047656266042898 131098806636316718 147145556002408290 43848173880808798) (.w4 60730260030432514 333625807542093122 307724204110577674 248335780120040950)))) (.seq (.seq (.seq (.w4 156013735878661690 191615449947248014 208789993330902210 210899874574700866) (.w4 242706555650249022 57745134279132522 55248180815922810 194151847103239670)) (.seq (.w4 59603663189151854 495564105257258 279720407450983582 156017682777309490) (.w4 191615449947116938 48772946531386562 208789993330901070 201751933545156934))) (.seq (.seq (.w4 238305104303821118 22026157953847322 154608392351326546 45814452744683534) (.w4 209633138467871902 230036775531513242 79168039168707158 205412658645895222)) (.seq (.w4 200203674950502246 204286617075127902 194013068189307218 44549782547666318) (.seq (.w4 194293129973667142 155591450357208878 155876769329518442 268748676194999026) (.w4 140811136398992426 18507493111828714 131240166769365130 125047515477511346)))))) (.seq (.seq (.seq (.seq (.w4 155310254595313130 53797470919140450 114776157030908442 265228273046326006) (.w4 50464570928729978 43281117923844650 147989358152844906 353173058684098)) (.seq (.w4 265787228741633570 155868119352017422 191620208766950130 208649698251706954) (.w4 155586652914782546 155309975380498282 133915724400403554 154601774033864954))) (.seq (.seq (.w4 265224570717407130 43841490747072186 44122531935880826 55241003925579018) (.w4 146863458375901738 44269518574787970 204286694384537710 44549782534295890)) (.seq (.w4 194293129973667142 155591450357208878 155876769329518442 155129248426040050) (.w4 18367885147308570 131381947994540294 333625622962572962 44548176322299290)))) (.seq (.seq (.seq (.w4 194293130112206186 155591665148694850 204149727835395946 270291080589840358) (.w4 211886746340360730 49012409371791678 152352671274829990 18085293527468342)) (.seq (.w4 143201723881559638 121529370333218870 53834552528276866 43844218086687258) (.w4 197808225658406118 155868076351887146 50455749243247346 164739077863186986))) (.seq (.seq (.w4 155590037362644370 327711981319690090 146579445079021226 142216727722296682) (.w4 18089502547056390 53834556823505098 155871138558444058 204141215376284402)) (.seq (.w4 44122540618745046 208649363114754058 307724058076190094 164734538115912018) (.seq (.w4 201751933543191954 327711981328208198 87752085414643975 98735596706270870) (.w4 248758246007578582 320579126 0 0))))))))
def a4 : List (Nat × Nat) := [(1497,23112604126965013790953262654631303707720329830428),(1724,6346342052630226108430),(346,6346342043833864650766),(377,26218116681260161607272252440260571210974442397707),(473,1551065846434393188926787492139706647305209468679505551372),(314,76470904432695517712318478),(577,425895806888074868453007433742),(2445,163162611433764745344988910780680785982738215272503567711752090623456830950332704567581595112329683309518119906836491)]
noncomputable def s5 := ReplayFast.carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s4,ReplayFast.get4 s4 0) p4).1 a4 = true := by
  simp only [s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : ReplayFast.Good4 f s4) : ReplayFast.Good4 f s5 := ReplayFast.splice4 h ok4

def p5 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 43844218086696501 333619562662659706 55522478902280210 204145763722528290) (.w4 194153831456510290 191615449947248422 208789993330902210 210899874574700866)) (.seq (.w4 242706555650249022 81312434810062186 72272675354644793 155310284670439542) (.w4 248728830857389154 270327378397963530 2748978865703221 493914836897738))) (.seq (.seq (.w4 50459039137989910 156013654274934186 42855924755535242 155450927653392970) (.w4 155310254553503334 333619857945109602 121535722835084714 131241425305274610)) (.seq (.w4 125047515477510474 146861302309391850 200481903074937094 156013740177036958) (.w4 44549855555948614 155450485244237126 210899874581255782 48772946691428670)))) (.seq (.seq (.seq (.w4 121529361868686571 75790850759532022 73678332299643206 80715417163858430) (.w4 249318103698182458 203723662826477142 333619567051739206 191615578643435858)) (.seq (.w4 201751933529690698 155310254553503534 219173636225180770 499953561309266) (.w4 279724191317168130 208790427149866386 191620247544857794 285628770724652383))) (.seq (.seq (.w4 12883774643308390 201894161377469702 208649689661642606 155868076349523186) (.w4 150660029038009094 48772946696938754 155450485244231750 210899874581255782)) (.seq (.w4 44266469435969854 205408612786536959 307732789839990414 333341338948796734) (.seq (.w4 204286582839382134 191620530887266642 2464394478424398 194293129974976634) (.w4 155450992041858862 333663401494386278 131242726874091705 125331503010484090)))))) (.seq (.seq (.seq (.seq (.w4 146859584322478414 156438254841038102 2473087313577370 155868256600920186) (.w4 156013740173630194 208508509807384170 155450485244237126 210899874581255782)) (.seq (.w4 155135304589709630 66641853024110598 122935839150908122 73537805241092474) (.w4 97749987723774006 200486700594303310 208507062397113946 142357277330446122))) (.seq (.seq (.w4 4719424076846422 4015547465404650 204144324933262066 155450485244237126) (.w4 210899874581255782 313954913425101118 155165337990797257 248760522277457894)) (.seq (.w4 334331483825702394 212025787368673466 209775074033080190 4578617678041386) (.w4 164740636794753146 208790220955522450 327711981328208198 155172497773200627)))) (.seq (.seq (.seq (.w4 53842261993523178 197808225658406406 80857511976046670 44546045797664822) (.w4 146582855283578434 142361817263707534 4719424076846422 4015547465404650)) (.seq (.w4 155450485244238578 210899874581255782 125292909744427326 146861723216185398) (.w4 47922607572717754 4015667858441458 191621497199460482 155591222773617226))) (.seq (.seq (.w4 201894363250757954 146588095098066534 146618039655667266 343048854139109653) (.w4 68752374069002266 297173823116745718 297208320373884910 343190789979836061)) (.seq (.w4 297171963563674330 209914682180833630 145320654596800646 164739597603115346) (.seq (.w4 208790220955522450 87894910328705350 209949694613459274 124767775668244125) (.w4 155873470781001254 211886746338791754 156438804454215131 147144851823992886))))))) (.seq (.seq (.seq (.seq (.seq (.w4 145317575103284446 146582846585247122 62136947632308226 9360728750622654) (.w4 55520958493425698 155591660802610678 155450480941143914 143764024034694758)) (.seq (.w4 300685684879590466 1200917957378522 156289451119149698 196123688127889418) (.w4 197815930880860066 9930104113533006 200486661828447722 145320654581864110))) (.seq (.seq (.w4 195560703812637010 208649689662428574 201751933529690698 87896997631301422) (.w4 286858223357727050 272256677802607222 280983548764161978 106613404249818762)) (.seq (.w4 156011940676311138 208508514042319178 155450485244237610 210899874581255782) (.w4 192882425431691614 59320866650261050 279725149094875214 58903408482918394)))) (.seq (.seq (.seq (.w4 242002636111417694 124484836153825458 87890598054005066 155730792024053334) (.w4 142924900303048774 195419927685961598 208649689662428574 201751933529690698)) (.seq (.w4 1237889176508206 83670754213431605 142925067856975446 147141892447705267) (.w4 44121428316717234 284929030212620634 18231541605140002 9930104113533006))) (.seq (.seq (.w4 222437857426214378 301393796121695810 146582846648684578 194716283178653070) (.w4 4017385901331878 194293129934868602 155591665148694850 27803064107898730)) (.seq (.w4 300685835268981834 352314026690238 307724204335764946 195560665159636470) (.seq (.w4 4017385888748958 7252380850102627 291119770303139450 59326922423210334) (.w4 156013615569897090 4017381548691786 208789993330905210 140114415447344791)))))) (.seq (.seq (.seq (.seq (.w4 146438754858893326 298583629154947422 155025597006677342 269866652974916146) (.w4 83670754078035602 146865837720274998 143203033800843618 1200797697777570)) (.seq (.w4 194998153304805962 155591222761166262 211884723417457014 211604975069239150) (.w4 201471824359003750 156013740177036866 195981417289814346 261286973916549086))) (.seq (.seq (.w4 156433663348117390 22029842927391018 196544629100976542 280569836157998538) (.w4 15129325137625386 7107472942759950 118435061259248542 3874827289170250)) (.seq (.w4 73961787261264518 125047502710579722 155591742406989518 193448421724067606) (.seq (.w4 1237687354855742 230743838905146625 148970951413670686 146582846617095766) (.w4 310370042624282950 256073558856372306 284923060214761018 155729645262804430))))) (.seq (.seq (.seq (.w4 131242469152198726 146868925753921386 200486455739487858 207944387251607098) (.w4 285910327206519139 49510392407197054 122094047068232825 155729645216405150)) (.seq (.w4 205410180401532998 207944387328151630 155309721977427570 68724256151115330) (.w4 49752843220748250 282530991057207318 300690417763293598 192600762677925326))) (.seq (.seq (.w4 146578130808542554 152348449438765118 207944387276644998 155309721977427522) (.w4 49328513337696611 240731660730040538 209493732295115542 59850153642366330)) (.seq (.w4 7536497518773322 493042974523498 207941157362663426 341465863488739102) (.seq (.w4 153871682136508378 253820895763962082 118436976820034670 156016995708637514) (.w4 155450674263036230 7501112209249658 3507950 0))))))))
def a5 : List (Nat × Nat) := [(1920,296747493915425782391092228376835513237515),(1041,94567865786412),(886,42041663162076206911108785663783075884),(418,197473303500306941472595111635923653185954995918707953983864274978),(1580,1356848781503901875074921291920),(421,24908961997536063966854906541275644278335594781496093939326988),(2141,60754868822742433958035490),(8,180355880722072412349673500174827386909035785760112651),(2024,217232213704811372841705543095071271115537647772110990902537887758),(351,215077399340314649961544063138146533195790),(2136,1477475374875284111010267454710057165410014292474939539467),(357,1605807479704424915600170122911917833332047883),(356,261165959335113190882781388475012138764589593266364430),(2426,19914721740388450075444287886146240395280640106510),(1592,371176112186126418464028430254315135867283604494204939),(26,4333841)]
noncomputable def s6 := ReplayFast.carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s5,ReplayFast.get4 s5 0) p5).1 a5 = true := by
  simp only [s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : ReplayFast.Good4 f s5) : ReplayFast.Good4 f s6 := ReplayFast.splice4 h ok5

def p6 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 256500912266485665 341504289464061838 144895229345465722 142221101132744062) (.w4 50318408764432738 83672442013550634 306602886955732450 201471824359002190)) (.seq (.w4 146302853480519326 202175851048932802 155165754662260006 86487835900053958) (.w4 156016995708637514 155450674263036230 301394071072216442 127587987770938934))) (.seq (.seq (.w4 27800427927245134 256073039175422250 7395759943787242 55239474931236966) (.w4 282395807144154578 152348449536284390 143203080984138042 146582846693643874)) (.seq (.w4 282255387481149406 310965650438428214 200486898121249106 301394070989508930) (.w4 142215457767596387 115758270232068106 201471854428493302 208227026234447426)))) (.seq (.seq (.seq (.w4 202175851102150486 230739380854358119 280566168256315814 70830461486346) (.w4 320811141219815382 73960103566053322 201184349262389770 142923384230975034)) (.seq (.w4 200066953448068890 155590054637672050 193448421722494742 143068833391513918) (.w4 7109362779455523 27797189406692854 209071893536380738 196540574651811223))) (.seq (.seq (.w4 54966551404287434 7107245310805258 306179124071046190 122238929118103698) (.w4 50318408764428522 204005137803187798 155732265200326234 209492113092448326)) (.seq (.w4 282255413264455042 155590054637671990 193448421722494742 50358012937441598) (.seq (.w4 196264425453846565 45389517440620022 243687177983164458 77203856208236490) (.w4 200205217098176414 204145871000114782 208227026180445870 122239685020557142)))))) (.seq (.seq (.seq (.seq (.w4 310961015987704042 193448421722493266 301394071003009350 331049794701300042) (.w4 231869730093598646 85080151910320274 83671050392115490 156013649980233302)) (.seq (.w4 122236614195482590 155732376824254698 117308258151534662 61293733968676922) (.w4 49332829800171830 62135826641263038 146865605726765066 73961375084649658))) (.seq (.seq (.w4 6685067349262510 200205216888062434 142924900303050334 209353394296395138) (.w4 146582846613689970 207944387276644998 155309721977427522 303044533605704054)) (.seq (.w4 125336090207653482 152356798926358582 118436766358246970 146582846683550018) (.w4 272437328478933318 39197260970656157 270431570113791954 73679655125060854)))) (.seq (.seq (.seq (.w4 82967307116283962 142925067857891274 155448170298414902 155589766730290554) (.w4 1236209832630038 90856032468275505 319408452454647542 156154786957166582)) (.seq (.w4 153899589882809678 16541055101505674 155022380229394614 201612596207100386) (.w4 209492224770381486 156016995760412470 155450674263036230 1235969326388602))) (.seq (.seq (.w4 122099213756336461 142220005976246582 26536367646385282 64951856263139626) (.w4 70839100966286 196541588314062858 146868187134891462 126175193717873850)) (.seq (.w4 89441459229232618 201471824359000314 209492113138716734 282255413264455042) (.seq (.w4 155729645268440630 143064392394674246 156016995618987582 155450674263036230) (.w4 155875966170633594 61159443234720239 78123552147326 16545311570989194))))))) (.seq (.seq (.seq (.seq (.seq (.w4 288021419586821994 320811300271362350 105626747183894878 296893984597676054) (.w4 83672235803085106 201471854319700022 209492113138716734 209071893549749634)) (.seq (.w4 155729645266476886 272402144193220678 155590054637667734 193448421722494742) (.w4 89478615178875198 156431975428201989 49332971702395402 54959511826929142))) (.seq (.seq (.w4 7670195263045654 155869497811861710 155730792023135802 142924900303048774) (.w4 207944387325269378 155309721977427570 50318387568517494 144195948637358575)) (.seq (.w4 243834551340303450 203580000424630178 82832264792182730 83672235848042806) (.w4 142923680583718486 155591196954135846 155730349591959318 296889856137072710)))) (.seq (.seq (.seq (.w4 82827871177083834 83531567083097558 131100979823577146 6407943163551166) (.w4 351897414860838 196264425616246306 306183023953121226 258750354259643946)) (.seq (.w4 115197158356230666 89442992648554550 201185775199264318 204145952602134074) (.w4 146301092498839214 208227026239295454 202175507581310774 207944387276644998))) (.seq (.seq (.w4 155309721977427522 235631276683501942 118158478301531754 73678336523177446) (.w4 85078420983318914 3874999093235090 300687179454553722 200486700594307718)) (.seq (.w4 146582846648686170 155591398935696774 193448421724067606 156403711486923070) (.seq (.w4 122099806396417714 204290830573572098 75368539424233270 321097349542515022) (.w4 74100708019869242 258896288675334478 87896709910961922 207944387267858762)))))) (.seq (.seq (.seq (.seq (.w4 255335409716629826 76635344272167030 353740022814630 147004788569736738) (.w4 73967228955337226 83530252938053678 87900347821003086 155450725719286114)) (.seq (.w4 208227494390600006 155310164394448258 201471824359006582 146582846648686146) (.w4 191619116861984830 164703881712702786 155449304155756334 282253772580919146))) (.seq (.seq (.w4 156400464389019190 139545869151576282 258189474441531294 156293445573611850) (.w4 125328990501668214 48493455821182670 191196639182655674 210899874574700866)) (.seq (.w4 200485291846604654 87050784970610350 200203421549142586 201753118896230730) (.w4 154569975115616582 59606619259734746 295761169806200918 155732402585539146)))) (.seq (.seq (.seq (.w4 194716781409931334 212448455627098 208508539857608634 131240025099933074) (.w4 146865837720274998 301393929120588330 201751933526806866 201894367545594182)) (.seq (.w4 44021883814875454 140674994554080889 27796455106744618 4011561737326594) (.w4 123078938664702074 205410188991860178 307722524868149454 48490427998605658))) (.seq (.seq (.w4 195419970620032374 211042330006851910 201753647228721002 204286582673318426) (.w4 194292576028004690 191201075743494206 112804286030976435 262412007286968342)) (.seq (.w4 124064165590800706 236095316720815554 116748234336702078 201612570437291574) (.seq (.w4 89160813276370806 268883619951119122 243687160947737034 209492216171925834) (.w4 156016995825424182 268074474929852742 0 0))))))))
def a6 : List (Nat × Nat) := [(25,1477490343849609289520362801053303666489781933210715021329),(43,3359394864835384205071045249978916691127403224225126948878),(1595,410084299717512412310401512359597936326962723084705806),(563,7464471479750703466510612746018860),(2141,6346387107317929050146),(1358,1204259),(1380,94567865352202),(1170,8113944350726651008995458441117711),(1388,774699956254081068),(1677,1000558552168634616210129654237548760084298641254517050606789075437238462989467724),(1904,2942594995042314355823227099214246796409859560886216278022)]
noncomputable def s7 := ReplayFast.carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s6,ReplayFast.get4 s6 0) p6).1 a6 = true := by
  simp only [s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : ReplayFast.Good4 f s6) : ReplayFast.Good4 f s7 := ReplayFast.splice4 h ok6

def p7 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 150665445026635201 194293941860639094 140674323594712642 155170775490009655) (.w4 218221681531489358 192880846046564586 34418495800680058 45669330004017366)) (.seq (.w4 156290464991085846 108862691614071350 124485884132788610 73961366336637038) (.w4 200203559269373646 155732265197704798 146302548525649990 209352848922316986))) (.seq (.seq (.w4 156016995760412534 155450674263036230 268918912733222266 142356087802499305) (.w4 73679878457335234 259598245217372218 146302548484231498 206254721335108230)) (.seq (.w4 193448421724067702 207944387318060718 55239474923770190 208226948985198070) (.w4 133249180842922322 142356087802499305 73679672304934338 7392783576008810)))) (.seq (.seq (.seq (.w4 115760516266262538 155874974080636406 146582846693643834 193730987714876818) (.w4 310965650438428446 200486898121249106 268920119617196354 142356087802499305)) (.seq (.w4 155591222715683146 133249120677730070 155163572967772393 129834398410277050) (.w4 352069507289386 258750354323867170 73961383498818058 75789454683342894))) (.seq (.seq (.w4 193731545966381170 118436766366242590 310967780681912650 155450901847544146) (.w4 301393929257424250 200486481542714682 303082829472439770 231865211925889482)) (.seq (.w4 154603728114355914 7392289704577070 156288991674964642 282395807006787106) (.seq (.w4 193731545916706010 155729645274863390 156016995825422406 193448421729440070) (.w4 194293941822887346 76076831126394434 322822448908801594 110835142527357237)))))) (.seq (.seq (.seq (.seq (.w4 302377072938520890 201470363996588178 85643235017692762 154606240834848822) (.w4 193735003420696170 208227348355028854 155450901847548550 150665444991767930)) (.seq (.w4 200488757875253622 143770618026432959 290271110761615386 7107245323517994) (.w4 201472790554280122 271981576615695970 193731447173882502 104926152163268470))) (.seq (.seq (.w4 202179252815464502 155591403154510146 194288444307085078 196264262505271482) (.w4 193450027991375754 195981425888531890 143201242881759679 156432314759186414)) (.seq (.w4 317297316997440398 231869356428431050 201331125446713830 155729645216404882) (.w4 76076831013146694 128566309210098946 154606240834848822 193735003420696170)))) (.seq (.seq (.seq (.w4 208227348355028854 155450901847548550 150665444991767930 200488757875253622) (.w4 71425123820537971 302379267720941882 201470364178254194 194292576028005978)) (.seq (.w4 335281565905654086 6551369312698750 212452921691144302 85643479756642206) (.w4 306602912725540458 310967780795818966 156013740173628986 301393929256375614))) (.seq (.seq (.w4 208227026239296826 207944387328153398 195419906158696050 38079212402810331) (.w4 264379772083048726 353731652682166 45811446176612366 280568908408100690)) (.seq (.w4 48626522428350350 209353394284986750 301393929085456354 156013418056455570) (.seq (.w4 208226948925036406 155169568531221170 146582846692335914 306598875461131738) (.w4 200486455739487858 195420348540458554 34693459488973783 316769268044994710))))))) (.seq (.seq (.seq (.seq (.seq (.w4 70131467765620937 251992571006485686 156431898057311306 196408830968144074) (.w4 322786199368701382 301393929257948562 156013418056455962 208226948925036406)) (.seq (.w4 298720054433615722 268883444856329862 202178758677563594 200205195546530114) (.w4 322822577670787398 231164238845386153 155869751500546714 212590167544898518))) (.seq (.seq (.w4 146582846613688354 131240647870189522 200208433840589398 125188244423903274) (.w4 155450725805790926 144051053663425914 195420348540455042 102253100993846746)) (.seq (.w4 89582780833925926 70676128928050 155167627170619230 204006159901329870) (.w4 156013740174677594 118437045479740866 146582846683550018 150659809982615506)))) (.seq (.seq (.seq (.w4 101548027228791158 73680123277806782 207944387202715110 235001195287877042) (.w4 27514224135316249 196263162714195950 274091028397759882 195982881873662282)) (.seq (.w4 193731447246100250 191198112272552274 306598875503335198 200486455739487858) (.w4 195420348540458554 238347093841645902 204145879587687302 218602826426291886))) (.seq (.seq (.w4 154881608149042338 109286029372887354 102250172670087194 234965933634424778) (.w4 118435031187263826 301393929085456354 135603772109428026 211323607386753066)) (.seq (.w4 156434208766629550 155871241707005050 118018234723667550 155450725894522934) (.seq (.w4 268885081280550266 235002384937062726 234964125262743665 328559210801859494) (.w4 118012857339421654 155450725894522934 268885081280550266 235002384937062726)))))) (.seq (.seq (.seq (.seq (.w4 266070207067656505 280990760095784842 155873938945802870 328556157074346334) (.w4 146582846804007794 301393929257948562 193731447246100250 191198112272552274)) (.seq (.w4 73961151576741662 193448421724070410 207944387317798466 196265850589386162) (.w4 45538926467940710 15270023960920110 22167350826041758 193731133641135674))) (.seq (.seq (.w4 10770783887365914 155735267336814951 58481182296084550 116746232803296814) (.w4 1620188366835658 38640130706702342 48630795999191450 155729645216404938)) (.seq (.w4 150659810099793990 193731447176634742 191198112272552274 73961125797500702) (.w4 193448421724070410 207944387317798466 38637174900102578 15415511664763398)))) (.seq (.seq (.seq (.w4 45669725141016462 208086357536612234 150659809982619098 193731447176634742) (.w4 191198112272552274 202178758677567262 200205195546530114 155729756894990402)) (.seq (.w4 195420348540457030 97746092224580227 68755028394316110 776038378710482) (.w4 282530991201386498 76069791659265090 156293368312963482 94647445013076502))) (.seq (.seq (.w4 122094545016131894 322785898654668694 146582846613689794 150659809982619098) (.w4 193731447176634742 191198112272552274 131240909895964446 202178758677565198)) (.seq (.w4 200205195546530114 322822577670787398 1337472206438445 196123679487501666) (.seq (.w4 200203847011211830 146301092498837842 155591682334463426 195419906158696214) (.w4 191201075743490354 20445009768027538 287606242512928782 267880410))))))))
def a7 : List (Nat × Nat) := [(1677,122138495137772780299088090312331706796443406312208041598162457243482663419980),(1910,774699959676805164),(2250,166075575388633420897555284577861666717707),(2098,1262775918427212794725299347631),(540,1252928915431872190945131053203),(89,13428962545484316902734186163427241304447539855371),(2150,9087145956619565954457139537248300),(2293,4746517178257474767345553363951630),(672,222168628420645800904982078813824691597374249394202977055598174222),(2043,586431091058021999500251898631740462215851871963260806574483729137670)]
noncomputable def s8 := ReplayFast.carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s7,ReplayFast.get4 s7 0) p7).1 a7 = true := by
  simp only [s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : ReplayFast.Good4 f s7) : ReplayFast.Good4 f s8 := ReplayFast.splice4 h ok7

def p8 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 144469920207544301 156011936324717678 195420357168010558 301393929085456354) (.w4 39622123606054202 223563597538103594 775763744065482 15551975647281166)) (.seq (.w4 196123679368610226 103942999736917898 155172433300230478 282530510078418926) (.w4 148128021154564210 146582846691153502 143067862642005442 104928995381674290))) (.seq (.seq (.w4 117167758081854586 73539475968036498 93106110107946466 22031526804129846) (.w4 206256718687703338 155591742415508866 193448421724067606 208227232380688046)) (.seq (.w4 15525086065399218 26398555084490478 156016175321519558 150665462207287366) (.w4 208086280143970678 15378460077790642 210052095400804362 155165969322549030)))) (.seq (.seq (.seq (.w4 146582855280043190 301393929257948562 142502670715524410 328419597483089370) (.w4 287601788372325830 322786147585034882 117167964214200362 73961366336638418)) (.seq (.w4 200208433963013862 146582855283578434 301393929257948562 208227464311280954) (.w4 202175747981514614 322822577657286978 337137862696440121 150665410632029762))) (.seq (.seq (.w4 142502670699929974 139551155125591514 155137834133950186 39196569619866638) (.w4 154604093368897886 15411199639095938 55244233740979758 282395807144150374)) (.seq (.w4 201475565224922330 193729626074583378 155450901847545630 143067862630208890) (.seq (.w4 191201075743490354 73966901648922002 146868243070783822 155732140501442394) (.w4 191201075743494214 155450725802643782 156013624330753402 94689350958781874)))))) (.seq (.seq (.seq (.seq (.w4 132090364315901197 73544574200781410 79169014171504398 205408621376375986) (.w4 204286694384280074 118436766368337982 330667249524085058 140952943387547202)) (.seq (.w4 155167554265223514 195420348540455042 60307844733836762 279575959270000550) (.w4 69735711305565122 39195860837926590 55525670062981138 127725307561444898))) (.seq (.seq (.w4 261705841502916202 193730991916781566 155450901847545630 148975001734283570) (.w4 200490643325780422 196122459834748882 155165969541830094 150669331803341262)) (.seq (.w4 193450028031615350 195981425888531890 137292922534535151 105768335184300938) (.w4 1341393468723510 197808225658404914 201612600501145678 155450910472998974)))) (.seq (.seq (.seq (.w4 140948966283477298 284084609722159450 12315026444323458 191201075743499222) (.w4 156013469584135962 287601775658209350 70863466646241639 155866835070943254)) (.seq (.w4 124491660742826594 306602912725533298 276197323102421350 196267204421157990) (.w4 94650730744714694 155167627442589810 12314901760901574 200199406051069926))) (.seq (.seq (.w4 194292863836034626 301393929257947198 208227464311280954 155448170291730294) (.w4 155589766730290554 268883320339240726 240590738548499415 154608955101093546)) (.seq (.w4 306604514930927210 156434475099819294 275918094405011510 85500642038195182) (.seq (.w4 76498162953817490 201471824472248554 204145870996838054 146302548493014702) (.w4 202175237016195258 155731934442491174 195420348540457030 240595492246625754))))))) (.seq (.seq (.seq (.seq (.seq (.w4 323634275025752414 4998837387726846 200486777904894186 155732265200326234) (.w4 155591222757363782 195419906158696214 322785774152781778 237600231150913254)) (.seq (.w4 340659636932381134 156437382820331762 238348963265973314 73679281463168278) (.w4 266778060450760762 331511884813242102 201612570437550542 202175851052078766))) (.seq (.seq (.w4 268883444856327462 196121222813259114 156292878552989710 301393929338422630) (.w4 64950821355065666 154604093116841986 55239474921930878 208226948871558646)) (.seq (.w4 194297953362448722 237676397215813958 216667465765684905 35403142952321898) (.w4 39204622570291550 330672639665836342 154604093286977850 69736320985792638)))) (.seq (.seq (.seq (.w4 127719741013427902 55384971229331470 196119174117262882 146863101972387318) (.w4 150664242442344030 208227026222260598 193448421729440070 192888933458711986)) (.seq (.w4 5459507176740198 154740870606824553 39198429331267454 155030575029101538) (.w4 261710596055175306 203578561720160602 306462695142527310 204144462368803282))) (.seq (.seq (.w4 118439794263789630 192886592701403090 156013418056455526 208226948925036406) (.w4 124486485379714226 152348466580098830 306598875467160242 193448421724061850)) (.seq (.w4 155591441808954946 155734236582188822 194297953369526342 234294913653577931) (.seq (.w4 155871061292554829 4437949026995494 73960163842265322 155450725614035466) (.w4 201471824358348154 268884935258607942 322787573630177610 9508311625995666)))))) (.seq (.seq (.seq (.seq (.w4 191051546625646446 156121046658782526 209210775541319470 89019486175729470) (.w4 36244625628276442 153904430143177854 41730647450393570 13731528003485962)) (.seq (.w4 492600536662250 69878299779203078 71426059963271098 284084605465076162) (.w4 195983105262817390 322787311679641370 156013418056455570 125047502616991518))) (.seq (.seq (.w4 16261414246880974 38638275547304122 240454648365125982 5427749956815234) (.w4 200486455739487858 207944387318978106 146582846753805746 69455334839785050)) (.seq (.w4 70729261846305178 304068113165387110 206255137984808010 204286913386452354) (.w4 194297953186158366 150666295265136670 240454648335245686 5427749956815234)))) (.seq (.seq (.seq (.w4 200486455739487858 207944387318978106 146582846753805746 140111399444649562) (.w4 202736357143155022 154603732571595898 85646099757727870 202169567664212022)) (.seq (.w4 155732179297310274 194297953369526342 155450901847547354 154848546680018298) (.w4 279866217335300894 144192555612577226 13862889572998490 351845926380290))) (.seq (.seq (.w4 45811446218817550 48626522667294502 139968201875980670 195982783090986878) (.w4 142360318320777014 193731447175189846 208227348363546962 223280521434171594)) (.seq (.w4 328557501559279802 154609410356219162 85646099757727870 202169567664212022) (.seq (.w4 200205195546530114 195420348540458590 201329450445774298 140000740583744470) (.w4 229333788129172365 213623590 0 0))))))))
def a8 : List (Nat × Nat) := [(2313,5172640917623748230076116906664081),(2293,774699956253851662),(38,1058440480297820204),(1586,774699956254015532),(1664,63478101354375804267064841342345027646),(1859,1078514711471561648739346493511533635334738862069466184516391604944907),(459,62478847858166099388612148033430683692),(2160,1144008873217859628),(494,774699957529321516),(994,1157519672099971116),(1629,5767987551543679057760784293038460001300290988883658471607831707317793096346508664844)]
noncomputable def s9 := ReplayFast.carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s8,ReplayFast.get4 s8 0) p8).1 a8 = true := by
  simp only [s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : ReplayFast.Good4 f s8) : ReplayFast.Good4 f s9 := ReplayFast.splice4 h ok8

def p9 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 67906261244385653 492591946729194 280561581090735370 13441914116310594) (.w4 192745855262986586 193731447176635350 223280521538376018 152354166138409146)) (.seq (.w4 201331125417745074 256498580234504122 73961349144709582 203725720115814922) (.w4 122094235877052450 73539811019137474 211317504313069026 155450725802643782))) (.seq (.seq (.w4 204286582710670714 261709126101733258 13582441098707210 34691793027662054) (.w4 37654929652000246 284083351334360526 69598959474516170 16264459295592046)) (.seq (.w4 152348466580101322 73960163747633842 192886609753743882 202177607858066774) (.w4 193450027998449986 301393929257424662 201471824359003586 156013340742456898)))) (.seq (.seq (.seq (.w4 196018066245751114 264518804579097721 124486545504013762 306602886955732450) (.w4 200486661856896038 202175851106080414 139544945700965670 283103578124160622)) (.seq (.w4 152357528961352762 200486661940519750 145315887166592310 202175747981514110) (.w4 41728912438137154 195453660306935678 145171876995867857 279548042893394150))) (.seq (.seq (.w4 46942607691809038 9218780125398486 204149848258445326 207944069481960762) (.w4 152314752041162522 37507711169667826 195418720853362134 156013645635587966)) (.seq (.w4 194293933229150538 155591201239668162 193448421724067606 122239752773141666) (.seq (.w4 200486657644628394 14566353681818583 234540203360716110 154604531452940522) (.w4 156431898226926362 118435091324412658 155589766730289474 148409569246648086)))))) (.seq (.seq (.seq (.seq (.w4 142222316711781826 11189023493133654 194294083429142494 152348801457103603) (.w4 216815951319205790 197816253086238242 156431898064397082 147286542713165234)) (.seq (.w4 209353394296395138 155731934442491174 147991814964711494 68650716514682482) (.w4 117449658202001265 129553623568158386 139547514046319834 252703809130270094))) (.seq (.seq (.w4 240591541900218718 314763904633737514 11189023446209878 191198112262461014) (.w4 193588910093963602 202175851109750146 146582846648159526 13585683978064198)) (.seq (.w4 340096669786769118 195982881953355130 240597146896081651 352314200102678) (.w4 279541931377362194 331648348986999054 154606094666105930 10766811027670942)))) (.seq (.seq (.seq (.w4 9080181710459114 351850232218038 146860962858082826 340101746568011558) (.w4 200486700594304598 155730792014485082 145176558424494150 207944387325138302)) (.seq (.w4 8098309157754482 142920807101825410 195982881953353850 258749834668057331) (.w4 125189601802653994 73678336523180726 85500642038190430 152350665683313646))) (.seq (.seq (.w4 148417287298417102 200486700594305478 194292576028005978 202175747981514178) (.w4 232183559232491842 207944387202713805 16968563377342671 148269123887763806)) (.seq (.w4 79315064444363546 194292863832495674 155591673745838170 120827650099451670) (.seq (.w4 193448421672292682 148945053877731530 253824430395038902 194292863832498822) (.w4 118436976820031522 155729718288257350 258646222802325574 258607817359040257))))))) (.seq (.seq (.seq (.seq (.seq (.w4 26397927778095446 232151085097750826 201471824358998218 207944387268515394) (.w4 146582846615916654 6093982173827394 273953898557671834 222018037406573190)) (.seq (.w4 201466519907534470 191055613795833434 73960163641333138 54964025916072458) (.w4 193729913886283066 200486455739487858 273987051414820410 152353062086188925))) (.seq (.seq (.w4 122093737846448330 194292627489100126 146868925753921386 208226948785968630) (.w4 200486722063110482 154606476917413434 120830218301677162 193448421672292682)) (.seq (.w4 122232864505364655 240735843976810730 155732175003517718 73960163799273542) (.w4 155450725745762826 155591403154511226 37655933808776982 122093737825603894)))) (.seq (.seq (.seq (.w4 152348685683462494 6129972884085426 85642998904590634 146860885791803446) (.w4 47078367300883958 200206161734075658 204145870996837982 195982881882445114)) (.seq (.w4 207944387325269378 146582846615918194 280532084466716994 6158650286348370) (.w4 64679555418360577 316167607294038294 147287934291871542 154747953130180718))) (.seq (.seq (.w4 282536398426637439 64708426285909066 89055371762016457 71426248942486653) (.w4 36244634240880990 150659809864516582 138839776664161042 205408621376375114)) (.seq (.w4 201471824308412938 156013740177036866 195982881873662282 202175747981514614) (.seq (.w4 232150908891107650 103936896548504703 155025154604999918 79974578848742) (.w4 115760481975993882 200486700599940598 156013340745209442 155591742464136578)))))) (.seq (.seq (.seq (.seq (.w4 193448421724067606 152322753756860438 201331125375670962 73960163754840394) (.w4 202179007853568522 200205195546530114 148936683122528582 155024798000817646)) (.seq (.w4 74150578426090 7110969341970914 40604945295937886 310960329017987190) (.w4 73961349158601854 200208683016593930 194292863823844930 118436766366242626))) (.seq (.seq (.w4 155729718288257350 232152390619435078 131950941042287347 136875529158992262) (.w4 61715645786032458 200203559038558730 155591682327385694 148271365839460118)) (.seq (.w4 156150131192435038 40610511502247946 26392795361911578 273945523237755334) (.seq (.w4 155449029241933162 314764110909216122 123892496892368706 124350446769866914) (.w4 74100536143711518 134338092438589226 272685178070830638 156437464394174586))))) (.seq (.seq (.seq (.w4 316174109974922370 273945523237750494 144898850100151022 200485068432808390) (.w4 194292863823845038 208227026239295578 118436766368339766 146582846683550018)) (.seq (.w4 255340074064613702 87895279794851922 146582846616045774 206254321990309686) (.w4 200486786495485814 207944387311505730 197808225658406630 193729913886283066))) (.seq (.seq (.w4 67063412808911055 209353394340304914 152350987883291599 200487671287976286) (.w4 155589723772096842 72133866359428886 156290103991666406 122237098483358150)) (.seq (.w4 273986849594083754 144188367979488393 156439358505422222 192182914035033294) (.seq (.w4 273950170400883054 314764110849181826 79310172484993342 147287762486761130) (.w4 72132436135578918 115765202240344410 293181158 0))))))))
def a9 : List (Nat × Nat) := [(1392,94567865753644),(2141,347130055658778660659840452434802685124704),(1910,702367398334859288318551037712396634464260),(373,592888745368321135519902050864542033100308991123965483924414191818819075284516875),(2293,4564057206446373770770850958680204),(1837,29080351346239924152659253279811010577),(43,85407320608945669210585234506040729626),(459,5731588263350132098442151825944478108585508875),(632,154147450979877226322288815),(1649,76470904432677923915833388),(563,3488963209433796925467125311152172),(2291,34714767721940732392574641142925321817165528637500),(1946,39549096931807694551817658535953678414),(2236,65654620688717442378376771747798613124234774380408842846472902262589454223216557412417570)]
noncomputable def s10 := ReplayFast.carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s9,ReplayFast.get4 s9 0) p9).1 a9 = true := by
  simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : ReplayFast.Good4 f s9) : ReplayFast.Good4 f s10 := ReplayFast.splice4 h ok9

def p10 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 204286634265092849 155591196954138178 62137291178972950 197808225658405258) (.w4 193729913886283066 117589674144998131 243691301260429622 122234200362127310)) (.seq (.w4 152352817375023290 239474871761043962 310960328986666466 353739955839730) (.w4 206256825869076002 201331095460845142 194292863823845038 208227026239295578))) (.seq (.seq (.w4 202175851110799158 155731934442491174 72134308741189702 331059363968127322) (.w4 274515379492032538 154604780318035942 258615548224150202 191198022069060374)) (.seq (.w4 209493680797192530 209353394296395138 232151256655792130 146868925753919874) (.w4 193448421724070642 207944387317798466 36812068197538999 146582846691020822)))) (.seq (.seq (.seq (.w4 120966553708568967 45363070032090710 316597542130223030 268323719499450186) (.w4 316312050462722178 252281669617652018 153904232583727234 10633748603932674)) (.seq (.w4 635219432907522 67063489881505806 284224131703448358 301962694554878414) (.w4 258609664119869674 83671376842262914 56374720741443786 156291182282477646))) (.seq (.seq (.w4 155590037356485062 193731507319936830 201471824365294970 156013340742456898) (.w4 232187652292677962 206259802309993733 110978783181081234 200486700645950826)) (.seq (.w4 201893761949046370 142503074429605742 138839896739743946 75933984746576266) (.seq (.w4 295342088537676899 238341747673863910 201612570437553234 208649251572225710) (.w4 292068357982981030 94509941507294274 155027117517639682 335597945089757530)))))) (.seq (.seq (.seq (.seq (.w4 164737879432036430 143203076689694906 191198107967493690 194292576028004690) (.w4 44690593044305346 201751933545156934 75930291103011134 230039159511491907)) (.seq (.w4 201753660038388722 242004573201700734 228913950852817463 284500834994163946) (.w4 255792586314162042 191198022069061206 194153285935763794 201751933390362410))) (.seq (.seq (.w4 155587099591508102 26395363759822698 71426000033718167 308149199813156606) (.w4 26396961488575474 200486661757535890 146582846648685882 211603308606461238)) (.seq (.w4 44690077640890242 201751933545156934 75930291103011134 335591154543037906) (.w4 58909125183709079 156432245961722838 251718401867190338 191198107968411222)))) (.seq (.seq (.seq (.w4 211603287095710034 194289410672760706 155450992041854198 142921283920267594) (.w4 284505550957123978 201757431039592650 75933984774885694 11612412643548147)) (.seq (.w4 287885557110345962 74768980444474 197807864935422086 156290722715075790) (.w4 142222252420307954 335597223403657946 204145836524111982 194012608585078074))) (.seq (.seq (.w4 42860932687402382 210899874428425618 232151226726420802 74242234834325458) (.w4 92116072784272750 241896674969590490 154601937016659045 279155490505562842)) (.seq (.w4 2750245945151674 72137375415734218 155732183543645782 194011122559029318) (.seq (.w4 44690081795086118 353740012200490 265787228741633570 204290705766157802) (.w4 155591660843898434 155450480941143914 57111320593372774 82968544116410693))))))) (.seq (.seq (.seq (.seq (.seq (.w4 279156504117844702 142215315913904314 191197996299261526 191055613795832146) (.w4 194013063851218322 155309975380497806 332637011684137311 281692261387534954)) (.seq (.w4 73678336598674670 289852651987471318 156433976892136158 204145845226774270) (.w4 211042025097336494 43281263956792714 195982881777064286 197808225658406102))) (.seq (.seq (.w4 156013873308962894 210899874428425614 121109348414067010 83353099391144266) (.w4 302095546440421222 156438898943921110 4578686535016718 142922615284498566)) (.seq (.w4 155732260902868566 194289410674593862 55239474960998954 208649161336624630) (.w4 194152126353838406 43316701725659458 103942505805319073 152351142303965454)))) (.seq (.seq (.seq (.w4 4714845641707818 155732183593455566 210899874567753798 258294878370991862) (.w4 292245863625198678 156439972854697854 36244634353344254 11195422949966822)) (.seq (.w4 148977604343828666 146582846693507354 208508509793359158 80855050893198530) (.w4 55239474929803818 125334844562937334 200486786619738166 210899874581124410))) (.seq (.seq (.w4 201751933529559378 57073821305475390 292242500836820567 11195422819295450) (.w4 150664130725216334 57071733816232398 307724204063916426 125334844562937334)) (.seq (.w4 204145845352859702 155730792014485166 194153285981114438 44690081795086122) (.seq (.w4 201751933545156934 197781598150791486 212783678293574 194006844600418306) (.w4 308432241286157710 265786442715173210 73678332275923122 148970934294481146)))))) (.seq (.seq (.seq (.seq (.w4 143200937715896506 27797378385510578 335593070028587122 208508956327347446) (.w4 210899870236743054 200487636855363174 155730792014485166 232187652337111110)) (.seq (.w4 270433296821194249 126878984030593270 201471854314327506 120967404042262186) (.w4 319411244011790575 156296984551557110 155169061843965538 67914456163488066))) (.seq (.seq (.w4 191197914558693386 307165480503285534 156152716683712966 83531872172417911) (.w4 319412790187199470 99998020900949326 201331125525350650 155735404811456834)) (.seq (.w4 232151222339571782 156430914747272879 270431471318798682 124491360171008246) (.seq (.w4 155026378614049098 150664027619926498 303082830490304982 27659634626727530) (.w4 6410906690064386 201471854526005434 209071932155172242 211323633147907366))))) (.seq (.seq (.seq (.w4 155450674259629682 7395064097740154 191197914558693386 307165480503285534) (.w4 132262528035396038 79315481095901529 155450901847545402 200484901124511098)) (.seq (.w4 146582846789456210 302482468351709498 35967501611636086 34416296834961718) (.w4 288025199131952450 200490643368252798 191198228184371538 146582846789457694))) (.seq (.seq (.w4 306740360403525891 74242514886010102 80996900666017850 119841121995786490) (.w4 272542645323763634 222586575159496842 204286608488470102 211321773456430530)) (.seq (.w4 155450725802643782 148126629611509114 193593205064270142 200490643253434138) (.seq (.w4 79310172596281602 356192519784914 193731507309446690 155735404809363290) (.w4 253857862 0 0 0))))))))
def a10 : List (Nat × Nat) := [(2145,8356860364109829459856371099344940),(2424,15201130539363308036241),(2249,38690238467691994892034121),(1792,628908280642247683152055254692559091539984),(2189,5352723365571548311438617418834498708021846154),(401,371622242304031817552936004080552065990667),(1649,774699957596201004),(939,425895806851212910450782093324),(563,51989603183177066712219692),(2112,5843048440677659900203604312201917270893658124),(1936,343033207240088595669092649337323807670284)]
noncomputable def s11 := ReplayFast.carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s10,ReplayFast.get4 s10 0) p10).1 a10 = true := by
  simp only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : ReplayFast.Good4 f s10) : ReplayFast.Good4 f s11 := ReplayFast.splice4 h ok10

def p11 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 272580415266037313 109291243255042345 193589150579494938 155733115699795738) (.w4 81172496178024518 113656201414778141 113686940551812694 154886371238026037)) (.seq (.w4 132085601102269290 104640566818835218 155164655092834010 353972057346370) (.w4 156297770607117858 191198228220286334 155733115699795742 303045474058309702))) (.seq (.seq (.w4 200485201733815914 155448088609362234 307165914294588794 154714934496923978) (.w4 297312365853870338 360461718330946 330665428462011938 79310172595228626)) (.seq (.w4 156013418056458662 202175747981514614 191198112255906114 155735404825220674) (.w4 153869577638580294 24284735215837318 154604557056018062 237925204574408126)))) (.seq (.seq (.seq (.w4 73679951460109774 137293588225395902 105768335184301878 118436749179293714) (.w4 147991814964710618 127724006015176042 232155860988399938 68864143182205258)) (.seq (.w4 33431765615183538 293232456140791562 66218184624243102 51588606940483894) (.w4 150659823016546274 88463602594941134 69735711218536402 15411805117678914))) (.seq (.seq (.w4 55241158544392210 200486846699738614 156013340745209514 155169061834659134) (.w4 211323693363434882 155450725802643782 155733115699795322 183316158942253126)) (.seq (.w4 183738338169656382 179516183322891298 179375415897297926 178109603134378974) (.seq (.w4 177264387929478154 176419993063330854 175575602492150850 174449732649161826) (.w4 173605342077850754 172338739041473694 171775823446873278 170931424286020826)))))) (.seq (.seq (.seq (.seq (.w4 170087038009677042 169101888475305230 168257472134190362 189228079452853538) (.w4 58485001491255958 156437949769519754 212446964566790782 123923956457609126)) (.seq (.w4 204145875292463350 189789788182483718 165723462937547090 191337651422040670) (.w4 191057439165453878 182613108286493750 211323049114539802 181064690965354270))) (.seq (.seq (.w4 124484862003055910 184300476334018318 267195389602499946 202178758677563990) (.w4 207944387311505730 146582846719599130 22170636401055290 243234850462044470)) (.seq (.w4 70414107608266 150664130593095994 88033959988101306 155027628514019794) (.w4 194292863832495674 209071446874460474 193448421729440070 146582846719599130)))) (.seq (.seq (.seq (.w4 43136226099564206 7107571727015870 310959680377393386 143203093870479790) (.w4 194292863835903554 193590808436086210 155450901847545654 146582846789457274)) (.seq (.w4 104219445313178031 201612600448582258 280530095851509138 775462832248914) (.w4 204145836451627070 145037500233716895 296044770919387434 25123542251933698))) (.seq (.seq (.w4 198378051896803342 10771514010830026 123785551078559978 156431502947066102) (.w4 140953879844424638 201612600502062442 147287762486759762 118436985409573178)) (.seq (.w4 124485510426332338 73682185030535222 132227352299507174 202175747981514614) (.seq (.w4 232155860988399938 204286582665187658 270427614443508539 6554358597750922) (.w4 496929977336022 45820143631012182 280568547623241718 199074493871236242))))))) (.seq (.seq (.seq (.seq (.seq (.w4 191198022068802934 209492486799298898 73961349139601206 202173437280985610) (.w4 200205195546530114 232155861001900358 173182249118929226 143208647321490971)) (.seq (.w4 142503362017690058 330667502808139062 47780594427961126 72277906359582) (.w4 204139793432772630 209492486800871762 73961349224011546 202173437280985610))) (.seq (.seq (.w4 200205195546530114 232155861001900358 173182249118929226 297875542493730330) (.w4 330669603119366602 76073034265202802 154603466155958270 143764020832833846)) (.seq (.w4 201331125499265062 195982881882445410 104926177937920314 306598875513686402) (.w4 155450725732126798 155591403154511226 155733115699795734 302345385849720902)))) (.seq (.seq (.seq (.w4 201470364152302994 155590028765763138 146582846789457686 88034522571907475) (.w4 10766768039334198 83671050500252050 132227352393746486 155169010300819002)) (.seq (.w4 155450725802643782 155733115699795322 39199849879932998 288021419598352694) (.w4 156438336304390678 146868444840531682 306600181339069958 117307907111718350))) (.seq (.seq (.w4 74241269296465974 83530252938053690 82967307116677442 201188837479090630) (.w4 201612570437555770 155169061799007546 208227464311281022 193448421646079602)) (.seq (.w4 232155861001900358 192322118038524234 156256342469317986 219763587518504522) (.seq (.w4 352606121690422 282395807009539618 193731133653192782 330668606732703518) (.w4 148410381143707986 191195913130155570 155732149227033918 65555569894559814)))))) (.seq (.seq (.seq (.seq (.w4 153900843964764501 213013367736703590 61858844266274186 274086260949061978) (.w4 6124496778496046 206253046306637438 200201076778276558 195983186869950006)) (.seq (.w4 209071893536378914 155448170291730294 142221577942144378 330668606732703070) (.w4 148410381143707986 191195913130155570 155732149227033918 65555569894559814))) (.seq (.seq (.w4 289430375072604577 148410380918657258 132227210451951154 191197996297950778) (.w4 118435331833402686 207944387311505730 146582846719599130 306600705123192495)) (.seq (.w4 200486662035415442 155450725802643782 146582846789457274 294636202069107111) (.w4 212873605267786722 140956714505413602 156295193678254266 246508559252654594)))) (.seq (.seq (.seq (.w4 93101351348142082 114351625297530322 73961387738464430 200208433963013862) (.w4 191198112265868854 211323693350065602 193448421646079602 193025809832415558)) (.seq (.w4 97463410252518762 148126341929439354 132232119525516470 307164329493468562) (.w4 232151222380073290 155023788884527827 55243362164736010 282395807215322554))) (.seq (.seq (.w4 97465192592248426 4437760234164522 193027330339438702 208225862252826286) (.w4 307165914329847170 200486700624056634 155730792014485162 232187652337111110)) (.seq (.w4 68756858043172881 155031416578318130 51584887496708042 328561753367583582) (.seq (.w4 200485081513134546 115760902955668862 97603679474884442 60732673798112938) (.w4 146865605726765066 307860794 0 0))))))))
def a11 : List (Nat × Nat) := [(1319,13428962545484316862122325234003862201251332718603),(2153,774699954307694622),(1649,94567865917484),(2348,57447360699764059365876767186946094171610596997287624158819217927524371908719353662791696)]
noncomputable def s12 := ReplayFast.carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s11,ReplayFast.get4 s11 0) p11).1 a11 = true := by
  simp only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : ReplayFast.Good4 f s11) : ReplayFast.Good4 f s12 := ReplayFast.splice4 h ok11

def p12 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 193729913886287025 114774374617910862 130958477144690338 146582846647900902) (.w4 155309721977425450 330564260468299626 16545187036070837 219762032609400182)) (.seq (.w4 204144457802391346 193588781249533246 34410786212615962 55239474981832002) (.w4 197808234248601866 194288220966557470 156013340817950138 200481044235851791))) (.seq (.seq (.w4 156404364173972794 88040355156662286 124633132969300154 131380693864090530) (.w4 144052213173784206 146582846691153502 127582465381175342 193448421751984462)) (.seq (.w4 55239474973442258 208226948871558646 210899865977295186 155031653025356519) (.w4 306742121150091610 156433375606677750 325040013335268538 73679577836227982)))) (.seq (.seq (.seq (.w4 131100992897747826 144186349468586262 142217699580510390 3598149723292118) (.w4 150663172890761454 200205216973923266 204286608485193310 209491378650027326)) (.seq (.w4 155167399696078618 128848703336419658 155451640582180394 15419372837606778) (.w4 55239474981830866 197808234248601866 156013860424061006 4439667036329346))) (.seq (.seq (.w4 26007180401643818 21747405976969621 191196608941334322 193588781247959378) (.w4 141517899139192194 155733115558891834 154601340129579078 30892778549972123)) (.seq (.w4 156148851127157326 103093360722907414 113514145374473062 114634118230511626) (.seq (.w4 293230059549040394 39626843716911518 88456524651365818 4434023442883766) (.w4 64951311026819370 15411805103129170 351863048306702 55241158595249702)))))) (.seq (.seq (.seq (.seq (.w4 128853788625404234 156013340741668942 209492117432112446 209212631038104962) (.w4 155309721977427774 155871503686768490 141551202266847686 322088181083865289)) (.seq (.w4 224518873336845890 155731865690900934 155451640582180934 88072412544308602) (.w4 43136227319681373 322077958997090238 88035896738775498 138846884843421806))) (.seq (.seq (.w4 141520901319624758 201331095459664186 204286694387553890 146582846648685882) (.w4 232151243900917138 193731060645433314 193448421724067614 104185662226633022)) (.seq (.w4 156434105719399054 43140522039509030 285912113997616630 156293711726446106) (.w4 144890367428460546 242286460305477930 142927219459171266 200486777904895546)))) (.seq (.seq (.seq (.w4 191198112265868898 191337088772542802 143066741606913474 193731060643731318) (.w4 193448421730490142 194288220982546750 154994034364711394 154889579644921326)) (.seq (.w4 7529470669169438 87613632954702050 73539119499906386 140107968678530922) (.w4 73961366322875990 64678232676831582 280566219623698510 200486661795415578))) (.seq (.seq (.w4 191198112265868958 211321704782303570 193732237414829362 3874629772449566) (.w4 120968606458647954 193448421745561786 146582846699802942 140111009632003567)) (.seq (.w4 118858738308156814 146582846719594830 250416675746550078 141096170869721062) (.seq (.w4 156430897407267158 87613508308771470 131239952089029578 205408621376375114) (.w4 201471824359006730 232151243908650562 120964388973254518 193448421745561786))))))) (.seq (.seq (.seq (.seq (.seq (.w4 142216505577378122 341640255136668430 155308167235436654 156256471281899370) (.w4 144893537227318762 131667559173659778 117447695401945422 127587151287753962)) (.seq (.w4 144188230573952218 243693826736459722 341640255136668718 16965741582290286) (.w4 204145845173026926 194292863823845038 232151243829088226 209071932147175754))) (.seq (.seq (.w4 210899865977033026 87900346696962362 290950000096120174 280527673421012986) (.w4 280989424527415818 87613856161272118 329681885069253518 156013340745076874)) (.seq (.w4 208227464311281022 62981299641320522 192605126498781054 144889572839457134) (.w4 225254879473897658 210899865977033026 146582846719594830 260409600045028802)))) (.seq (.seq (.seq (.w4 73678336570891450 204286582644477398 71143798981961011 335029367410364446) (.w4 29767238401625394 120827903380097466 156152549146561982 142640139800740770)) (.seq (.w4 340092533732615322 8092820083640190 193590396152649018 145177073836430722) (.w4 148418107644117298 155309721977428226 155733115558893418 155164260061220934))) (.seq (.seq (.w4 64674911709138966 193730987624302106 74101492766185246 147847542883158922) (.w4 154606837768196406 47365855284499822 51581975257219510 197810072614014506)) (.seq (.w4 200486700599943002 191198112265868898 211323319688434002 150665651198825858) (.seq (.w4 155451430121842158 155873204506662266 38636913907014086 43142724428468538) (.w4 634763996897062 234575894542614538 128005038718523961 97746134919483738)))))) (.seq (.seq (.seq (.seq (.w4 337142518277013870 47217433799891962 204141043314923602 13582346789784882) (.w4 200208433840590482 146865837720012842 29765981241677926 148418107644117298)) (.seq (.w4 155733115558893826 194294083561001030 155450725805789522 200486988315301242) (.w4 140671888316536494 12882198240369230 118858789837013118 341644850755080506))) (.seq (.seq (.w4 193448421745561722 232151243914809662 311282069208764746 140674156949344601) (.w4 118857205035765878 148418107644121118 210899865977033026 146582846719594830)) (.seq (.w4 104220519015291107 220472970213790006 224129168479552114 191198030659003022) (.w4 208227026177430846 13582346732769310 93101853708716966 202173884106344502)))) (.seq (.seq (.seq (.w4 219768745816299074 155163989297407130 148418107644117298 155872671930849538) (.w4 195981425888270790 25122266779293074 352893883056142 155310959044527378)) (.seq (.w4 67033370431395690 156298195736797178 83675577347280438 219766070150760502) (.w4 29765980997493914 156013340741670458 208086288736130498 10771153248917278))) (.seq (.seq (.w4 225254879473897658 210899865977033026 146582846719594830 100561661274723730) (.w4 25835428852993734 227644057813847674 154604475390431510 328559605896518874)) (.seq (.w4 118012389149842302 73961387778444630 205412658598185422 260438504035787274) (.seq (.w4 203301514718291250 200486657644631682 204286681500685914 211323268113175866) (.w4 202175756606967090 156433994067152270 341644850760197274 260474650574786682))))))))
def a12 : List (Nat × Nat) := [(2288,10035690845377474568209),(1721,44432230057275041350131729),(1102,7637726746470062063647),(1005,792320013001820974314114252825),(1600,7637726746468719779857),(2427,72846082598972410419110033),(622,4237314471934754679854554528291134345568550946),(2380,1190971163690667356125609951308),(232,792320013001820974314114424864),(879,2854823455002631593211579371268459263997771852),(211,699644973530020326510569379401228666224651),(2342,62568257507117383041679391),(1850,180359261035653358751159444493578109027789387260592159)]
noncomputable def s13 := ReplayFast.carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s12,ReplayFast.get4 s12 0) p12).1 a12 = true := by
  simp only [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : ReplayFast.Good4 f s12) : ReplayFast.Good4 f s13 := ReplayFast.splice4 h ok12

def p13 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 210899865977036009 155871241707000122 120826918935566790 138418697913441702) (.w4 154885645595124402 4434401282303166 101546794529394986 236935553954941442)) (.seq (.w4 73538840451026558 124486313633582954 205408621376376310 200064449424859658) (.w4 204145879587558978 118859257990420142 140108110403933810 150659977660141918))) (.seq (.seq (.w4 155451430121842158 155169517064885626 232151243854909770 36803245364059370) (.w4 290835190210435510 290695659606315010 118012389288517114 10770045141585154)) (.seq (.w4 156433994060600722 150659977660144854 155873642586908142 145738404529901898) (.w4 211323633147910598 155450674259629682 352266798437754 191199851721721378)))) (.seq (.seq (.seq (.w4 155309730567886622 36805079144306538 283379440383624334 144190253652056502) (.w4 194296974169017990 155450725802776002 150663911687787898 146582846649077646)) (.seq (.w4 306355046015242574 328274737893940133 143766722618009098 124626905240506206) (.w4 73537599083974498 131100966992414766 309697574158017026 38361241559569882))) (.seq (.seq (.w4 191338841118146686 122095700360629554 260439496188169814 16265241107832666) (.w4 225254879473897658 155167554265223502 206254322011541550 200486786495485814)) (.seq (.w4 34410786381959490 73113548293997254 633604364369930 55098733152503338) (.seq (.w4 208226948978120182 210899865977295186 77900456933658114 76639467517413543) (.w4 129130921448507558 16265241011621262 225254879473897658 155309721977426234)))))) (.seq (.seq (.seq (.seq (.w4 155730478500220210 155205349977559110 126454645598130521 155872603200488058) (.w4 225290046484715974 1341604034320761 60729658806706150 44122858330326338)) (.seq (.w4 51439562731880498 307724204115296586 202455358917645814 126736537140272514) (.w4 73679577816435950 200486661875240610 156013340745209514 4580335854753218))) (.seq (.seq (.w4 194151838539653658 155309975380493506 194292838020880150 232151243809427454) (.w4 125330820161506543 197811021873094754 156438885915100710 253261403245711706)) (.seq (.w4 191198112262459002 155871241707000146 201894384723368390 155450480993179502) (.w4 155591639335638630 775771199213882 22174729320203822 95211232446587202)))) (.seq (.seq (.seq (.w4 104923936017943190 296184301430838702 205412658674863594 265787237267476058) (.w4 200486661844176110 156013340745209514 208509673692140994 211042024923666218)) (.seq (.w4 155445863886820746 155591639335638630 291083865631035706 214138047822890886) (.w4 293516160324935790 125327405611681946 200486661944448742 208506955010741934))) (.seq (.seq (.w4 211042024923666218 140675964295943566 150663851526392790 300414526221652314) (.w4 351858897650102 55380556050540074 197815930975094306 147150001366568522)) (.seq (.w4 195981713684108970 208647692537237838 155450480976789634 154601301481559654) (.seq (.w4 155591639477062894 343790973033451834 344320555317529481 77479992518450566) (.w4 140107367334612434 156434449282041910 300406181161797882 124768329795436826))))))) (.seq (.seq (.seq (.seq (.seq (.w4 150663851429138538 47368522158769462 51439562731749814 307724204115165514) (.w4 201471824308409846 156013340745078370 143066741606913474 211605284114732842)) (.seq (.w4 42860490308917122 194292842358837570 307163122564924482 155730766211520278) (.w4 293483339444457542 38361456226535070 204286582637138218 208649255834424634))) (.seq (.seq (.w4 201892400399196698 201751933529560942 155167829191758142 144045620629507311) (.w4 211326636098810 147004707042164914 154604076100427138 131241983586542118)) (.seq (.w4 125335772207976798 200486661944448742 156013340745209514 208650411180496322) (.w4 211042025116467330 2468831134291846 201751933390493074 116464800672846142)))) (.seq (.seq (.seq (.w4 155167829191762458 22280747501162826 221450479001079798 15410808683043230) (.w4 55239818562174986 296186526226391594 116464800659341794 201751933529556162)) (.seq (.w4 207939778776080922 143064392259540778 155730792014485050 156399270390992966) (.w4 311526547344917566 201470445572918150 128990643561371234 145037066443886890))) (.seq (.seq (.w4 143771429775123095 145039488922616870 208507324482131514 2468942662669706) (.w4 154604067476799602 194153659676954958 211040624947958082 204286810306582122)) (.seq (.w4 311563982322341178 122375521978224825 35255103903439030 146582846693515622) (.seq (.w4 155172330265710926 47358588172436674 147002086904889414 43564182030851198) (.w4 191197914558693386 155450480941143850 232152833000937062 156431876566456687)))))) (.seq (.seq (.seq (.seq (.w4 144893970998952846 92115866798590854 311529420678171726 74101485312347606) (.w4 131804667265354942 144190253602639502 201475882921565246 303082611573855842)) (.seq (.w4 42011817458864442 4012386367504594 256639296163612266 43564182030848122) (.w4 128991944705638410 206257873878454570 156013662822274446 207944378729437038))) (.seq (.seq (.w4 208649444845754030 85078171874395755 85645550074662322 9924460456644242) (.w4 17803848615530634 201470432656035814 155871241707001434 155172330265713094)) (.seq (.w4 195981481816821842 55239474957456786 156013873308964342 155309975380497806) (.w4 306041864340608790 80855944187677438 18229887894880538 26247732909117414)))) (.seq (.seq (.seq (.w4 44825012488310782 146582846641602630 155872697734075702 155172330259028422) (.w4 201894367541269898 79759876888238 55239474923767322 156013873308964342)) (.seq (.w4 155309975380497806 103798627498563350 287038494830039146 154604600139385182) (.w4 269168325750497850 73959863068199114 9924456168097838 200199650702331870))) (.seq (.seq (.w4 155872998391354974 194289410686261702 204286625674893030 19212361525696066) (.w4 191197914558693386 155450480941143850 142503052918593126 155167730217585066)) (.seq (.w4 68715666162782538 59751853523272774 191196346958156126 303082830611812682) (.seq (.w4 194012995181023546 155309975380497806 40750036615403286 111117020968322978) (.w4 149011710649897270 0 0 0))))))))
def a13 : List (Nat × Nat) := [(2085,1434569992113219254356437617866356764948402130785050812427),(2185,280416599246032231260795502037116733612049),(1102,94567865352223),(28,6346342069673260605484),(136,51989234063611719284170776),(133,945853593974816104825508716588),(1058,1287461698542986728845850807854648063633072614417416621126218005200907)]
noncomputable def s14 := ReplayFast.carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s13,ReplayFast.get4 s13 0) p13).1 a13 = true := by
  simp only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : ReplayFast.Good4 f s13) : ReplayFast.Good4 f s14 := ReplayFast.splice4 h ok13

def p14 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 195983182523598133 42859300687909098 69736870759834154 191197914558693386) (.w4 155450480941143850 4721051818727014 289818220327409042 156293273751194582)) (.seq (.w4 204148907620241718 208509673692140994 307728447531193738 197808225658406210) (.w4 194152126351742266 207944378729304386 155167730217585066 156257493476118858))) (.seq (.seq (.w4 111116054689417042 155870464318574154 211041788888291782 208649444857943658) (.w4 155450390746833450 87052482506593894 155730766208499826 35255768673914950)) (.seq (.w4 124768514479030890 51303588481535062 145038827374056926 206257873878455698) (.w4 200486786495223662 55239474948940330 156013873308964342 155309975380497806)))) (.seq (.seq (.seq (.w4 152348453632284438 17526415199244618 289888777123594786 51306698048475485) (.w4 307729602982645826 201751933526806866 4013675049062718 146582846647898346)) (.seq (.w4 122375522005454987 193163446360120495 38495398928254882 148978514982274722) (.w4 195983182389256238 194289410708279630 69736870759834154 191197914558693386))) (.seq (.seq (.w4 155450480941143850 87052482506593894 146582846645272690 303078767452557498) (.w4 297875667156439354 155024587823974778 230184183345776834 154603113933244538)) (.seq (.w4 19211202024251438 204145870997755450 303085265866921410 211042158244332738) (.seq (.w4 307728636660094570 197808225658406210 194152126351742266 207944378729304386) (.w4 152348453632282578 19250324886065466 300828986534596957 310539675529578538)))))) (.seq (.seq (.seq (.seq (.w4 128988238311529774 201471824315615962 155872749285611098 206256718427003334) (.w4 200486786495223662 55239474960998954 156013873308964342 155309975380497806)) (.seq (.w4 4013674988115734 146582846647898346 98594382479527507 131379109202300930) (.w4 111114508501061942 277612579309423714 155872697733942678 194013089758386630))) (.seq (.seq (.w4 87052293528163726 146582846647898346 71147564753326078 33007105028331474) (.w4 104643045169367082 13160061246311974 150659874419444614 147848427604872262)) (.seq (.w4 193162810549276978 214132825262854134 201612600448977650 155872598908145994) (.w4 208507019399076294 633574261064874 51303210422437418 155027078907102278)))) (.seq (.seq (.seq (.w4 47364394864157030 145735492667774382 211744325267424450 4014954936598662) (.w4 197808225658405574 156013430941360682 191198112263772014 201751933543061058)) (.seq (.w4 156254383976943934 121111311090255834 77620528335362442 114773683124635862) (.w4 131100992762218542 155028302708408786 59752244335288130 4721167783888306))) (.seq (.seq (.w4 142499363517173758 24982349504512114 197815930880851978 204145845226772198) (.w4 155730792014485166 232151243900915782 208648061970485482 194013068189306926)) (.seq (.w4 201751933388658062 208684440254878014 253264482737265201 201755476901306466) (.seq (.w4 246334077288126318 18789212836270106 494288523821062 56789580422252078) (.w4 156013340742456926 201751933388658062 22027235850652034 98591307220718994))))))) (.seq (.seq (.seq (.seq (.seq (.w4 128567666444017190 125328990501670546 211042132410042410 146865803430532714) (.w4 145740015150765866 146582846647898346 98628879658718778 84381287652593973)) (.seq (.w4 253684096756949562 98591380441077858 155730792014481834 152355415838363718) (.w4 79170994180264250 77479786308897702 270714488058220302 73960391438045182))) (.seq (.seq (.w4 201894367540481514 204286582722335038 248580598700249166 25268389967103214) (.w4 218217901858169002 148415698029445866 200064488129235698 155730792014485082)) (.seq (.w4 155172330265710662 77482144320000046 205410188991859074 155309979727237198) (.w4 144051053663426326 194288774892421254 145036515561019178 148415698051602490)))) (.seq (.seq (.seq (.w4 201331082575943226 303082830611812682 85641126179443002 146865837720274998) (.w4 204286582716700526 22027235850653694 493348055225746 156010514726978838)) (.seq (.w4 155309975380497802 156402551759247126 214136514532285614 262689178705399810) (.w4 279717156118528714 4716524799068914 155730792022872062 232151243899342918))) (.seq (.seq (.w4 208507324482130154 201751933529428014 131241506906376234 125328990506913350) (.w4 211042231214610126 200486898120988266 97749200539326126 147007708103675858)) (.seq (.w4 43708145096135002 195982881882445114 148411686715593026 79168808041126278) (.seq (.w4 146865837720274998 200486713489299242 152354677103466158 155733115558891834) (.w4 76073342329524294 147004251603280222 156011798887599738 211886746384799122)))))) (.seq (.seq (.seq (.seq (.w4 44829028364389286 130116526220185722 155451640582179018 201329626597627494) (.w4 73960163762837086 208647808476450282 207944378729437038 146582846693643842)) (.seq (.w4 95211232446551943 56795305584173406 218219941913763938 194292863833282142) (.w4 131240909986534850 44829028361898370 130116526220185722 205410188991858890))) (.seq (.seq (.w4 201894367543496782 155167730404103746 146582846719594830 207944378729304386) (.w4 156438898943889531 195983182488865870 194289410636583146 279717207778857258)) (.seq (.w4 156008839429686550 155309975380497802 154988528266319638 204144500786405734) (.w4 104925726811166146 45818588751400718 194011388709765134 94370849124192578)))) (.seq (.seq (.seq (.w4 201471858673260602 125328990465495354 211042231214610126 200486898120988266) (.w4 154604604311803566 94401038399639154 299707514588172117 148129941098534870)) (.seq (.w4 218218004826229370 138841503103780090 124486313587052102 146865837720274998) (.w4 201753350884497194 200486700601512254 146582846693643866 155167730430054734))) (.seq (.seq (.w4 253820062402909799 150668971147994618 85645494249396514 191198022069063122) (.w4 118862058309095762 140110550026751378 148136087202763082 155167730430054734)) (.seq (.w4 210899865977033026 200205195554263366 310963850886682751 201331125561923874) (.seq (.w4 303084110512066890 148136087260960578 155167730430054734 197808225658405074) (.w4 220608270287835214 188061298 0 0))))))))
def a14 : List (Nat × Nat) := [(1835,631422266118115882765072457875),(1633,120901474305526874296803473),(1433,94567865638956),(1567,20218780027155796615212),(1434,2538003448238145390121009791121811179073274044611543007266)]
noncomputable def s15 := ReplayFast.carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s14,ReplayFast.get4 s14 0) p14).1 a14 = true := by
  simp only [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : ReplayFast.Good4 f s14) : ReplayFast.Good4 f s15 := ReplayFast.splice4 h ok14

def p15 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 200486455782740289 156013860424062522 155591729529951618 314346518762329702) (.w4 130959838810414222 85781743341996794 258749765917149562 220608270119019018)) (.seq (.w4 200203017948439526 303082611573855810 232151243829088570 155450725745496394) (.w4 155591729529951610 120968468040881766 231728614847880402 310964198567117894))) (.seq (.seq (.w4 258753919033739410 125189567267414538 85641010148608054 200486661832771974) (.w4 194293941827867962 122239758064881998 146582846647898346 155309721977427570)) (.seq (.w4 263713025786320746 271976370944678329 86485542524227882 240456907513209478) (.w4 201469341826227526 156013340742456898 194293941819085130 155449291372171498)))) (.seq (.seq (.seq (.w4 155591729529951610 258895952567965286 150663172889315638 201471854368856218) (.w4 146582846693643842 232151243899344190 193448421680287978 201751937840124222)) (.seq (.w4 231760260176319807 341922799553681613 155026713633165498 154602486851111282) (.w4 240459488763517370 201331095460846918 195982881882445114 155167730327691686))) (.seq (.seq (.w4 209071932147175754 210899865977033026 118857235067769158 218073101338189127) (.w4 45389431546650406 7107464352825350 208086288733902506 274515906843219742)) (.seq (.w4 191056975445038398 232151244019933606 200205195546530114 156433109328007466) (.seq (.w4 155311865163222322 155169237892274026 156011979231270338 156010162580525395) (.w4 193448421781344606 201751937840124222 146582846647898346 35120794906760770)))))) (.seq (.seq (.seq (.seq (.w4 277051101547299130 85641023033380126 202175520389794182 129134550674084155) (.w4 41311359970512442 341921730145625298 159390048170738574 84522381687458914)) (.seq (.w4 288727868795457850 143203050919497938 122662619155210990 200486700594301054) (.w4 327713587627628122 259034581418741038 147285692251836302 94052477082996014))) (.seq (.seq (.w4 236375911082823390 236408548528950846 236373299961733033 32585373703408350) (.w4 327717362860491690 153343584733825122 11052310342473282 35120108818734934)) (.seq (.w4 146868186064847346 318559543508018486 27515401033416978 301394019336921874) (.seq (.w4 312371513387060846 17527974170788902 145317291630202838 211323508680890178) (.w4 153337842525478914 118715797456361026 327711912554205442 10067483100780310))))) (.seq (.seq (.seq (.w4 312406457208210594 73961143128891913 200201484588353578 329506393960289858) (.w4 72414121532263262 153058162724507766 311386351172652367 272120578876450270)) (.seq (.w4 88319905955252406 142502541862573634 118716823879358066 153197435746849022) (.w4 131527035448951378 150388419537733966 200068396501639854 330671527201673250))) (.seq (.seq (.w4 152354449468362706 153055744615454486 118722072404108290 100419279676810391) (.w4 101404519442877234 74102666471735846 33010794577986122 201612596206047190)) (.seq (.w4 209492186151195962 20900112068711810 103797400305966227 91839665920609570) (.seq (.w4 148833551310067430 311386350981291154 78469454219120642 201612600532343326) (.w4 142502541863098014 75511832417080706 200485231797540726 155591639332884738))))))) (.seq (.seq (.seq (.seq (.seq (.w4 118722072401612174 324334204159459922 7811520327684426 33003570241015786) (.w4 209493667912421606 148836282894456194 315324543973884843 152489083760220734)) (.seq (.w4 9650505906061574 209212669677076758 20657884446789894 100707884332157753) (.w4 132366839843854910 33285410423902446 33005928188284942 204286617075914326))) (.seq (.seq (.w4 110694576664414306 342914918764613874 272118727908068974 110690663938458350) (.w4 201612570437554418 211323508676302494 152353006330252590 152776889729093886)) (.seq (.w4 263074180539687938 318703429083407890 144186362379831850 203723667121706590) (.w4 118718520509404846 153056668031192462 324334204295521378 129981535428972391)))) (.seq (.seq (.seq (.w4 201612600399962978 118718520509404846 236371753604261395 332071355900430346) (.w4 342915193932583150 97893057261536310 9640756452197290 150382548254786446)) (.seq (.w4 257342867668797902 20900790785478902 209493968391438890 122092075586492218) (.w4 153337842525478914 153056668031194690 155735928810972258 264520148922705047))) (.seq (.seq (.w4 247638045519316006 124066583675603406 139547965223144898 329963729525345642) (.w4 341221702117163326 124485884139866154 73961366287093554 197811021967333070)) (.seq (.w4 52144916881676342 204145944011015434 193448112491796142 282255387494520194) (.seq (.w4 211323508672369978 327711912526023982 153337842525478914 153581376713597954) (.w4 306603939290620666 131239956375604478 128145759008263822 191197996298080514)))))) (.seq (.seq (.seq (.seq (.w4 118714375865963898 324334221586927870 124344266328808019 117029378471694470) (.w4 120830454667743410 153617178419995470 147282587187880730 193449512492407378)) (.seq (.w4 153055744581109858 142506798253941858 212731218415915270 80425481477686) (.w4 203722267077707210 117136010818164290 128291852323457078 263506172686964282))) (.seq (.seq (.w4 127165677452070650 117449009661937718 263572301224678970 153510220797117593) (.w4 153478906253876129 110694688330679170 105070050653965250 134899320292313146)) (.seq (.w4 201471824308406834 211323508676302434 152776661933432834 153197031946491495) (.seq (.w4 124343772370341327 306602912725536402 191198112262198886 209353394296395138) (.w4 153342292000446066 152780952606021186 193445982299558142 72135750819488770))))) (.seq (.seq (.seq (.w4 127863918930628866 193730987624437314 202175790980994846 74101492976161030) (.w4 91835328187796358 204286617075127902 226239517703971015 295206238603642934)) (.seq (.w4 200486661888213690 208227026222257838 153343494537025398 36807441326641398) (.w4 255228184835069542 152780952606022978 212727052512205394 41730553242392490))) (.seq (.seq (.w4 330671527179911170 200490450056843526 327713145200645790 211322091217163890) (.w4 328833152337485827 197816738420295202 146868444890992642 118158478301535770)) (.seq (.w4 274230816542755010 73678319343437878 85359904549838498 87049866798107006) (.seq (.w4 161362103990032866 204005137803190274 204286694385325634 327713596219921722) (.w4 118716823879358066 161780742972153859 4693378009550 0))))))))
def a15 : List (Nat × Nat) := [(1646,21103806808539248840618477943267622923),(1098,371612771797953239337851441871824020029451),(1106,11543928876),(1581,703177750006289590518573793291),(1102,1027567309819157292038906601614),(2304,5172527018071271650392770611847198),(1082,42374030983494260654911475878680707150),(1679,42040993716283357917392413707200790572),(1105,992904988719166644341731123342),(2436,23295158009466167290089841170764675049148770271290),(2423,347130055658778660659914257424396521144396),(1872,9350822248642179751845819881726099),(1090,6490846479926721241574566409994287),(2097,2843669000842955995396231901934229858035064890),(2048,512569139136398532444149874718),(1092,2452182951305040070603353644873717958682286638749652443152)]
noncomputable def s16 := ReplayFast.carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s15,ReplayFast.get4 s15 0) p15).1 a15 = true := by
  simp only [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : ReplayFast.Good4 f s15) : ReplayFast.Good4 f s16 := ReplayFast.splice4 h ok15

def p16 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 7812629406486701 48625195228403038 152067352550900758 73959966127760866) (.w4 43138043919933962 13730467316171082 212491410671154 200200964881317890)) (.seq (.w4 282255387481150842 75511832409478458 334050429592997166 200484901017167030) (.w4 92369275189530710 90430942378789450 157559391363075702 78470274489322742))) (.seq (.seq (.w4 161780743018450526 75511768061513682 327712165925949770 193731447194195866) (.w4 191198112272553962 193453867622799134 117166375062540322 306598875474103954)) (.seq (.w4 130293839622641266 130254746696095761 193730987624437478 202175790980994846) (.w4 215408817264596854 337422618906922962 328801933381148674 129838701898302190)))) (.seq (.seq (.seq (.w4 155736328170573390 215408817264599042 337457803279011794 62137381669242585) (.w4 274227801418170378 146863501288084982 73538934908591610 239890620275820590)) (.seq (.w4 212875748627123774 193731056290699162 282255421855176478 155728335301449018) (.w4 330672923300925930 337459431017617386 309560092308472501 4434401275749586))) (.seq (.seq (.w4 61714494897590270 152067721618990462 328139167465153778 193450023703615062) (.w4 209353394296264062 330672923128958254 11621140160122834 288306850454773594)) (.seq (.w4 42012036525392310 353697053606282 633574256870946 55098733152503338) (.seq (.w4 215405080510010870 317126902297728386 329082115540322754 91552074875211842) (.w4 157560499546948006 334885092060372746 340101858191676758 72129085961345306)))))) (.seq (.seq (.seq (.seq (.w4 208368201812878578 11621140106644782 76474303061850 15412445044999706) (.w4 55239474929796266 197808234248601866 193731507303288910 215408817264591310)) (.seq (.w4 87895202504576978 327712165923196466 288305497457366594 66926682459383027) (.w4 174593497954059322 175997548668851058 176841947829965646 177686338401145654))) (.seq (.seq (.w4 206818981311615770 178952937142817546 88318248039551734 159952740561127986) (.w4 192609472696226798 304204478543500638 171354044751086950 327712166009181974)) (.seq (.w4 352266838409654 55520958526326306 197808229953504066 169945716427396894) (.w4 282390124877517522 201471549556592718 167693847870771906 165723462902551186)))) (.seq (.seq (.seq (.w4 208366887513035358 193872188932560438 193453983552176590 215408817264595170) (.w4 131629807453671378 140670703993161790 180500899330203722 182471705066935318)) (.seq (.w4 184582831818740818 186693958570284170 188805081027253450 57637776240612618) (.w4 87900717078748374 197808225658406522 200485034068348466 182049844813829434))) (.seq (.seq (.w4 208085949443151230 186552293266626214 211323049104971378 209069161925383966) (.w4 189653766540435458 190353257825899798 190916933629449514 337424362677540114)) (.seq (.w4 93522889334101299 157558377750796762 116745519937161390 128149079031355918) (.seq (.w4 282253381701667562 118716823879358006 206261086674031082 204286913441764738) (.w4 79167708579435834 73960391373819138 73539183997166090 145317360337233170))))))) (.seq (.seq (.seq (.seq (.seq (.w4 157524208230667842 62280807748541846 68046577767752866 56375025677698942) (.w4 239891513831393282 209071442574511350 200064174673041214 334050429592997166)) (.seq (.w4 200484901017167030 70675843292251 150247338400481502 233702143606329410) (.w4 282255417560602282 118714375863997754 330672923300925930 266527736886532074))) (.seq (.seq (.w4 157556788616960789 128292419102907798 337420432697007194 204286913421580006) (.w4 118011959619950366 200064174673035570 193453983552176590 341222681498161482)) (.seq (.w4 190919759609137482 327712166001841778 142503280715179286 72135407149356610) (.w4 92678454892135150 78604646979799650 161784853274369002 211322091217162194)))) (.seq (.seq (.seq (.w4 131240123898072366 202178758677563990 279544774570874434 331648348753691522) (.w4 493854675632570 58764887461265410 38351637889876718 208368201753362558)) (.seq (.w4 193731447309930466 126036775416567670 10770852723886122 16261285379120982) (.w4 155731934612227078 83678850117083138 202175228431108150 334050429592999482))) (.seq (.seq (.w4 200484901017167030 123676841209829278 316739731480842689 196123683695301974) (.w4 13730467144073594 10203470053442826 32580966933922078 157562750089236654)) (.seq (.w4 16265485712821690 83678850117075250 206253046277671114 330672923173528074) (.seq (.w4 200486661903423466 193450070935934638 327713626298193282 202175507496509270) (.w4 118718520466147426 353124895531010 316312373433672914 159390039689987130)))))) (.seq (.seq (.seq (.seq (.w4 283631418891900694 32027971809805358 41557578643869846 149217780257325854) (.w4 316699089088480130 193732181696386502 149428378336171806 149398837577326473)) (.seq (.w4 148689562638554454 142501274918135266 208086284441032070 70783216067682) (.w4 191200491498313010 65803444384536118 193590318804440526 250693211619661594))) (.seq (.seq (.w4 303466256196378570 193870449331208462 190910405234726714 34269584871194950) (.w4 200066953289073270 196126379829728570 192183833083714530 211383272145322)) (.seq (.w4 152352941939950542 279857472847422946 41729522282332486 70615717446442) (.seq (.w4 158401192068322610 299001177321710382 318702381080710766 193588849980151382) (.w4 191200491792832282 118716823879358006 142506798186045442 73960490113763530))))) (.seq (.seq (.seq (.w4 125047502710579722 202175851052603086 41984627284842050 316317626178668346) (.w4 279892841894183822 148271748015787457 494482025945374 144186529938998446)) (.seq (.w4 88319953053880602 142502541708304146 42116667579371886 209497872745957102) (.w4 226277085861189406 144608781040947573 201612596206442038 72414236602110234))) (.seq (.seq (.w4 42153955144567646 256219501711265818 227647588390740658 200061035008166070) (.w4 191198030658868802 208368206109282258 156721194261223230 315324247517338143)) (.seq (.w4 196119735713367178 45397909608406822 41729943050190854 200064174673041066) (.seq (.w4 68188981712822963 196118126024786198 204141112293662502 282249361656452930) (.w4 99255550861841722 147427297286097742 68222791748092126 0))))))))
def a16 : List (Nat × Nat) := [(624,584375708257928208144040878225),(1814,261357629295189370580849308717758795759648),(1530,628936109431965415797735104556),(1356,10425440808671210219556544358637579),(1125,104911311666490717489695375675100517791586665666515188068076748831),(199,29233422721254337148489365110762186663118428700688),(1060,6715299470792104288309),(1061,10414392382447975699095167234729889641016179408907),(243,86069825102527012128846095609185411083),(2251,154914516972122032074531144217744253171021262228914208),(1988,2141108400844630508679652016676554515696320543),(226,889373714041756833035817647279757468263657632317849591044945350521126470491045919),(1671,99068165335670967349634770656930158604863897682178292868971496505643893112864),(1617,261358127755687789924301638636008190001184),(2220,29324186692953556588024927911718785300871963189274),(101,1732280247785396756188635080032892173412943925199776249031836116951065),(484,444121092798432013376653398140895134256818481800971541564800949175448645131487506603557724168)]
noncomputable def s17 := ReplayFast.carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s16,ReplayFast.get4 s16 0) p16).1 a16 = true := by
  simp only [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : ReplayFast.Good4 f s16) : ReplayFast.Good4 f s17 := ReplayFast.splice4 h ok16

def p17 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 70675897190289 227647287887200662 145317291627714134 149114412091643714) (.w4 68227301453662210 33287489168413045 147848839716999182 145031130800004710)) (.seq (.w4 201331095460845114 149116151495333474 156862159502220903 157278182747606090) (.w4 331655534338311070 316596425672164110 200485356150261314 282259033915725402))) (.seq (.seq (.w4 244008403068458298 7811924898021649 337283217112498178 139550155622650218) (.w4 273812229040573802 157134378777907342 145317802730787050 155728335309969218)) (.seq (.w4 79169186162216238 93101647573093286 90146177438518466 205410201914772294) (.w4 215402452002215798 157003081549021490 306598875465327714 200205195554656334)))) (.seq (.seq (.seq (.w4 191200491756135214 128289540440954422 157415316803459747 88315043905962391) (.w4 40040250418499538 124486859228781334 315330410890465562 68046577767745258)) (.seq (.w4 330669117849405310 327712032804116034 200064174673035570 157417082191021634) (.w4 124482688563840911 1338167965327114 198940129943032090 9085636394815490))) (.seq (.seq (.w4 1909579179295158 351850172712670 45670704393289742 280566593541309718) (.w4 316591056734455142 207945748703151682 208086288736130882 209212656808171294)) (.seq (.w4 327712032804640574 200064174673035570 140111764297060730 239889125664689722) (.seq (.w4 114916503800059806 316875246385828030 117167964219706182 73961387757734218) (.w4 200203559269373646 327713145258186306 211322091217163890 316912213120060718)))))) (.seq (.seq (.seq (.seq (.w4 331652416289182065 110694817301202070 156854368440881178 48631702408471854) (.w4 142502825327138390 193590318858966406 129555307112765210 191200491498444778)) (.seq (.w4 87895163803866678 127863541086622062 143767202412466506 156854196676005406) (.w4 290844428664638730 87895163638452602 75515663514145134 155729932950768942))) (.seq (.seq (.w4 282249387432021602 150844201571652922 116891609007987313 134341996554160170) (.w4 193448112430850894 76635095130638434 110980517313481414 327854879300587954)) (.seq (.w4 208086722534248658 200064174673044578 127863540978226802 337843640717512290) (.seq (.w4 73678942145946146 328561710456310866 118714375989562766 115760933013365942) (.w4 97040836951346738 316312072014498350 233697998961971614 221454906985489546))))) (.seq (.seq (.seq (.w4 327849128319456618 334894553806999986 76634523874823914 13862898163454142) (.w4 70383790916778 54959679272714258 129549212417328682 282395807069310514)) (.seq (.w4 193731387161253606 191200491792832286 155728335303415350 288305110840711030) (.w4 142502825448642538 84241602474713903 337988210214903530 74804386774064354))) (.seq (.seq (.w4 96056928657149454 93804402947983406 127863970363547022 144051049371733210) (.w4 97042889896430894 103939498241656930 201612600448582262 200064174673044578)) (.seq (.w4 250302750609934415 93668295555223942 245696892035469306 35544679325307269) (.seq (.w4 245660079948891114 83671308318090342 99718620376270902 205410180401537330) (.w4 202175851050765734 75509285497804354 245696904940423298 201188644175684901))))))) (.seq (.seq (.seq (.seq (.seq (.w4 158234333832222306 334784113076667414 36979902528164045 36948484842262749) (.w4 339679044525466922 160940813760432258 73544462635303962 205408621376374986)) (.seq (.w4 200203498968785418 327711676379371074 76635185411200626 258430341565450950) (.w4 274058963130846778 267333142146778750 288732627617777626 36947982431491754))) (.seq (.seq (.w4 233698969669536678 200208433840589002 206260794381372718 122940108406067678) (.w4 204286634265088034 74843514023777594 128145432668346893 330667352687841754)) (.seq (.w4 327854273467982854 208227026222256606 76635185347109986 79167708419918534) (.w4 306598875509623114 125047502593660474 211321773433755342 74843393764693618)))) (.seq (.seq (.seq (.w4 230573093539486221 70721737120221110 324475165071184310 93529439157422634) (.w4 94087402703754554 299001142738488978 211323607386753066 143203355852871342)) (.seq (.w4 306598875461130738 200486722018020774 90461325000906298 191200491497661105) (.w4 41311080961775158 149816050705040458 128146368815501706 143201521914679378))) (.seq (.seq (.w4 87050485275363398 76641928423610866 79167120253192902 75511772379154486) (.w4 211321773433755366 288025388290348658 191198228220286334 192891148539631390)) (.seq (.w4 282961084927250638 90425985953898382 36949696252155562 118719203301986278) (.seq (.w4 298718280485512630 306598875461126222 193731447066007098 202175851051158950) (.w4 208227232380688046 48624804690954763 158541964199927678 157701215754322142)))))) (.seq (.seq (.seq (.seq (.w4 129980796590559386 90432634709418798 200064174673040762 96335938342162430) (.w4 205410180401537330 74524870403626870 118719203353626810 298718280485512630)) (.seq (.w4 306598875461126222 200486722018020774 13267268938044986 219728392164694) (.w4 9640825052004354 316871634007818546 158263942212551582 209490511082754318))) (.seq (.seq (.w4 191200491682469246 36947982431491638 142499105768411110 339673551168145834) (.w4 74811091219318914 122943552733513930 200205195554656290 67766020920936546)) (.seq (.w4 32581022787502370 149960619387584734 87052220555006170 74522783175614762) (.seq (.w4 79171969066274790 200202829124929590 209212669634352706 76635185402679250) (.w4 74838286932183750 30047765212103513 149956788134805778 199782948736407362))))) (.seq (.seq (.seq (.w4 103656077677531534 108164823723084334 126737057044569274 74241282229341202) (.w4 79026524294285358 142923744902842550 142501103045514810 97040836941256306)) (.seq (.w4 160935600743843938 83498600010949730 339680341367394094 160230126746903991) (.w4 151789004296753414 75515663483872694 303612031720819398 73960498911322670))) (.seq (.seq (.w4 88455936014092350 160939402038545334 327713471672161850 74804313781114482) (.w4 303643388417447459 200208352249710794 118718241338365506 258749997903421887)) (.seq (.w4 125189863636279818 79026515699238966 204286694384539194 80746585101938) (.seq (.w4 7819634619123046 88176707370943578 135466964633063398 151508770533212474) (.w4 148135481781195142 105521202610250934 0 0))))))))
def a17 : List (Nat × Nat) := [(1704,9330534883349362026153227276353612),(884,990420041180295803926968672396),(954,23295503709128702221141112264126683810886440263712),(2251,2308406184016300348624692444508374481758421024),(873,4766878825999234496713590138101905),(2377,1337051412318858264997335998611),(2378,9298023803244585836605),(262,5111679789260390489147618479382589),(1836,410085487544446867841490092626906476281657295083798624),(2305,29324186692953556588024927911718785300871963205661),(531,41874880833625048154391571347549593673),(1123,3651210106861510382687160885313565),(2413,4564054729961832209131596076400780),(1416,41874880833622630118275879859064299593),(962,66632705644742584928590563077814116474),(749,17226335157991618939891347537831060036774865958660113386892001099195298705392955140999836524536266763)]
noncomputable def s18 := ReplayFast.carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s17,ReplayFast.get4 s17 0) p17).1 a17 = true := by
  simp only [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : ReplayFast.Good4 f s17) : ReplayFast.Good4 f s18 := ReplayFast.splice4 h ok17

def p18 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 193590318852017077 327713596233291138 142502812433850198 36945895077252398) (.w4 41696701262661710 32589385099313154 288727525093869530 327713359963296178)) (.seq (.w4 303963895949500246 306604514805357909 73961379212365574 108582294492350506) (.w4 303932972107631642 204145845226774522 193731060626691758 36949760607721242))) (.seq (.seq (.w4 143203613665200206 97040836903897158 75509285525196754 9614609769895914) (.w4 283656646150914334 339670922465710302 160375197811413438 209494325147406822)) (.seq (.w4 191200491792832314 199355779818264118 78604161565002678 233698948158785666) (.w4 269978963163548974 125471076779367610 109004506957416502 277333586821450754)))) (.seq (.seq (.seq (.w4 200208352305292078 202173798226662978 36946552207247490 143203613665200206) (.w4 303960094835939826 316880919833550537 327713359954250834 97042889896431614)) (.seq (.w4 234126167710994450 96337059263483134 202175520389794478 45396440680274431) (.w4 267471903709528494 110413397903344518 152917665747243034 281832711207165363))) (.seq (.seq (.w4 45389276924288806 158509323228091774 31743448445819842 340092434952160166) (.w4 209212180067844382 7815322279153618 329965077268631706 71753922322250)) (.seq (.w4 7811259417830850 157701022333472974 193731060638748826 200064174673041182) (.seq (.w4 97040836903897158 74805219993915346 143209669702785002 105485051882838514) (.w4 157735931712706082 352726375793437 28957058213806094 209212669506289937)))))) (.seq (.seq (.seq (.seq (.w4 150105132230944195 340057960377290886 152454853988778806 32863172193488270) (.w4 66077687629682346 208222791390659786 200064174673040770 251111833229139750)) (.seq (.w4 151090294432268530 143623575521792130 76077737249147970 125048460428118058) (.w4 146868925876340790 45389517440620022 204286582715122094 208227026224484386))) (.seq (.seq (.w4 144050924805758806 110446082793344978 38634598804948117 150980729947230402) (.w4 282918505585518017 248199440774268262 67485547703111606 208086288736133114)) (.seq (.w4 152462765245404958 31741133585843274 41728972565582018 226100640138694851) (.seq (.w4 10768576295018346 148834431708496970 110408561774891202 191200491677749634) (.w4 74526669938824758 142499668411091130 215401008801974826 233698969826305554))))) (.seq (.seq (.seq (.w4 199357871403633966 234373568379290650 45388259015198054 10063041802600454) (.w4 149678942405460870 267622339380977678 74529775165056530 200487684028567526)) (.seq (.w4 200064174673044578 97040836941254610 199356935064848482 103657293104253878) (.w4 91694985615711978 264242874400968298 96619878781623482 73537594787565074))) (.seq (.seq (.w4 78885778210883646 74805194212444370 202173798108173882 337807440364112002) (.w4 93951630182517294 79026515699238966 97044668128237114 278453632700025783)) (.seq (.w4 135322013735394646 73538269090483726 122944506246007402 204143259589086826) (.seq (.w4 97040836964849326 90850105553227027 144470139299236614 201612596209718870) (.w4 101863140345714350 151508813479352037 204286582678561894 327713596219921722))))))) (.seq (.seq (.seq (.seq (.seq (.w4 230566260322801266 70721766980782006 206259463020286210 193731387056264770) (.w4 200064174673041182 34833823364188695 153335652065023746 301568025723474378)) (.seq (.w4 58476428616734737 161643299828467694 161923374616875278 208227026234447426) (.w4 191200491682600758 58486477859427894 151650938043302518 301534701064491210))) (.seq (.seq (.w4 208227026234447426 288025375393259350 191194946985464306 208227464311281022) (.w4 143201521963175934 128145969339111922 94087402857637250 107599919724169270)) (.seq (.w4 118721196397366210 73538299116980322 145315049658322402 204286582716962678) (.seq (.w4 328554369324255310 161645803817209826 202742563548630002 88737230843093298) (.w4 73961366296792346 200202670211143374 202173836766418498 74524870347396982))))) (.seq (.seq (.seq (.w4 142499668411091130 118714354301082098 65799634597546082 200486644765369134) (.w4 208227026222257838 248161470024193650 67483924228932502 48624804383622910)) (.seq (.w4 326581601626562430 151368007155909710 206260459442868654 193590808481830466) (.w4 282255417559422338 211323508672369978 28892463155716098 158964142295679886))) (.seq (.seq (.w4 149995554651050442 149965464147399117 288310466636878058 207944159619130174) (.w4 144327421871329278 142499105768411110 96337604753693170 306598875470039426)) (.seq (.w4 106752668553778746 75509285586019622 73539772309768322 117729707371728354) (.seq (.w4 204286582716962678 9500185406572622 316737485018174806 15270891551392130) (.w4 211108641316682 34274266635510710 206259364122132794 150101408407823318)))))) (.seq (.seq (.seq (.seq (.w4 193589335268594126 327713596233291138 144050924805758806 73544462457442258) (.w4 200487001246862818 161958099350001326 70722475772156313 190914128978942363)) (.seq (.w4 143060836096475138 288025375478060714 191198228220286334 322786090797078302) (.w4 69460986882920882 151227325388234622 200064174673044578 99259729811410942))) (.seq (.seq (.w4 310403692669897230 204286617075781214 75508881653829638 142500329855060098) (.w4 151227049619982814 204286582720760342 288025718945288190 191198228220286334)) (.seq (.w4 89582517757908766 322784202087141542 215403667506268970 107597067667312874) (.seq (.w4 132649466100648414 99716541605022534 73538840280107546 125049096073580178) (.w4 91699830441052214 74524092958181930 105489879388721126 75506790001217542))))) (.seq (.seq (.seq (.w4 200486661887167174 142501102994134702 76635185411200626 247209167251342363) (.w4 92819287995910662 313635891787931954 118012389129652266 73961366282898098)) (.seq (.w4 200486662038689486 202173750810973870 129410459262982006 310405997864389338) (.w4 146437380497278782 159667713781859294 143767113307589178 199779203465418518))) (.seq (.seq (.w4 322786108919844446 341644885215349466 282259033877844462 69002651632342330) (.w4 207941483798005418 238023311332284190 141094183325208658 310262117682319654)) (.seq (.w4 67493149794835494 8092820083640118 38638537291137026 193872030165831942) (.seq (.w4 118716467513073494 193731060716867698 197672156977239834 151788364166534694) (.w4 186099182 0 0 0))))))))
def a18 : List (Nat × Nat) := [(1663,1067170812421951981124641235020),(1900,1177099515636372423470069812232998097482864175032251392020),(867,46953171095561456009285289375761209184756479270923),(205,3133516066495682249540795676390813842459066384),(2416,693292363874435175332081541145),(233,258938815088641707818832525868640259059481382486253592),(225,693292363874475707728727875609),(714,343044507442818025608834480839487581134908),(1638,47135568848344891805559888517759360313888126271504),(1139,283149326825575730368706816098484363935774),(262,623984349274950010882277646409),(877,22016477905773481449975311948233092855028587266160),(240,699660093518786985041900816303853889110062),(1419,54509910523668673070180910231520185895234382528925217370829971973846790938656)]
noncomputable def s19 := ReplayFast.carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s18,ReplayFast.get4 s18 0) p18).1 a18 = true := by
  simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : ReplayFast.Good4 f s18) : ReplayFast.Good4 f s19 := ReplayFast.splice4 h ok18

def p19 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 70730262498447853 327712153079714122 327569315351795247 259030081201052270) (.w4 310397224352945918 283098171684752890 41173453016471298 64952410603455638)) (.seq (.w4 70615717446818 273950200486495170 151791478086899334 161506694041373402) (.w4 160938207820456754 204005129210893862 193872124544620190 200066953559217942))) (.seq (.seq (.w4 118718520509403134 288023790517291138 191198228220286334 60730057139263262) (.w4 51581975518838794 193590761309935094 148132561091892610 2614065318762023)) (.seq (.w4 231302760223151450 67484886471346038 19492852993165054 288029270930691754) (.w4 208227464311281022 21604383564302298 56934419513810774 282813921186124106)))) (.seq (.seq (.seq (.w4 208368206107968354 30509353933668606 148728908835393665 341642948294807733) (.w4 82932261289660370 88317397545454002 254947899341344898 67624962324505654)) (.seq (.w4 30470926840823814 147570036160139326 327713390068434854 56928973383078002) (.w4 306598875465320650 200205195554656334 122091886479081902 208086288736133114))) (.seq (.seq (.w4 192177394719987486 143061042301445610 200064174673041066 249175725322870602) (.w4 193590249981810214 63861793699467594 299006288151124393 142501103047743106)) (.seq (.w4 129412615297371438 73679891300944602 202175851107126758 150346592033379906) (.seq (.w4 201331125656164834 151513490642868707 123504690358981042 73961306189531522) (.w4 197815312490897930 5279333262229646 200486777904895546 145317802731181658)))))) (.seq (.seq (.seq (.seq (.w4 327713600528389506 144050924805758806 155728369663152082 141624153335596058) (.w4 115343728493798006 203298813197225630 73678340817750070 79448719579489178)) (.seq (.w4 200205998605535430 203723632761575078 79063778877445746 22837083078859033) (.w4 21604942019238318 151503985745403738 193588849929029830 191200491792831874))) (.seq (.seq (.w4 70725108496668214 322787620993403075 97746134956576046 260301043513202311) (.w4 79454930048583250 341646444317966410 62982085514299586 13581762500953250)) (.seq (.w4 193590761262219266 200064174673040770 70723570891297098 36949623095363350) (.seq (.w4 152179464975878274 23717206930431294 45819409046374454 280564664854840914) (.w4 282255151263981402 287425781860865338 13581169778688142 152629885720004818))))) (.seq (.seq (.seq (.w4 207950065267052722 200064174673041186 76637732262711294 5277808552349875) (.w4 263355178824046358 306601327882603186 282391018209739510 62982085549820098)) (.seq (.w4 13581762500953250 151503985676058626 150382677232388294 63831505587995710) (.w4 145317575094241242 200064174673044578 76637732262711294 36949623112798538))) (.seq (.seq (.w4 27903155998887518 21604942014127182 23292924127682394 244778547429048706) (.w4 287464882245539182 28499343581709626 341646444318888186 147284764478086858)) (.seq (.w4 327713587639686722 142501103045123926 193731060716867914 197672156977239834) (.seq (.w4 65091510404351002 2609680185099810 208227026177302414 278563309998382954) (.w4 346012471844212814 144187818189194958 339672485876538558 151365468793808354))))))) (.seq (.seq (.seq (.seq (.seq (.w4 160091042688606058 193449912076146234 209353394282894718 202175507496509270) (.w4 199465092108586286 278597561365890122 146443852885594190 74100544946643466)) (.seq (.w4 341220598248447166 200486661823335790 193590318843369134 148129829487187330) (.w4 192466878813669338 54967354563173410 61856018065326086 193732855798235906))) (.seq (.seq (.w4 69457675367061278 240454673962965930 146868925753919874 201331095460845114) (.w4 193731060716869290 155727776963303194 153233775346261846 79447998011867529)) (.seq (.w4 2608318869476854 160092584581861590 191200491681551746 151684580644558390) (.w4 151653454881559001 327713360000386838 144050924805758806 197702114341095554)))) (.seq (.seq (.seq (.w4 118158478301535737 73678336523177446 122233117909125506 200203997213563570) (.w4 202175546159863390 103797400305963279 266772021694500386 129834230945747190)) (.seq (.w4 200202902139378874 202175554749797982 236197353164442926 160795563419969198) (.w4 143763423845882458 318144366095438154 158686382369343890 38211381365901686))) (.seq (.seq (.w4 201612596207357978 200066953448984610 104922737545383214 160939230148888962) (.w4 125047502718047546 200486722079495886 38255413434455726 97746092224614881)) (.seq (.w4 237355047718817718 2603796039925762 86204355311112350 84515462558322662) (.seq (.w4 118716420269610590 131242619257819134 143914082817214850 200064174673035878) (.w4 239328005513189283 202179402989113818 71431101340028206 64960746994342546)))))) (.seq (.seq (.seq (.seq (.w4 158690196102121182 212868833527796146 206254794428063574 208226948884665730) (.w4 211323607386753066 153058252918167154 31707616499410018 149679135671779614)) (.seq (.w4 86631223670939518 337985701966057446 128291925335415282 212870203609122914) (.w4 193448112440673342 118718176901799766 94093011946768514 125047502593657034))) (.seq (.seq (.w4 200486722079495886 143210084957132462 118714375973837298 97752022429305034) (.w4 36528621840305758 327711865170100686 145173427325307082 204145952547739878)) (.seq (.w4 155726690280607146 212906740983603030 43137545611319389 280568783754690578) (.seq (.w4 339114006906209242 159393780729446726 121252984952392662 21609700733683806) (.w4 143060836099363146 204145845232403518 193731060628788910 191200491681552154))))) (.seq (.seq (.seq (.w4 147991638922958390 145173272901784030 316062282067641407 155728335430032721) (.w4 37788378580198166 55244328230264626 127727888718568862 38214709994655338)) (.seq (.w4 208086288736130426 200064174673041182 126877717243171294 2329063172312322) (.w4 225989739473732350 155733940365758673 209065657079240982 147991574479707990))) (.seq (.seq (.w4 148553330434314706 341785612965094498 160516940320152774 327711775123248506) (.w4 160796199196599795 283656409985260562 317438329200642010 200064174673037458)) (.seq (.w4 73960163753529822 160517275326554634 160657952735303034 327712161553258262) (.seq (.w4 283658527353117875 258469188435516462 209071932160803818 160939423408398166) (.w4 340659932314444898 129415454523855330 144186392340926754 294757154))))))))
def a19 : List (Nat × Nat) := [(1417,2653962924301037690906222454449543353959989279),(1770,386140061361619543241551636698348362778067447056695327),(216,155351358659019885880221719),(1056,4888573283619373447162114963898392),(877,190088386269955559543825387685614355090446738974187648),(1656,8397514331020442337494817688502300),(561,1557204060323520568412947935354416820155360034269323993216),(564,5760590602511620879658936514478091),(1441,4888617850067206111639628703473742),(202,25912954957281465808600883524251325847673946224905183637405707),(2010,172884213895745370080187366769273642131467),(1137,12053414732843723528215604467249146463520764811094422385434656),(859,1471364103130337297113350035762114439287804570281816997933),(406,234135372471622233342547869061221819105291),(1404,2810175682880031100837065664291841935449489440),(1091,5111679789260390372052927247024158),(1085,6088447842342920455215837385193196549797527582),(1660,6110748587375297578884863082379777085124255820),(2245,6369137166115874528813086958370827),(901,745940989669836130234341322571121697562689),(1605,1622776003064652835069051646648331),(271,4594297913873998109619863271496992339915956250),(2428,560827382064761408657025714414496170377230),(1836,41875225560307373628953018923250884667),(1895,343041847749438519611726448027109500911633),(2248,919023277830929977004666451691888234234752622089436526807949011103160286111211532)]
noncomputable def s20 := ReplayFast.carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s19,ReplayFast.get4 s19 0) p19).1 a19 = true := by
  simp only [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : ReplayFast.Good4 f s19) : ReplayFast.Good4 f s20 := ReplayFast.splice4 h ok19

def p20 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 7109225584075389 283657462194700302 317438329200647166 192185417715618158) (.w4 259178515275517902 160939234500218430 191200491508273278 131240647874385462)) (.seq (.w4 146868925753919874 200486455744206450 153058364550223418 220471929735193698) (.w4 47641248472958262 492600559994406 156993722707156602 161222680754723170))) (.seq (.seq (.w4 145032290536458550 17803496498729170 201471854484852710 193731069228684890) (.w4 148548782033671962 191200491527799414 85641315084080694 202173884106344502)) (.seq (.w4 200205195546530258 327711912605979094 280560546170306751 243687177983165706) (.w4 2328523142403642 258505687210729302 317442761696414081 284366131948752974)))) (.seq (.seq (.seq (.w4 193731271088473626 200064174673041182 202174313511195094 47684825191879122) (.w4 37795104605019277 161359999358804850 275919546157172778 125055126211595562)) (.seq (.w4 205411271560071222 237496249098379786 201471824308406110 204286694385325734) (.w4 207944541946975614 193027368861374066 17807915942614374 147001824875057310))) (.seq (.seq (.w4 47639641977455246 274513262088884478 258468741910697350 143904904349553118) (.w4 191200491489788898 47684825150068278 144757081710863125 327852504173675911)) (.seq (.w4 74246728382353266 111685064777339354 77198474769933118 211323633226551294) (.seq (.w4 160517275383435734 62141719480046970 191197914558693386 161361442571753246) (.w4 236795446916129890 196409041570172902 37516275484401682 200486662052843886)))))) (.seq (.seq (.seq (.seq (.w4 193448576348262870 161355755898081298 55239474948932998 160941935797278198) (.w4 208086731123793750 327713076528747906 144189540551926767 41307722304000118)) (.seq (.w4 131669573557224350 143203059497898142 118718632285637898 121252241907064850) (.w4 33992727235863654 37657395224847054 161359484218187806 42010464571426182))) (.seq (.seq (.w4 351863048700882 11894003592398374 206259407220837594 193731060638881346) (.w4 160939698302162714 202175747986233206 145180720250032594 282249687911698450)) (.seq (.w4 160761350851335482 23017827237698346 306598875509624826 200205195554656334) (.w4 143204094775960559 192177119819665618 212272330384366 198237490764776086)))) (.seq (.seq (.seq (.w4 228634460071993262 37657639921459990 193590563665809378 21463534408372702) (.w4 83674542301323094 129553340114995254 200486455744206450 161361876363187770)) (.seq (.w4 314627469881222242 200199156644516050 200064174673040962 193448576348262870) (.w4 37511330874762338 198233659642946534 200486662054550110 193448576348262870))) (.seq (.seq (.w4 34977657595176034 200064174673035874 84486416835743330 280564609209405390) (.w4 201471824213909310 21468821558728282 281445897812647766 323351356705673581)) (.seq (.w4 237503249860334054 285353845427602070 160943679685463454 282249687911698426) (.seq (.w4 73960163804648762 202173355676606986 200205195546530258 327712166009049558) (.w4 41597430715557299 111535239205951634 84517652926763034 153055761951561730))))))) (.seq (.seq (.seq (.seq (.seq (.w4 145176554139096670 200208433840589186 205410201914771970 207944541946974286) (.w4 200486455744206450 21181616933639854 34128843112514250 23718658613121498)) (.seq (.w4 21226177233092622 97749283324109925 4442046449780390 142359910123641110) (.w4 208228361780269530 73961555321755446 160517275326554634 160657952735303034))) (.seq (.seq (.w4 23714324920211222 34551068480308794 634721265714378 282259033877840858) (.w4 161186857556317498 97744013399235026 191200491681550334 306598875509626422)) (.seq (.w4 193448576342888526 129131140435744322 207949640025969130 293658216272665043) (.w4 74387722517450782 71854060926240942 108305118771220486 145176631441297894)))) (.seq (.seq (.seq (.w4 108861514676244498 202173884106344502 200205195546530258 63263586416005590) (.w4 280562208145866774 160934376644347162 146306401054041186 16687178530492574)) (.seq (.w4 232011794993713126 232573490788106966 73960103676417622 200205247042757130) (.w4 60870675281543750 9359521896661006 280561224565982370 160934376644347162))) (.seq (.seq (.w4 2608267245850570 193448576156770322 289287056411791830 129559219860873134) (.w4 200064174673035874 327713359966569442 41588922240894659 82547104751487994)) (.seq (.w4 327851679529240886 60873870948893442 151512721904305198 142215311442124718) (.seq (.w4 72269306075742 339530245103484942 145175630721259094 191200491507614690) (.w4 306598875465324086 160517275310428238 160657952735303034 339574376010946326)))))) (.seq (.seq (.seq (.seq (.w4 151513507854618749 192740340352749822 200486661903426994 160657948431687510) (.w4 160939221516359446 243691493667742818 282254902148932706 227750342314104122)) (.seq (.w4 154323009077191362 227227506387259394 76493455799814238 493347918909394) (.w4 151508813257313578 11055136440786726 145317325810368850 34977657595565890))) (.seq (.seq (.w4 306598875461124706 125047502593660474 211321292419700430 160517275383435734) (.w4 37794249955153274 284360097391116490 282259033877849522 327815130326439226)) (.seq (.w4 232719189010484598 208367999943119102 306598875465322974 193448576342888526) (.w4 327712144527005250 247179966853748502 224832086961103514 143059792413528430)))) (.seq (.seq (.seq (.w4 282253467640469158 193448576340923706 207949640025970550 313080091841892302) (.w4 223958083597701114 236512473998889058 149679234560364610 17523988617038194)) (.seq (.w4 313071812047867878 25550792797261806 153059120612446206 237358118620436726) (.w4 201612596207353894 79165492317591330 118012140039506610 125047502603882130))) (.seq (.seq (.w4 306598875474107818 90146778851905530 205410201914772294 200486722079494222) (.w4 23292649313736366 43144718162396322 34981840973012774 5559188892746802)) (.seq (.w4 56085579202626118 776197259329550 339531525018289118 208227219580588510) (.seq (.w4 191197785838655258 207944541860728786 34877713751544274 144045598923626933) (.w4 143209965885888951 126879765821458010 34836868648079726 32476462))))))))
def a20 : List (Nat × Nat) := [(1895,37221893102836973007629898317683752990),(47,37221893102836973007710967509425807390),(1836,2981870772925189118257524352622606),(338,37221365752748454674359348361183993889),(353,28683385885124785465664910818610394136530181636107),(2286,4543693078291949298011411348725805),(920,67705269718598601429966893),(2299,1839185485805329158260019189270424220532566879465954951180),(1652,4081529140245942619891387179605590826860224557),(2086,1961814315354243579600553061723719717222752308048527876110),(150,3310489705822167825211802346044412657122504205858906406928),(2412,67705269808670593977376813),(442,82215220537248120719286299),(543,67705269569975415277461531),(2224,15167317007366852512192245174131644273759857397131312804151308),(247,68139354787987015327724076205555586220656826922465202931613243988273143666049856485589003)]
noncomputable def s21 := ReplayFast.carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s20,ReplayFast.get4 s20 0) p20).1 a20 = true := by
  simp only [s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : ReplayFast.Good4 f s20) : ReplayFast.Good4 f s21 := ReplayFast.splice4 h ok20

def p21 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 143908512234800093 306598875461125090 160517275310428238 160657952735303034) (.w4 493347896104726 339531525018289110 200066953559216606 193590327449032478)) (.seq (.w4 47649167151961402 230325461743243390 284360097376045182 129559219901367346) (.w4 208086288736125922 200064174673041182 230704996464792030 6685509633769582))) (.seq (.seq (.w4 230317958664224786 70585698035110 280983462945824638 160939672532227458) (.w4 282249709389157758 327711775159686458 327855888447079387 160657961171354598)) (.seq (.w4 160939221516359446 15728481768121442 493897668958953 230317954161385254) (.w4 11055587493873306 259171956860457326 34978018375437886 208227464311283506)))) (.seq (.seq (.seq (.w4 58055272676660606 15700886458271454 146868925753919818 200486455744206450) (.w4 37794361587209786 160939152833716054 82122717879968866 301818031524616158)) (.seq (.w4 128144483471925790 252837056262771162 61855897956320282 74717509126242) (.w4 73535816818688986 79167390667049558 205408621376375410 200486661889925642))) (.seq (.seq (.w4 200064174673041070 207944541946974686 327713145217422962 34978018372423710) (.w4 95596998783733874 135748452418521590 190353979380797210 189649561794188574)) (.seq (.w4 160794412425745674 353697118360850 129833955996927522 122937157492738178) (.seq (.w4 160939230148890990 202175747986233206 204290465359270354 145317811317708090) (.w4 136026650359532231 240030722218199086 97040678163124514 187256955770836214)))))) (.seq (.seq (.seq (.seq (.w4 184864354042451130 182893960483902586 180782838027064382 178812448763876358) (.w4 177545772738876366 175856871311086506 173886486342865786 172197580646191938)) (.seq (.w4 170649429618397974 168819782138532582 245521674627125938 318282646877443310) (.w4 166567333726982798 129832671651892646 179515732457362042 192886627107799658))) (.seq (.seq (.w4 145316686165381110 182613108275746622 165160491473376934 206396558421332562) (.w4 186553251146569094 37793923544719154 211323633159179482 169383685606807154)) (.seq (.w4 200066953517007186 58337585183397470 34697827507568650 193730064210138426) (.w4 181059846213535842 160517451433053486 165478482412901754 35124008767131857)))) (.seq (.seq (.seq (.w4 200484175121155050 193448576348262870 34978018542817758 71425123889877599) (.w4 211323633159180762 204286634261942742 193448576299636290 191197914558431234)) (.seq (.w4 193735153702344478 250729721984623359 282255391782411826 243656835299218746) (.w4 315151487966975326 339108054386811810 148553476424143470 352893847278174))) (.seq (.seq (.w4 282395806972577314 200489127099565018 208227464311281022 160657948431687510) (.w4 160939221516359446 281018647317914722 160801937058112261 83678231638247478)) (.seq (.w4 35255220027204366 160657677857396282 160517275339659030 161356597843793274) (.seq (.w4 315851262819114802 160793428911522938 37652069313618918 209493869784269866) (.w4 200064174673041206 193448576348262870 327715816687866334 327852504165811243))))))) (.seq (.seq (.seq (.seq (.seq (.w4 252700454908535558 200486661902893846 208227026222257838 207944541946974686) (.w4 155731934447212146 327715816687862754 65804342007399474 339114690104857062)) (.seq (.w4 160657677857391666 160939221516359446 339143230008665186 266768302349950809) (.w4 17813121342315478 37516889511501362 200481602339537290 200064174673041186))) (.seq (.seq (.w4 148549486403457502 244075890835006562 148271859719406754 130543493227413506) (.w4 283661327784545578 341785897614773870 27796489467528242 83672442016698370)) (.seq (.w4 224976621250611826 16968696448359182 6694387318194286 55248026380996686) (.w4 200200977708811538 208227026239297090 200064174673041206 202174313511195094)))) (.seq (.seq (.seq (.w4 155730461304099282 148556994011530210 339111600708756578 11892521812042958) (.w4 54959898577016310 774071250126090 7107477244674050 282255387481147114)) (.seq (.w4 155730942346597690 62321523939017698 197806756843947545 148550319502725742) (.w4 191200491681551746 62321523950556726 318000454500290769 21750236371682330))) (.seq (.seq (.w4 193731387052851830 200064174673041182 145176889155850718 143063279868383562) (.w4 207944541808173058 34983266867810770 35264306819604274 331511777649431014)) (.seq (.w4 282395807013077006 155730942354199938 288301094970789166 160517451433051882) (.seq (.w4 280983463105992058 22172259890044758 492639417836751 156993722715013246) (.w4 161215920552877994 193870252044910678 155728335225688018 70469696553286)))))) (.seq (.seq (.seq (.seq (.w4 73960103503404926 202179518954676746 288301893986096706 160517451433051882) (.w4 282257607831393658 327712153108551222 128144483463241599 191196798122398170)) (.seq (.w4 193448576224924126 244646988588585170 251260812854627050 329264564714406638) (.w4 317574900539660594 34270074483450670 93098327700082898 306598875465322130))) (.seq (.seq (.w4 37647954901143630 118720869738549218 155734605917652714 200486661887951842) (.w4 160657948431687510 160517275339659030 144788121709516154 196828530983372245)) (.seq (.w4 280567525465593302 42152275831891310 492583369769402 201185045218927810) (.seq (.w4 10776418870826374 282249168223797710 324867421256750394 200208708779444278) (.w4 128284524996400706 154325955425505147 41311368453227426 94092926035627926))))) (.seq (.seq (.seq (.w4 16259545873322014 324932583332057298 306604514799458941 41738580298239466) (.w4 139405406659084290 38351101176910298 201612570437555770 145176889108927870)) (.seq (.w4 160655465897333170 10770783763765014 16261285379120982 193448576274075858) (.w4 133921075812476002 200486661867641330 202175747986231330 233739784797622738))) (.seq (.seq (.w4 75275801926325 161362812779564622 125336090260610234 201612570437555770) (.w4 160939663898121598 143064074435499634 327713145217420862 191200491491755074)) (.seq (.w4 134759316153800246 106474062669089330 161078163758686047 240595261158920682) (.seq (.w4 331084943561007898 191200491637375726 144753370973804086 298971259494409314) (.w4 98312435156064170 316205768109269786 0 0))))))))
def a21 : List (Nat × Nat) := [(1177,427439849586426172592717993862783314403345),(1179,82212268724886522042654731),(2144,1228113597327235647930260365457),(1028,1008887135535112251),(2354,25922927714302080122164775598468358173),(990,344402977217114845826746186724789172166687),(1660,42041379101874983511005411003291803721),(2242,743218730734384425070775030300762739826714),(2007,133595638178366549218451514),(2246,7710862104088423189304861605518922357532796928144340291639084703618842935511159767054)]
noncomputable def s22 := ReplayFast.carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s21,ReplayFast.get4 s21 0) p21).1 a21 = true := by
  simp only [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : ReplayFast.Good4 f s21) : ReplayFast.Good4 f s22 := ReplayFast.splice4 h ok21

def p22 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 136875829866862285 315606074729761702 4437485082055046 106475041880212546) (.w4 145317691058622014 159389636009465718 207944541860728850 193448576224923642)) (.seq (.w4 191200491497656290 327711865182819894 260863439673006579 88881992517617706) (.w4 105915270143478322 202175851106080322 128143787531504942 146300322579581674))) (.seq (.seq (.w4 88562770220750494 212732902077433926 88738703815284710 118716420155837698) (.w4 341504438798616674 306601100443460202 128144483380299830 157002780765000154)) (.seq (.w4 233699519333467158 200486661886378446 200064174673041066 159389636009464286) (.w4 207944541860728850 160513409853231314 233807285702432122 70722071955970534)))) (.seq (.seq (.seq (.w4 161215920374226938 207944541943960958 282394162169188818 353740000133122) (.w4 208226948919002658 233876433602154974 156996600527000025 62142737493334654)) (.seq (.w4 127866044798795786 125336090207653966 201612570437555770 160658197542147386) (.w4 160517275339659030 327711659157689722 10346191855586795 149679234485522358))) (.seq (.seq (.w4 143203038243390470 105913234556653958 75509285442882282 128286225766615666) (.w4 201616160988791878 125047502593660510 73960752291976910 211321756287831530)) (.seq (.w4 160517275383435734 204286582833878394 30333298907974047 147567725771557234) (.seq (.w4 253962814288627618 69876324052705062 492583395984662 240592916333004510) (.w4 59464232532247278 282535299101426758 201331095460848466 193730987624437346)))))) (.seq (.seq (.seq (.seq (.w4 202175851065710366 236654504191791134 85641963864395730 160660641314834486) (.w4 143909985425364758 311074743789883646 125051827624679322 100563204053994218)) (.seq (.w4 121387206906286158 121818005095258614 324333366652112130 143911213779066882) (.w4 202175851106080322 207944541860728862 327711865347838418 318842899457022451))) (.seq (.seq (.w4 147144993444143726 160657948431687510 324374727268177686 23293869011182437) (.w4 144188539696255342 193593205188530654 21609559060452738 56934419513810774)) (.seq (.w4 197675411427397962 260161521612687706 125336227594442394 135602814399751170) (.w4 125046995791711514 306602887078938678 204286694384539194 159389636009465718)))) (.seq (.seq (.seq (.w4 193448576265162770 160659065087656010 288023790504974102 208227464311281022) (.w4 160935063988275162 155730950891308046 191197983489595890 60026636103427170)) (.seq (.w4 193312262506349686 143208814821311798 87615986378015570 23574974612572094) (.w4 55239474980127114 197816776948385126 324334023833231194 57218578732880346))) (.seq (.seq (.w4 201331202835026034 193731060638881450 193448576348526362 191200491490054622) (.w4 233699351829354038 236654757596565714 142506707984781782 311948386148066307)) (.seq (.w4 153059240875987434 144753371011421790 207944541860728786 324374727298453970) (.seq (.w4 79447998011867529 208227026307192310 55661811991740811 72071755014122) (.w4 207941642721231234 56928973453989662 322326037384200586 235806364112719874))))))) (.seq (.seq (.seq (.seq (.seq (.w4 280561581048660642 129134584948524874 21607570432004186 73960258217510482) (.w4 16255603096101386 2604758228739074 160937941684261194 202175236921827158)) (.seq (.w4 161360278672184898 160517451433053486 306845618342532474 252413512204224390) (.w4 137578124506535710 110978778897258138 156997068598086654 235806364205780998))) (.seq (.seq (.w4 70963618847898 201468422693921954 145176631451129442 118716420216918450) (.w4 104920456856408034 205410180401531926 73961555377985398 160517275326554634)) (.seq (.w4 160657952735303034 56932753038186262 161224690678301066 155730654399890446) (.w4 200066953403898354 108905632596563258 156992670429553261 282253377327407082)))) (.seq (.seq (.seq (.w4 207944541936489786 155736031837622750 69457675396422130 108861626479614890) (.w4 16255603012340186 204144647046500322 208227464311281022 282249112488710622)) (.seq (.w4 155727145595508026 324374727259396594 280566073645532717 71753923108842) (.w4 157002132276183702 324334165597031958 200064174673035878 306598875605045578))) (.seq (.seq (.w4 193448576342888526 327712144527005250 31605686441318166 161078094987199546) (.w4 148269153890013018 160795756782619594 156999765814873170 62559100177940606)) (.seq (.w4 45389543005429738 16255182053244942 289286618153681570 161365050319774702) (.seq (.w4 104922411185807982 146860228661807158 201331095460845114 160939663898121826) (.w4 145176622820562546 282249112488317362 155727145595508026 324339542887307762)))))) (.seq (.seq (.seq (.seq (.w4 110974892063752267 123219268312178170 126736369632873386 129837593735800046) (.w4 352563347525998 115760696722392610 201465794229638646 204145879586772646)) (.seq (.w4 282255387481151150 211322250246952250 160517275383435734 36525795750516090) (.w4 327711865385324874 110837615038931970 117874920276167762 74100536132308398))) (.seq (.seq (.w4 237919535430569490 200486777904893546 211323573100680802 134795442011313778) (.w4 161365050308628793 331373758721759814 58337456427831662 197808225658406630)) (.seq (.w4 201331095460845286 208227026222257838 159391375479738846 160655465895235602) (.seq (.w4 36527281810249494 327711865385324874 2608129929973870 154328648373012091) (.w4 24701544774968790 154328648373012403 20901499438179794 161360373039562754))))) (.seq (.seq (.seq (.w4 118718215668960326 191200491507748946 160798625797051958 85642766723647050) (.w4 238343362638578390 233697440669048334 73960752177292290 202171182423155210)) (.seq (.w4 200205195546530258 201612798188392918 2011559879054942 4434002103042066) (.w4 25549903867353254 327711865354393146 200064174673035878 198094068834177354))) (.seq (.seq (.w4 161326400859866746 156996540264422186 160794837573506566 58340170774422026) (.w4 233699352097390666 207944541936883258 327713145217422962 306600516173601267)) (.seq (.w4 258888871198788870 106616286106552650 202175520389795190 289287086468668363) (.seq (.w4 309838504860125382 252417592484235994 197808225658406630 201612570386697834) (.w4 73635130 0 0 0))))))))
def a22 : List (Nat × Nat) := [(752,71118586347776620344868434697551765649),(862,17562435388437725151379),(98,212356968458556900681388776366814552752139),(466,11952558075689553369318753346632551485775003561715980099100683),(1033,1918034247200885179041181066585708283836858379),(1660,8264843987387584946241),(1778,5131964675349690507839745165459532),(561,3825064810489690795499379556966645656989368971604583710778291518512095704683599216685)]
noncomputable def s23 := ReplayFast.carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s22,ReplayFast.get4 s22 0) p22).1 a22 = true := by
  simp only [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : ReplayFast.Good4 f s22) : ReplayFast.Good4 f s23 := ReplayFast.splice4 h ok22

def p23 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 208227026179524805 250306543060193758 159388828584970334 207944541899657234) (.w4 79069285061170554 160796349400292209 148127952464058598 282253467640469158)) (.seq (.w4 145175630719948090 250306542959136762 118012140045404254 306598875467162334) (.w4 200486455744206450 144753371041568314 201331323211682262 221734826195654238))) (.seq (.seq (.w4 142499690106783930 143207340729665666 67206615523592502 67624962361460594) (.w4 220185692759851014 201191942653020162 209071451154617950 36666477391058750)) (.seq (.w4 200064174673035878 65092369363600978 316312029865115942 158685497437652026) (.w4 87337333267042462 337983477113491430 27096873599574738 247210322579492462)))) (.seq (.seq (.seq (.w4 73544921954721822 83671376854583682 206253046306506954 36664527626245838) (.w4 201331095460845114 193729587452909230 202175851065710366 250306543057702942)) (.seq (.w4 159388828584970334 76637465991516178 207949640025969006 76632689983391875) (.w4 233696899602125166 160515522991557934 193450023863783894 43136394516924547))) (.seq (.seq (.w4 45387945482584150 41869404933390378 3489156449895586 148269136786821601) (.w4 89165468835841174 149678134974679082 205412658564890750 289290277524931594)) (.seq (.w4 249884227514599986 105907814080390014 94085426962566802 145317691058624058) (.seq (.w4 191200491681551746 202175851065710134 161219154583031838 160655465832717258) (.w4 159388450481575702 128145978048450578 98315136627708370 310400852676284746)))))) (.seq (.seq (.seq (.seq (.w4 73680076048113086 93665722767968218 146862371684950634 73961065669009930) (.w4 200202987844739966 202175520389666470 75372563763761182 207944541899656494)) (.seq (.w4 159389958042752378 98347452086685714 311814056728923049 61436837984145146) (.w4 55239474974759398 115760486235575798 201612570437554254 208227026222257838))) (.seq (.seq (.w4 211322250255603510 160517275383435734 26392696588932474 329361713808871898) (.w4 206251461401846566 98310042683507438 204286582673705934 191200491681551746)) (.seq (.w4 202175851065710134 233696899602125286 160515522991557934 327713145261593046) (.w4 311812062759454850 204145879587687306 231303326002943662 41730587520729746)))) (.seq (.seq (.seq (.w4 318840782034633366 193452467430819482 208227464311281022 36666507455833186) (.w4 41421737323725526 62987415551809966 193444272619062434 145180720250295678)) (.seq (.w4 20020503679406074 208368205944390530 139830624398053358 327005467745260002) (.w4 213169986144118 198655343571305638 20196583559201462 38351100886450178))) (.seq (.seq (.w4 161365131919040542 36666477391061862 331230585868190302 206252526685331286) (.w4 204286913391039874 131242627970307386 270711730783588742 143906420587170390)) (.seq (.w4 73960752155134698 200205195554660874 160514728344361930 233700503040233942) (.seq (.w4 229236185124901298 313352732998304341 129134576366855246 70722780629635554) (.w4 106050514495017078 93101987000159114 73959287542714002 200486662038689510))))))) (.seq (.seq (.seq (.seq (.seq (.w4 211323693350065838 36666507454781042 331230585868190302 76637667968355050) (.w4 75372563763762490 144753370934483442 193450023708201426 313323829184238046)) (.seq (.w4 222022215403933682 200204001607361262 24850275080672834 229195481827835910) (.w4 282249683607951134 160935656730334522 250306543016543250 159388828584970334))) (.seq (.seq (.w4 207944541899657234 225647487790159226 51590384825606750 38492968148074622) (.w4 24841444755965914 9078034020631106 146868187193475078 36662766427904370)) (.seq (.w4 76635958400061434 142921219612938726 208225462786660850 160657948431687510) (.w4 160939221516359446 327711659157688350 158691617879923187 277895939752005658)))) (.seq (.seq (.seq (.w4 74241900686025246 26390836797835322 127862810779524030 142219602128079822) (.w4 318988954329616714 197808225658405074 204286617076045542 209071893536380738)) (.seq (.w4 211322250246954838 160517275383435734 144049236853986682 233699133007659754) (.w4 200486387055797346 8656513065716275 10486229525275734 211121273241834))) (.seq (.seq (.w4 7107464359772162 218780795916982522 209071932198034366 160517210943332182) (.w4 144753370959123834 142926051356377834 306843174506139902 318983254678374278)) (.seq (.w4 106332092482519106 208227232337562582 160939423408398166 148549220105261490) (.seq (.w4 40991862889191922 280842944378511966 492853958476478 224969092038852610) (.w4 249879674848740418 306598875465320326 209493861093412942 282255413264323966)))))) (.seq (.seq (.seq (.seq (.w4 160939663898121782 145176622820562546 148556796317208574 191197794553371122) (.w4 37229984566842946 24422861503275938 24709533383197870 493042926551614)) (.seq (.w4 192317994740416514 38361357395237114 209492117568160226 200066953448723838) (.w4 193448576348262870 274509272182624734 193875891258462334 38388952601793850))) (.seq (.seq (.w4 257198917771268385 213151833419091514 143204962399360914 218779004843400718) (.w4 135605490012199870 104923802705660502 314902387325733194 67768491634008586)) (.seq (.w4 10490979609284686 8938507900485866 7529457774690318 200205216847823054) (.seq (.w4 208227026231694942 202174313511195094 144753371004080594 148556796317208574) (.w4 200486387055794674 153054821190668254 161321148417639490 277891090746116058))))) (.seq (.seq (.seq (.w4 73960760904327006 83108048899737662 155730371062991822 26257276348603438) (.w4 142921721926717694 209493899849045590 160657948516489014 193448576342890262)) (.seq (.w4 148556796427571634 191197794553371122 70584651847234 208370151852940046) (.w4 200486387055795834 7109362779465211 91831883468838390 208227026362765522))) (.seq (.seq (.w4 160939423408398166 91876396572938366 155729275954334601 21642870766895718) (.w4 106329966570048393 36663853052232771 289286261853160467 238348452133016042)) (.seq (.w4 159391435600238174 43138842793283602 104925903042977622 202173884106344502) (.seq (.w4 200205195546530258 56969844531204566 285451514068408597 32019047772652546) (.w4 149684152498333206 203790410 0 0))))))))
def a23 : List (Nat × Nat) := [(2229,27120120289824279526534236766536932085164901217476452556046382),(192,4594296541612245951279233985195436022436470829),(738,10263993674613434069407999745744954),(2265,1427420576919855611573085869868155095570726940),(138,47134855221774452222040057011394012352359736557596),(1019,88858741259075321353003042),(2226,89463204168880436581605417),(1660,1008887140367016001),(2430,363997897085594374786490015761),(652,1008887135535112239),(153,688804958851606935295518368071987224731659),(272,688804958851678741259070039175265327931450),(260,6085148770251895056948043316543500),(404,470992837197670799455307675846549233541185),(163,1845897366706113611708480757047307),(1554,15483060701560478280221930796833111481590707148470681655459852104338185868527330060560267123304573782109905272836)]
noncomputable def s24 := ReplayFast.carry4 6 s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s23,ReplayFast.get4 s23 0) p23).1 a23 = true := by
  simp only [s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : ReplayFast.Good4 f s23) : ReplayFast.Good4 f s24 := ReplayFast.splice4 h ok23

def p24 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 161356232830292221 143202131802268386 121248599701784882 26951299921159270) (.w4 135601229343560010 306598875465321382 280566219653058638 23434314386834606)) (.seq (.w4 45389276712337642 70375187087614 201184456506540246 201612570437555770) (.w4 193731060643730822 209071897844848410 200064174673041210 202174313511195094))) (.seq (.seq (.w4 159389636001337810 156999800191914002 7569001843591730 143205065281706273) (.w4 26951300177797590 85642899900928330 306598875465321382 201331095460845114)) (.seq (.w4 191200491682338626 202175747986232886 144753371004080594 91836002405519486) (.w4 311065857204364386 154321260969920554 70728295327799586 321801084080033766)))) (.seq (.seq (.seq (.w4 106055153081328298 277894505291780426 153055401154519330 282255185624766046) (.w4 145176622820562486 233699132886815154 207944541871079638 353740034478446)) (.seq (.w4 54957991369704994 197808221363307074 208226948759883854 62176697808654814) (.w4 145034901701072421 298302214310400490 312232983566549782 209493899720458722))) (.seq (.seq (.w4 200064174673041206 7536587558556126 207944541871083598 144753370849020474) (.w4 92157871417528686 155730431158197645 243696489681719242 209071932014264802)) (.seq (.w4 17000157192986454 226380650346911993 153054374479209082 93804480268534242) (.w4 104781304269965358 129833144161340330 201331125344994046 191200491682338626))))) (.seq (.seq (.seq (.seq (.w4 160517451433055798 148552836481357178 327710044247759346 161215916057854167) (.w4 233417876937710206 197808225658405074 201470196486835818 282255387481151074)) (.seq (.w4 160517451433055798 144753370973803898 191200178040541550 151504449714591522) (.w4 327714373566922966 236795288885041791 287456738844284262 70375491965402))) (.seq (.seq (.w4 7107464665045594 155734249502475278 212168247082682922 317435984263579762) (.w4 201470385429482574 159391311121290842 271977998859046930 7534079175890722)) (.seq (.w4 193731447213330558 191198112272552414 117166276288386846 306598875513686402) (.w4 193448576342891134 327712144527005250 340237801276020502 106475183758315546)))) (.seq (.seq (.seq (.w4 73960752216610398 160517275412013578 160657952735303034 287461072432338710) (.w4 3880109969047554 282256164828153966 7534079337371190 159388008174784990)) (.seq (.w4 79415546557304850 13726322638652438 7247982797987774 3870609794728138) (.w4 271975739630751714 233699132759019730 282255391775987266 327712153116808506))) (.seq (.seq (.w4 304489569801509363 96901096057671758 155730895099857450 71500501550618) (.w4 16119233459332410 201612600540341186 282255387481151150 193448576342890038)) (.seq (.w4 207944541967818442 191200178260218334 319941729423791906 306601087364434306) (.seq (.w4 197806881470096546 200200462363598630 193731382758676062 200064174673041182) (.w4 277329124386215538 160656513806438878 233700717864490774 104080235625948258))))))) (.seq (.seq (.seq (.seq (.seq (.w4 48627226992250902 282259033915725406 104114918736467258 295484110030049609) (.w4 189086598955079166 187397697554289906 185844263716066494 184582853294888054)) (.seq (.w4 183454492370605170 181205059082458186 179093936625751054 177828119567471574) (.w4 176138354877993906 174167974204871554 172338326724875082 171494279750423322))) (.seq (.seq (.w4 170509155985855654 169664765414675650 168679628765074654 167835233898927354) (.w4 166850088659522830 165864934829921562 183174894300763118 213856504283206350)) (.seq (.w4 149681880309764570 288025083163515682 86772613871639570 212448163101347814) (.w4 121388362298365838 319976367372835106 85642479084701738 206253046306507686)))) (.seq (.seq (.seq (.w4 201471824457176782 145316686039684698 282255417560209218 182613108286493750) (.w4 165019745430738714 193872188932560438 187116725090194578 202175095195506550)) (.seq (.w4 142502619162415570 208367686476435422 77199423916280886 289432990766534910) (.w4 13581384739788354 335307407456536286 96442252912562662 277894427930070682))) (.seq (.seq (.w4 275357296296137138 209071932016230794 142923268265549654 277326577515175474) (.w4 7111639203514514 129830674457756034 335315898800476630 282391254513817154)) (.seq (.w4 327712153108549710 259600242417894759 269306048152277110 310540186763333962) (.seq (.w4 96479252767384638 117026934672925554 73537599036525586 85500629153417262) (.w4 143200925040840862 61857658863682918 289430001391570942 142927219761418494)))))) (.seq (.seq (.seq (.seq (.w4 191198022069065274 277329124386215714 160939663898122738 327712161653134914) (.w4 97181969544941535 158690097553019170 21472540851241790 277332641959969786)) (.seq (.w4 352894027110898 54957991369704994 20338257137435458 208227150649556998) (.w4 160655805199095170 200066953265092374 146868187099105106 308752866060735802))) (.seq (.seq (.w4 127581645028530349 160797290027880862 27233522224530510 193448576174597286) (.w4 207944541967818442 55239474948937282 11898229982434806 282391782763470678)) (.seq (.w4 327712153108549710 131521739483877378 107180902661950070 6404752137948827) (.w4 308712025264556178 100841500704443058 252558132380240370 33566782326251318)))) (.seq (.seq (.seq (.w4 155727123954345126 159385568548556442 201329373275557482 282255413265634914) (.w4 277329124386215478 200486898125969906 142923543107276754 352069238726490)) (.seq (.w4 54957991369704994 20338257137435458 146865605726633990 327712153124410682) (.w4 279581906543154562 51589079169702710 140249217296044514 155729649495122970))) (.seq (.seq (.w4 318981871707558362 157001136044055230 209493667921991254 209071897844716926) (.w4 193448576340926294 207944541967818442 142923543107278402 69735650980208474)) (.seq (.w4 633604364369930 191196359913309738 193735153702344478 21472539970605030) (.seq (.w4 155730456840046418 305193257164411314 160517211028134590 160658975009084794) (.w4 151508826286266134 352894103392222 240911877674829346 0))))))))
def a24 : List (Nat × Nat) := [(1660,123155167912001),(1015,9298167900285148831761),(934,581893783033615416452963344531),(144,41875448788136276172382690601215336460),(1711,188590255558181983132059410758623383867681204290592780)]
noncomputable def s25 := ReplayFast.carry4 6 s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s24,ReplayFast.get4 s24 0) p24).1 a24 = true := by
  simp only [s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : ReplayFast.Good4 f s24) : ReplayFast.Good4 f s25 := ReplayFast.splice4 h ok24

def p25 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 160939672516500157 240911766001886306 281132391028953377 33707648548934022) (.w4 34415227376046514 29345452097077958 34450291362562062 267757996030890457)) (.seq (.w4 160516940369961546 160658975009084794 200490553143400214 34384558055297102) (.w4 308853282307638354 74241900686019362 277466516023740474 107175611262243182))) (.seq (.seq (.w4 192317848709960010 240876551563580766 160517211028131814 160658975009084794) (.w4 151508826286266134 146865605938319326 327712153124410682 140248889878877570)) (.seq (.w4 146445957563617770 233703062827374138 118575699960336862 160657746539647450) (.w4 161328947966714978 145031190931906758 128853771274888222 143064409444257330)))) (.seq (.seq (.seq (.w4 277472335923322266 211323255269691758 115760933044295282 207944541930328530) (.w4 55520958526325174 209072404591352610 352069392998230 191196359913309730)) (.seq (.w4 193735153702344478 27659625047365442 95780319847322074 158689582023905026) (.w4 126597500508769482 65935773229452494 289288151503407158 94087875155403718))) (.seq (.seq (.w4 87470984062634606 131521981323223466 277329455139326054 151508826286266866) (.w4 193448576262410206 633642975436634 209072404591347242 352069392998230)) (.seq (.w4 191196359913309730 209493663589275422 240879669651771390 129871863499264470) (.seq (.w4 153055375183774273 129835085391274910 352069431008034 193729634703705634) (.w4 200064174673041182 207944541967818442 151508255055614430 217615568234155998)))))) (.seq (.seq (.seq (.seq (.w4 201331125480523922 280560537580378155 208227026230641930 11652132635483990) (.w4 325040000504110749 160795726619938398 16537486097326962 7115277182111718)) (.seq (.w4 201184310481715202 209071932145997402 142501618472525514 200208433840590482) (.w4 125047502635862258 207944541946975950 327713145217422962 282249151198467650))) (.seq (.seq (.w4 243233226969781562 70414107608266 142502614986064074 320846639121502178) (.w4 342628312491035441 246928130482179210 146440717566682246 285908394682683882)) (.seq (.w4 201612596209714490 118015516037420414 125752448485887850 205410184696630970) (.w4 73961688580427746 143206624438067722 160939230148888398 202175747986233206)))) (.seq (.seq (.seq (.w4 200486786487357906 159385555752392478 191200491667006562 137718475491743286) (.w4 100841483544108258 201612596209716362 270957923681113770 100665601418660682)) (.seq (.w4 101967387860339342 322218739582831662 192599254969286942 149683697014088606) (.w4 146302814824371858 82547401104230838 107174554750491582 3873942534424678))) (.seq (.seq (.w4 201471854439108578 200066953441777242 142923543174782666 191196789406242534) (.w4 83671926575798046 85642363108920230 89163308749621302 114774520689133610)) (.seq (.w4 211317564442611190 160517275383435734 204286582833878394 137434355951767031) (.seq (.w4 307303125763169710 204286694302747790 135603411261131378 200205195651909686) (.w4 280843777588759835 158682718571921686 93526707608685394 209212626729637698))))))) (.seq (.seq (.seq (.seq (.seq (.w4 193448576225056370 233703062792113126 200485463650931158 62525484586569886) (.w4 58759621580226582 98171263782813914 209353394297573378 206255709256097622)) (.seq (.w4 208227348363548034 155729301715488742 277469874865645002 277329055634362734) (.w4 142923543107017202 7398074793789770 160657952735303282 327713145217423126))) (.seq (.seq (.w4 8092712970652391 158681778227707906 93522880793218078 149677920287400478) (.w4 87474544691844754 107179223173894118 22035804451047526 157001136095960698)) (.seq (.w4 93100092750499318 94086500704389274 205412658598055394 142923542964019722) (.w4 204286612779898454 208086288736130438 200064174673041182 193448576342890358)))) (.seq (.seq (.seq (.w4 207944541967818442 142502825445888478 161363882109472735 306607066026810914) (.w4 74241282200506170 83952465311762490 75654309472176462 121251516116702778)) (.seq (.w4 142922198812529106 207944541967818442 107494375217500638 144053196982394573) (.w4 160939234429834818 131630653593166946 83953530543999038 143201225778991578))) (.seq (.seq (.w4 70585885204950 3873942400208430 209071932198295126 233703062827241938) (.w4 200485463650931158 282249103896678354 193870681431807290 2367353861378378)) (.seq (.w4 2326839437239289 107457824921162094 160517249607603798 160658975009084794) (.seq (.w4 200490553143400214 129414903469936606 103094507445489206 26815059379163426) (.w4 143200924964291334 70585885196470 282255413265637354 277329124386215478)))))) (.seq (.seq (.seq (.seq (.w4 160939663898122738 151512206371917778 208367686528338926 77186176226882) (.w4 143201483226943550 226381114254236882 86070884903099878 212452595329207550)) (.seq (.w4 259029604391914686 247074545797107362 118575240332643030 201471824321384354) (.w4 208227026239297114 200064174673041206 142502610541811314 143907361191956446))) (.seq (.seq (.w4 160940449985793078 160656513806440002 317684088461534306 253405194475606134) (.w4 70375237820154 224969092038597654 208227026239297082 160517275384747830)) (.seq (.w4 151512206371919226 263255358415375342 233703062789622838 327712153124147670) (.seq (.w4 200064174673040962 143943657844838490 319265958104996705 149676923832044714) (.w4 143908451988736374 201470385460021394 160658975009085018 142502825290569494))))) (.seq (.seq (.seq (.w4 327710520984014814 287458439538708475 282253424504284098 151508817695937850) (.w4 197775748494330862 7117033539962394 193731262612046282 271981301805553438)) (.seq (.w4 16155745163744570 255091103341153033 136166365530492042 46940417093734178) (.w4 212168247199992478 320251197859893314 73545102569445666 136870783065591566))) (.seq (.seq (.w4 205408621376375474 43140522041090570 47078367300883958 201471824358999306) (.w4 204145944012330586 191200491681551746 147991638922958390 96901035764682750)) (.seq (.w4 193448576458232242 233703062749517486 153054374562697694 77236042854371798) (.seq (.w4 125471106862618633 73959811499494066 204002041038572306 211323573100680862) (.w4 2843 0 0 0))))))))
def a25 : List (Nat × Nat) := [(82,1272646792615428196538138083340),(2279,22931495386925848578158280516707647499),(724,126945623644130120090034338),(1015,1135030261265276945),(763,1008892638059372561),(1022,8264929555775672918033),(114,44432230057281638419898385),(1025,131779851142528144019587220),(548,10425785001643140038376572783411226),(710,1082028510744961731587508265107)]
noncomputable def s26 := ReplayFast.carry4 6 s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s25,ReplayFast.get4 s25 0) p25).1 a25 = true := by
  simp only [s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : ReplayFast.Good4 f s25) : ReplayFast.Good4 f s26 := ReplayFast.splice4 h ok25

def p26 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.w4 119138100275255305 204145944014555818 157804841404143278 27664015493767598) (.w4 140808039775015386 246645920957139362 271979545095771970 109989304334620450)) (.seq (.w4 77194514523029706 200064174673035578 96055580029160218 326023255840592126) (.seq (.w4 107457696081842142 233703062781104458 160517275376488926 207949640025970042) (.w4 160796199185976491 149683417901075755 27659625989475170 142503087328788650)))) (.seq (.seq (.w4 13581384716197426 282249370123436034 118574815196681530 153054949970087562) (.w4 204290413787939274 128288390456479954 277327582477488458 160517223800052210)) (.seq (.w4 327713587599185274 149677465226743359 114071649308049902 16119113283078186) (.seq (.w4 143908834528268722 193448576342890158 207944541967818442 142923268265939422) (.w4 142964104728350930 142923710686502605 160939436215308498 218322309310129250))))) (.seq (.seq (.seq (.w4 286048968752564170 25439510282961618 20760757392311149 493219072377726) (.w4 209489428653211650 300938328803317562 25403883361337358 197813267970202458)) (.seq (.w4 157837700987426626 102672707334640098 144610915443739510 39623957556565374) (.seq (.w4 160660306290746550 289426780244088598 327712032889050690 144649059131268950) (.w4 66077017492627817 39618275158072154 280138912266551422 69736321010047026)))) (.seq (.seq (.w4 55386594726969358 282395807009539618 154319263749440210 208227026224485986) (.seq (.w4 39623708446105430 147708403082400110 277326500319659786 160939663898122738) (.w4 161185762340054114 257065103600066362 197813083314131034 203583281718435674))) (.seq (.w4 78182065136799822 90004413502134282 125189635950579346 80996673032751162) (.seq (.w4 74382212949805306 147710146703330030 203723658535048790 193590250136082090) (.w4 211323693363434882 160519921000191602 156993877431620986 160660306290746550)))))) (.seq (.seq (.seq (.seq (.w4 200489384912295702 327711809467783666 24987438039666698 21326636486296282) (.w4 197811292553807394 146861873538340778 131244315771340978 73961370615220426)) (.seq (.w4 80293200345761838 204005129118484546 204286694387553882 202175851109750146) (.seq (.w4 193448576423628078 277326500319659110 4438142371959254 156999800240283682) (.w4 149680424339971926 136730469815264354 128853655528999534 160794884815261614)))) (.seq (.seq (.w4 26111556663316914 21322401668468738 193731386888487598 288869864766641950) (.w4 330663938104299986 207944542008445934 200489384766542302 282259033874176498)) (.seq (.w4 1302555319276858 22026733539098970 47219109103212022 25121648114335790) (.seq (.w4 193590645269267138 330663938118063490 207944542008445934 10771208899334622) (.w4 327714373615296546 10807707705352022 73537607630915817 205413882711314722))))) (.seq (.seq (.seq (.w4 201331116884820594 288869864766641838 330663938104299986 207944542008445934) (.w4 200489384766542302 191200491633842674 202214587365266998 203722223844524713)) (.seq (.w4 225681094667866594 351863062593802 197808114040374826 208086288744128346) (.seq (.w4 330663938118194974 207944542008445934 200489384766542302 191200491633842674) (.w4 327711809467782710 114774920290276919 310403314591272042 147424435812929454)))) (.seq (.seq (.w4 32160661485721410 141234985213697534 19922431356767350 209212188642971634) (.seq (.w4 39622123535669054 289431010944946542 277326500280732406 160939663898122738) (.w4 160516012588209730 64952273179055482 54997582409957378 161078975575956277))) (.seq (.w4 112382889640271894 74382212949936182 279579429452976418 15412883139926286) (.seq (.w4 127580107299946514 282391456211340022 59468317046150886 10772523292231310) (.w4 143200882019733518 193590649565288022 180458882 0)))))))
def a26 : List (Nat × Nat) := [(682,1332092398680608547117131358355),(763,123155167911953),(1421,6125842350034581091824804114415640),(1376,1165226097831662166253027109376162278252349948383440569860443315307963441027809933765838679755123501039730694)]
noncomputable def s27 := ReplayFast.carry4 6 s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s26,ReplayFast.get4 s26 0) p26).1 a26 = true := by
  simp only [s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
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
  let v : Nat := (if page < 37 then (if page < 18 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x28165028a049408280e5018a02940428065008a00940027fe4ff89fe93fc27f64fe89fc93f827ee4fd89fa93f427e64fc89f893f027de321463b8c6b17fa2d545470a8514c62224333850f0a0a11b0227843c0856103020503ce07140e241c402d703da07880cc816e026004b809200d400c0006800c8018 else 0x28965128a249448288e5118a22944428865108a209440287e50f8a1e943c287650e8a1c9438286e50d8a1a9434286650c8a189430285e50b8a16942c285650a8a149428284e5098a12942428465088a109420283e5078a0e941c28365068a0c9418282e5058a0a941428265048a089410281e5038a06940c) else (if page < 3 then 0x29165228a449488290e5218a42948429065208a40948028fe51f8a3e947c28f651e8a3c947828ee51d8a3a947428e651c8a38947028de51b8a36946c28d651a8a34946828ce5198a32946428c65188a30946028be5178a2e945c28b65168a2c945828ae5158a2a945428a65148a289450289e5138a26944c else 0x29965328a6494c8298e5318a6294c429865308a6094c0297e52f8a5e94bc297652e8a5c94b8296e52d8a5a94b4296652c8a5894b0295e52b8a5694ac295652a8a5494a8294e5298a5294a429465288a5094a0293e5278a4e949c29365268a4c9498292e5258a4a949429265248a489490291e5238a46948c)) else (if page < 6 then (if page < 5 then 0x2a165428a8495082a0e5418a8295042a065408a80950029fe53f8a7e94fc29f653e8a7c94f829ee53d8a7a94f429e653c8a7894f029de53b8a7694ec29d653a8a7494e829ce5398a7294e429c65388a7094e029be5378a6e94dc29b65368a6c94d829ae5358a6a94d429a65348a6894d0299e5338a6694cc else 0x2a965528aa495482a8e5518aa295442a865508aa095402a7e54f8a9e953c2a7654e8a9c95382a6e54d8a9a95342a6654c8a9895302a5e54b8a96952c2a5654a8a9495282a4e5498a9295242a465488a9095202a3e5478a8e951c2a365468a8c95182a2e5458a8a95142a265448a8895102a1e5438a86950c) else (if page < 7 then 0x2b165628ac495882b0e5618ac295842b065608ac095802afe55f8abe957c2af655e8abc95782aee55d8aba95742ae655c8ab895702ade55b8ab6956c2ad655a8ab495682ace5598ab295642ac65588ab095602abe5578aae955c2ab65568aac95582aae5558aaa95542aa65548aa895502a9e5538aa6954c else (if page < 8 then 0x2b965728ae495c82b8e5718ae295c42b865708ae095c02b7e56f8ade95bc2b7656e8adc95b82b6e56d8ada95b42b6656c8ad895b02b5e56b8ad695ac2b5656a8ad495a82b4e5698ad295a42b465688ad095a02b3e5678ace959c2b365668acc95982b2e5658aca95942b265648ac895902b1e5638ac6958c else 0x2c165828b0496082c0e5818b0296042c065808b0096002bfe57f8afe95fc2bf657e8afc95f82bee57d8afa95f42be657c8af895f02bde57b8af695ec2bd657a8af495e82bce5798af295e42bc65788af095e02bbe5778aee95dc2bb65768aec95d82bae5758aea95d42ba65748ae895d02b9e5738ae695cc)))) else (if page < 13 then (if page < 11 then (if page < 10 then 0x2c965928b2496482c8e5918b2296442c865908b2096402c7e58f8b1e963c2c7658e8b1c96382c6e58d8b1a96342c6658c8b1896302c5e58b8b16962c2c5658a8b1496282c4e5898b1296242c465888b1096202c3e5878b0e961c2c365868b0c96182c2e5858b0a96142c265848b0896102c1e5838b06960c else 0x2d185a2cb4516892d105a1cb4316852d085a0cb4116812d0059fcb3f167d2cf859ecb3d16792cf059dcb3b16752ce859ccb3916712ce059bcb37166d2cd859acb3516692cd0599cb3316652cc8598cb3116612cc05978b2e965c2cb65968b2c96582cae5958b2a96542ca65948b2896502c9e5938b26964c) else (if page < 12 then 0x2d985b2cb6516c92d905b1cb6316c52d885b0cb6116c12d805afcb5f16bd2d785aecb5d16b92d705adcb5b16b52d685accb5916b12d605abcb5716ad2d585aacb5516a92d505a9cb5316a52d485a8cb5116a12d405a7cb4f169d2d385a6cb4d16992d305a5cb4b16952d285a4cb4916912d205a3cb47168d else 0x2e185c2cb8517092e105c1cb8317052e085c0cb8117012e005bfcb7f16fd2df85becb7d16f92df05bdcb7b16f52de85bccb7916f12de05bbcb7716ed2dd85bacb7516e92dd05b9cb7316e52dc85b8cb7116e12dc05b7cb6f16dd2db85b6cb6d16d92db05b5cb6b16d52da85b4cb6916d12da05b3cb6716cd)) else (if page < 15 then (if page < 14 then 0x2e985d2cba517492e905d1cba317452e885d0cba117412e805cfcb9f173d2e785cecb9d17392e705cdcb9b17352e685cccb9917312e605cbcb97172d2e585cacb9517292e505c9cb9317252e485c8cb9117212e405c7cb8f171d2e385c6cb8d17192e305c5cb8b17152e285c4cb8917112e205c3cb87170d else 0x2f185e2cbc517892f105e1cbc317852f085e0cbc117812f005dfcbbf177d2ef85decbbd17792ef05ddcbbb17752ee85dccbb917712ee05dbcbb7176d2ed85dacbb517692ed05d9cbb317652ec85d8cbb117612ec05d7cbaf175d2eb85d6cbad17592eb05d5cbab17552ea85d4cba917512ea05d3cba7174d) else (if page < 16 then 0x2f9a5f30be597ca2f925f20be397c62f8a5f10be197c22f825f00bdf97be2f7a5ef0bdd97ba2f725ee0bdb97b62f6a5ed0bd997b22f625ec0bd797ae2f5a5eb0bd597aa2f525ea0bd397a62f4a5e90bd197a22f425e80bcf979d2f385e6cbcd17992f305e5cbcb17952f285e4cbc917912f205e3cbc7178d else (if page < 17 then 0x301a6030c05980a30126020c039806300a6010c01980230026000bff97fe2ffa5ff0bfd97fa2ff25fe0bfb97f62fea5fd0bf997f22fe25fc0bf797ee2fda5fb0bf597ea2fd25fa0bf397e62fca5f90bf197e22fc25f80bef97de2fba5f70bed97da2fb25f60beb97d62faa5f50be997d22fa25f40be797ce else 0x309a6130c25984a30926120c239846308a6110c21984230826100c1f983e307a60f0c1d983a307260e0c1b9836306a60d0c199832306260c0c17982e305a60b0c15982a305260a0c139826304a6090c11982230426080c0f981e303a6070c0d981a30326060c0b9816302a6050c09981230226040c07980e))))) else (if page < 27 then (if page < 22 then (if page < 20 then (if page < 19 then 0x311e6238c46988c31166228c449888310e6218c42988431066208c40988030fe61f8c3e987c30f461e4c3c187730ec61d4c3a187330e461c4c38186f30dc61b0c35986a30d261a0c33986630ca6190c31986230c26180c2f985e30ba6170c2d985a30b26160c2b985630aa6150c29985230a26140c27984e else 0x319e6338c6698cc31966328c6498c8318e6318c6298c431866308c6098c0317e62f8c5e98bc317662e8c5c98b8316e62d8c5a98b4316662c8c5898b0315e62b8c5698ac315662a8c5498a8314e6298c5298a431466288c5098a0313e6278c4e989c31366268c4c9898312e6258c4a989431266248c489890) else (if page < 21 then 0x321e6438c86990c32166428c849908320e6418c82990432066408c80990031fe63f8c7e98fc31f663e8c7c98f831ee63d8c7a98f431e663c8c7898f031de63b8c7698ec31d663a8c7498e831ce6398c7298e431c66388c7098e031be6378c6e98dc31b66368c6c98d831ae6358c6a98d431a66348c6898d0 else 0x329e6538ca6994c32966528ca49948328e6518ca2994432866508ca09940327e64f8c9e993c327664e8c9c9938326e64d8c9a9934326664c8c989930325e64b8c96992c325664a8c949928324e6498c92992432466488c909920323e6478c8e991c32366468c8c9918322e6458c8a991432266448c889910)) else (if page < 24 then (if page < 23 then 0x331e6638cc6998c33166628cc49988330e6618cc2998433066608cc0998032fe65f8cbe997c32f665e8cbc997832ee65d8cba997432e665c8cb8997032de65b8cb6996c32d665a8cb4996832ce6598cb2996432c66588cb0996032be6578cae995c32b66568cac995832ae6558caa995432a66548ca89950 else 0x339e6738ce699cc33966728ce499c8338e6718ce299c433866708ce099c0337e66f8cde99bc337666e8cdc99b8336e66d8cda99b4336666c8cd899b0335e66b8cd699ac335666a8cd499a8334e6698cd299a433466688cd099a0333e6678cce999c33366668ccc9998332e6658cca999433266648cc89990) else (if page < 25 then 0x341e6838d069a0c34166828d049a08340e6818d029a0434066808d009a0033fe67f8cfe99fc33f667e8cfc99f833ee67d8cfa99f433e667c8cf899f033de67b8cf699ec33d667a8cf499e833ce6798cf299e433c66788cf099e033be6778cee99dc33b66768cec99d833ae6758cea99d433a66748ce899d0 else (if page < 26 then 0x349e6938d269a4c34966928d249a48348e6918d229a4434866908d209a40347e68f8d1e9a3c347668e8d1c9a38346e68d8d1a9a34346668c8d189a30345e68b8d169a2c345668a8d149a28344e6898d129a2434466888d109a20343e6878d0e9a1c34366868d0c9a18342e6858d0a9a1434266848d089a10 else 0x351e6a38d469a8c35166a28d449a88350e6a18d429a8435066a08d409a8034fe69f8d3e9a7c34f669e8d3c9a7834ee69d8d3a9a7434e669c8d389a7034de69b8d369a6c34d669a8d349a6834ce6998d329a6434c66988d309a6034be6978d2e9a5c34b66968d2c9a5834ae6958d2a9a5434a66948d289a50)))) else (if page < 32 then (if page < 29 then (if page < 28 then 0x359e6b38d669acc35966b28d649ac8358e6b18d629ac435866b08d609ac0357e6af8d5e9abc35766ae8d5c9ab8356e6ad8d5a9ab435666ac8d589ab0355e6ab8d569aac35566aa8d549aa8354e6a98d529aa435466a88d509aa0353e6a78d4e9a9c35366a68d4c9a98352e6a58d4a9a9435266a48d489a90 else 0x361e6c38d869b0c36166c28d849b08360e6c18d829b0436066c08d809b0035fe6bf8d7e9afc35f66be8d7c9af835ee6bd8d7a9af435e66bc8d789af035de6bb8d769aec35d66ba8d749ae835ce6b98d729ae435c66b88d709ae035be6b78d6e9adc35b66b68d6c9ad835ae6b58d6a9ad435a66b48d689ad0) else (if page < 30 then 0x369e6d38da69b4c36966d28da49b48368e6d18da29b4436866d08da09b40367e6cf8d9e9b3c36766ce8d9c9b38366e6cd8d9a9b3436666cc8d989b30365e6cb8d969b2c36566ca8d949b28364e6c98d929b2436466c88d909b20363e6c78d8e9b1c36366c68d8c9b18362e6c58d8a9b1436266c48d889b10 else (if page < 31 then 0x371e6e38dc69b8c37166e28dc49b88370e6e18dc29b8437066e08dc09b8036fe6df8dbe9b7c36f66de8dbc9b7836ee6dd8dba9b7436e66dc8db89b7036de6db8db69b6c36d66da8db49b6836ce6d98db29b6436c66d88db09b6036be6d78dae9b5c36b66d68dac9b5836ae6d58daa9b5436a66d48da89b50 else 0x379e6f38de69bcc37966f28de49bc8378e6f18de29bc437866f08de09bc0377e6ef8dde9bbc37766ee8ddc9bb8376e6ed8dda9bb437666ec8dd89bb0375e6eb8dd69bac37566ea8dd49ba8374e6e98dd29ba437466e88dd09ba0373e6e78dce9b9c37366e68dcc9b98372e6e58dca9b9437266e48dc89b90))) else (if page < 34 then (if page < 33 then 0x381e7038e069c0c38167028e049c08380e7018e029c0438067008e009c0037fe6ff8dfe9bfc37f66fe8dfc9bf837ee6fd8dfa9bf437e66fc8df89bf037de6fb8df69bec37d66fa8df49be837ce6f98df29be437c66f88df09be037be6f78dee9bdc37b66f68dec9bd837ae6f58dea9bd437a66f48de89bd0 else 0x389e7138e269c4c38967128e249c48388e7118e229c4438867108e209c40387e70f8e1e9c3c387670e8e1c9c38386e70d8e1a9c34386670c8e189c30385e70b8e169c2c385670a8e149c28384e7098e129c2438467088e109c20383e7078e0e9c1c38367068e0c9c18382e7058e0a9c1438267048e089c10) else (if page < 35 then 0x3920723ce471c8d3918722ce451c893910721ce431c853908720ce411c81390071fce3f1c7d38f871ece3d1c7938f071dce3b1c7538e871cce391c7138e071bce371c6d38d871ace351c6938d0719ce331c6538c8718ce311c6138c0717ce2f1c5d38b8716ce2d1c5938b0715ce2b1c5538a87148e289c50 else (if page < 36 then 0x39a47344e681ccf399c7334e661ccb39947324e641cc7398c7314e621cc339847304e601cbf397c72f4e5d9cba397272e0e5b9cb6396a72d0e599cb2396272c0e579cae395a72b0e559ca93950729ce531ca53948728ce511ca13940727ce4f1c9d3938726ce4d1c993930725ce4b1c953928724ce491c91 else 0x3a267448e889d103a1e7438e869d0c3a167428e849d083a0e7418e829d043a067408e809d0039fe73f8e7e9cfc39f673e8e7c9cf839ee73d8e7a9cf439e673c8e789cf039de73b8e769cec39d673a8e749ce839ce7398e729ce439c67388e709ce039be7378e6e9cdc39b67368e6c9cd739ac7354e6a1cd3)))))) else (if page < 56 then (if page < 46 then (if page < 41 then (if page < 39 then (if page < 38 then 0x3aa67548ea89d503a9e7538ea69d4c3a967528ea49d483a8e7518ea29d443a867508ea09d403a7e74f8e9e9d3c3a7674e8e9c9d383a6e74d8e9a9d343a6674c8e989d303a5e74b8e969d2c3a5674a8e949d283a4e7498e929d243a467488e909d203a3e7478e8e9d1c3a367468e8c9d183a2e7458e8a9d14 else 0x3b267648ec89d903b1e7638ec69d8c3b167628ec49d883b0e7618ec29d843b067608ec09d803afe75f8ebe9d7c3af675e8ebc9d783aee75d8eba9d743ae675c8eb89d703ade75b8eb69d6c3ad675a8eb49d683ace7598eb29d643ac67588eb09d603abe7578eae9d5c3ab67568eac9d583aae7558eaa9d54) else (if page < 40 then 0x3ba67748ee89dd03b9e7738ee69dcc3b967728ee49dc83b8e7718ee29dc43b867708ee09dc03b7e76f8ede9dbc3b7676e8edc9db83b6e76d8eda9db43b6676c8ed89db03b5e76b8ed69dac3b5676a8ed49da83b4e7698ed29da43b467688ed09da03b3e7678ece9d9c3b367668ecc9d983b2e7658eca9d94 else 0x3c267848f089e103c1e7838f069e0c3c167828f049e083c0e7818f029e043c067808f009e003bfe77f8efe9dfc3bf677e8efc9df83bee77d8efa9df43be677c8ef89df03bde77b8ef69dec3bd677a8ef49de83bce7798ef29de43bc67788ef09de03bbe7778eee9ddc3bb67768eec9dd83bae7758eea9dd4)) else (if page < 43 then (if page < 42 then 0x3ca67948f289e503c9e7938f269e4c3c967928f249e483c8e7918f229e443c867908f209e403c7e78f8f1e9e3c3c7678e8f1c9e383c6e78d8f1a9e343c6678c8f189e303c5e78b8f169e2c3c5678a8f149e283c4e7898f129e243c467888f109e203c3e7878f0e9e1c3c367868f0c9e183c2e7858f0a9e14 else 0x3d287a4cf491e913d207a3cf471e8d3d187a2cf451e893d107a1cf431e853d087a0cf409e803cfe79f8f3e9e7c3cf679e8f3c9e783cee79d8f3a9e743ce679c8f389e703cde79b8f369e6c3cd679a8f349e683cce7998f329e643cc67988f309e603cbe7978f2e9e5c3cb67968f2c9e583cae7958f2a9e54) else (if page < 44 then 0x3daa7b50f699ed23da27b40f679ece3d9a7b30f659eca3d927b20f639ec63d8a7b10f619ec23d827b00f5f9ebe3d7a7af0f5d9eba3d727ae0f5b9eb63d6a7ad0f591eb13d607abcf571ead3d587aacf551ea93d507a9cf531ea53d487a8cf511ea13d407a7cf4f1e9d3d387a6cf4d1e993d307a5cf4b1e95 else (if page < 45 then 0x3e2a7c50f899f123e227c40f879f0e3e1a7c30f859f0a3e127c20f839f063e0a7c10f819f023e027c00f7f9efe3dfa7bf0f7d9efa3df27be0f7b9ef63dea7bd0f799ef23de27bc0f779eee3dda7bb0f759eea3dd27ba0f739ee63dca7b90f719ee23dc27b80f6f9ede3dba7b70f6d9eda3db27b60f6b9ed6 else 0x3eaa7d50fa99f523ea27d40fa79f4e3e9a7d30fa59f4a3e927d20fa39f463e8a7d10fa19f423e827d00f9f9f3e3e7a7cf0f9d9f3a3e727ce0f9b9f363e6a7cd0f999f323e627cc0f979f2e3e5a7cb0f959f2a3e527ca0f939f263e4a7c90f919f223e427c80f8f9f1e3e3a7c70f8d9f1a3e327c60f8b9f16)))) else (if page < 51 then (if page < 48 then (if page < 47 then 0x3f2a7e50fc99f923f227e40fc79f8e3f1a7e30fc59f8a3f127e20fc39f863f0a7e10fc19f823f027e00fbf9f7e3efa7df0fbd9f7a3ef27de0fbb9f763eea7dd0fb99f723ee27dc0fb79f6e3eda7db0fb59f6a3ed27da0fb39f663eca7d90fb19f623ec27d80faf9f5e3eba7d70fad9f5a3eb27d60fab9f56 else 0x3faa7f50fe99fd23fa27f40fe79fce3f9a7f30fe59fca3f927f20fe39fc63f8a7f10fe19fc23f827f00fdf9fbe3f7a7ef0fdd9fba3f727ee0fdb9fb63f6a7ed0fd99fb23f627ec0fd79fae3f5a7eb0fd59faa3f527ea0fd39fa63f4a7e90fd19fa23f427e80fcf9f9e3f3a7e70fcd9f9a3f327e60fcb9f96) else (if page < 49 then 0x402c805500a201340248045008200f401c8035006200b401480250042007400c8011001a00240028000fff9ffe3ffa7ff0ffd9ffa3ff27fe0ffb9ff63fea7fd0ff99ff23fe27fc0ff79fee3fda7fb0ff59fea3fd27fa0ff39fe63fca7f90ff19fe23fc27f80fef9fde3fba7f70fed9fda3fb27f60feb9fd6 else (if page < 50 then 0x40ac815502a205340a48145028204f409c8135026204b409481250242047408c8115022204340848105020203f407c80f501e203b407480e501c2037406c80d501a2033406480c5018202f405c80b5016202b405480a50142027404c8095012202340448085010201f403c807500e201b4034806500c2017 else 0x412c825504a209341248245048208f411c8235046208b411482250442087410c8215042208341048205040207f40fc81f503e207b40f481e503c207740ec81d503a207340e481c5038206f40dc81b5036206b40d481a5034206740cc8195032206340c48185030205f40bc817502e205b40b4816502c2057))) else (if page < 53 then (if page < 52 then 0x41b0835d06b20d541a8834d06920d141a0833d06720cd4198832d06520c8418e8319062a0c441868309060a0c0417e82f905ea0bc417682e905ca0b8416e82d905aa0b4416682c9058a0b0415e82b9056a0ac415682a9054a0a8414e8299052a0a441468289050a0a0413e827904e209b4134826504c2097 else 0x4230845d08b21154228844d08921114220843d087210d4218842d08521094210841d08321054208840d0812101420083fd07f20fd41f883ed07d20f941f083dd07b20f541e883cd07920f141e083bd07720ed41d883ad07520e941d0839d07320e541c8838d07120e141c0837d06f20dd41b8836d06d20d9) else (if page < 54 then 0x42b285610aba15642aa85510a9a15242a285410a7a14e429a85310a5a14a429285210a3a146428a85110a1a1424282850109fa13e427a84f109da13a427284e109ba136426a84d1099a132426284c1097a12e425a84b1095a12a4250849d09321254248848d09121214240847d08f211d4238846d08d2119 else (if page < 55 then 0x433286610cba196432a86510c9a192432286410c7a18e431a86310c5a18a431286210c3a186430a86110c1a182430286010bfa17e42fa85f10bda17a42f285e10bba17642ea85d10b9a17242e285c10b7a16e42da85b10b5a16a42d285a10b3a16642ca85910b1a16242c285810afa15e42ba85710ada15a else 0x43b487650ec21d743ac87550ea21d343a487450e821cf439c87350e621cb439487250e421c7438c87150e221c3438487050e021bf437c86f50de21bb437486e10dba1b6436a86d10d9a1b2436286c10d7a1ae435a86b10d5a1aa435286a10d3a1a6434a86910d1a1a2434286810cfa19e433a86710cda19a))))) else (if page < 65 then (if page < 60 then (if page < 58 then (if page < 57 then 0x4438886d10d22194430885d10b22154428884d10922114420883d107220d4418882d10522094410881d10322054408880d1012201440087fd0ff21fd43f887ed0fd21f943f087dd0fb21f543e687c90f8a1f043de87b90f6a1ec43d687a90f421e743cc87950f221e343c487850f021df43bc87750ee21db else 0x44bc897512e225b44b4896512c225744ac8955129a25244a28941127a24e449a8931125a24a44928921123a246448a8911121a2424482890111fa23e447a88f111da23a447288dd11b2235446888cd1192231446088bd117222d445888ad11522294450889d11322254448888d11122214440887d10f221d) else (if page < 59 then 0x45488a8d150229f453c8a7514e229b45328a6114ba296452a8a51149a29245228a41147a28d45188a2d145228945108a1d143228545088a0d1412281450089fd13f227d44f889ed13d227944f089dd13b227544e889cd139227144e089bd137226d44d889ad135226944d0899d133226544c68989130a260 else 0x45d08b99172a2e445c48b8517022df45bc8b7516e22db45b48b6516c22d745ac8b5516a22d345a48b4516822cf459c8b3516622cb45948b2516422c6458a8b11161a2c245828b0115fa2be457a8af115da2ba45728ae115ba2b645688acd15922b145608abd15722ad45588aad15522a945508a9d15322a5)) else (if page < 62 then (if page < 61 then 0x46508c9d193232546488c8d191232146408c7d18f231d46388c6d18d231946308c5d18b231546288c4d189231146208c3d187230d46188c2d185230946108c1d183230546088c0d181230146008bfd17f22fd45f88bed17d22f945f08bdd17b22f545e88bcd17922f145e08bbd17722ed45d88bad17522e9 else 0x46d08d9d1b3236546c88d8d1b1236146c08d7d1af235d46b88d6d1ad235946b08d5d1ab235546a88d4d1a9235146a08d3d1a7234d46988d2d1a5234946908d1d1a3234546888d0d1a1234146808cfd19f233d46788ced19d233946708cdd19b233546688ccd199233146608cbd197232d46588cad1952329) else (if page < 63 then 0x47588ead1d523a947508e9d1d323a547488e8d1d123a147408e7d1cf239d47388e6d1cca398472e8e591caa39447268e491c8a390471e8e391c6a38c47168e291c4a388470e8e191c2a38447068e091c0a37f46fc8df51be237b46f48de11bba37646ea8dcd1b9237146e08dbd1b7236d46d88dad1b52369 else (if page < 64 then 0x47d88fad1f523e947d08f9d1f323e547c88f8d1f123e147c08f7d1ef23dd47b88f6d1ed23d947b08f5d1eb23d547a88f4d1e923d147a08f3d1e723cd47988f2d1e523c947908f1d1e323c547888f0d1e123c147808efd1df23bd47788eed1dd23b947708edd1db23b547688ecd1d923b147608ebd1d723ad else 0x485a90b1215a42a485290a1213a426484a9091211a4224842908120fa41e483a907120da41a4832906120ba4164828904d20924114820903d207240d4818902d20524094810901d20324054808900d201240148008ffd1ff23fd47f88fed1fd23f947f08fdd1fb23f547e88fcd1f923f147e08fbd1f723ed)))) else (if page < 70 then (if page < 67 then (if page < 66 then 0x48e491c5238246f48dc91b5236246b48d491a1233a46648ca9191231a46248c2918122fa45e48ba917122da45a48b2916122ba45648aa9151229a45248a29141227244d4898912d224a448488e9119222a44448869109220a440487e90f921ea43c487690e921c2437486c90d1219a432486290c1217a42e else 0x496892cd25924b1496092bd25724ad495892ad254a4a8494e9299252a4a449469289250a4a0493e927924ea49c4936926924ca498492e925924aa49449269249248a490491e9239246a48c49169229244a488490e9219242a48449069209240a48048fe91f923ea47b48f491e523c247748ec91d523a2473) else (if page < 68 then 0x49e893cd27924f149e093bd27724ed49d893ad27524e949d0939d27324e549c8938d27124e149c0937d26f24dd49b8936d26d24d949b0935d26b24d549a8934d26924d149a0933d26724cd4998932d26524c94990931d26324c54988930d26124c1498092fd25f24bd497892ed25d24b9497092dd25b24b5 else (if page < 69 then 0x4a6894cd29925314a6094bd297252d4a5894ad29525294a50949d29325254a48948d29125214a40947d28f251d4a38946d28d25194a30945d28b25154a28944d28925114a20943d287250d4a18942d28525094a10941d28325054a08940d28125014a0093fd27f24fd49f893ed27d24f949f093dd27b24f5 else 0x4ae895cd2b925714ae095bd2b7256d4ad895ad2b525694ad0959d2b325654ac8958d2b125614ac0957d2af255d4ab8956d2ad25594ab0955d2ab25554aa8954d2a925514aa0953d2a7254d4a98952d2a525494a90951d2a325454a88950d2a125414a8094fd29f253d4a7894ed29d25394a7094dd29b2535))) else (if page < 72 then (if page < 71 then 0x4b8a97112e025bf4b7c96f52de25ba4b7296e12dba5b64b6896c92d7a5ad4b5896ad2d525a94b50969d2d2a5a44b4696892d0a59e4b3296612cba5964b2a96512c9a5924b2296412c7a58e4b1a96312c5a58a4b1296212c3a5864b0a96112c1a5814b0095fd2bf257d4af895ed2bd25794af095dd2bb2575 else 0x583aaeb93dc2ccd5c26bebd71526e45a30b42d6e9a85e5cd0afed5fcaa534f10b2a143fa7c954b6b0d16bf2bf85b78af0574aa79f5ff0a659731aa295cb29c8934b2e455a2499ad38aabd55bccb01d68eabf55e6abf516aba5e24bbe975d2eb25d44ba697492e8a5cf4b9c97352e625ca4b9297212e3a5c6) else (if page < 73 then 0x5954b5d17692e6e4e38a6e1398af95516ebf1151b2d025e72adc13ed2ed65a92bc497e0ade35e78a30540a26745e7cba996c62cc95ea4a19573daf1359acaeb55cba6625f86b1d552d2dc950449f096112ca2507cb42971f268f4f4a9ed163baf7f5ac6b53d3baa8805144a155610a7cb583ca95d52b2c25 else (if page < 74 then 0x4f54b5d56472f0e550caa315e2a7df5348aae9711a71357d4a1f5660a9b654d29c85699abd24e729d3d55e2caf52269ca93992fb94e2ca6b16daacc85f6caab17a52f935f24a6c978a2a03537ab3c577aac9a4e78a9b9536a710555cae55621ad5f5172b92573d2a8b5b32aa6966c2a9758ecaa6d549acb7 else 0x15d4abd65288a3cd487aa4a4d76a475798269b53deb315376274d4eb29b897e3aefb54889b4d791292b4e12bbf969daa5250369aad4d3a9395c40bded754aae455c4bbe536fae6f)))))))
  (v >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := outDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet) i)
noncomputable def outRhs (i : Nat) : Nat :=
  let r := outRef i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r)
  else if r<9801 then prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet) (r-5054)) else get4 s27 (r-9801)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg1 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg2 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg3 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg4 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg5 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg6 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg7 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg8 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg9 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg10 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg11 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg12 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg13 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg14 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg15 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg16 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg17 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg18 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg19 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg20 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg21 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg22 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg23 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg24 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg25 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg26 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg27 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg28 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg29 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg30 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg31 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg32 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg33 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg34 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg35 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg36 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg37 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg38 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg39 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg40 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg41 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg42 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg43 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg44 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg45 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg46 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg47 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg48 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg49 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg50 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg51 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg52 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg53 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg54 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg55 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg56 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg57 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg58 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg59 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg60 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg61 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg62 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg63 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg65 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg66 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg67 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg68 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg69 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg70 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg71 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg72 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg73 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg74 : ∀ i : Fin 38, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outEq (i : Nat) (hi : i<4774) : wantedMask i=outRhs i := by
  by_cases he0_37 : i<2368
  · by_cases he0_18 : i<1152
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
      · by_cases he9_13 : i<832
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
        · by_cases he13_15 : i<960
          · by_cases he13_14 : i<896
            · have h := outPg13 ⟨i-832,by omega⟩
              rw [show 832+(i-832)=i by omega] at h
              exact h
            · have h := outPg14 ⟨i-896,by omega⟩
              rw [show 896+(i-896)=i by omega] at h
              exact h
          · by_cases he15_16 : i<1024
            · have h := outPg15 ⟨i-960,by omega⟩
              rw [show 960+(i-960)=i by omega] at h
              exact h
            · by_cases he16_17 : i<1088
              · have h := outPg16 ⟨i-1024,by omega⟩
                rw [show 1024+(i-1024)=i by omega] at h
                exact h
              · have h := outPg17 ⟨i-1088,by omega⟩
                rw [show 1088+(i-1088)=i by omega] at h
                exact h
    · by_cases he18_27 : i<1728
      · by_cases he18_22 : i<1408
        · by_cases he18_20 : i<1280
          · by_cases he18_19 : i<1216
            · have h := outPg18 ⟨i-1152,by omega⟩
              rw [show 1152+(i-1152)=i by omega] at h
              exact h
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
      · by_cases he27_32 : i<2048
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
            · by_cases he30_31 : i<1984
              · have h := outPg30 ⟨i-1920,by omega⟩
                rw [show 1920+(i-1920)=i by omega] at h
                exact h
              · have h := outPg31 ⟨i-1984,by omega⟩
                rw [show 1984+(i-1984)=i by omega] at h
                exact h
        · by_cases he32_34 : i<2176
          · by_cases he32_33 : i<2112
            · have h := outPg32 ⟨i-2048,by omega⟩
              rw [show 2048+(i-2048)=i by omega] at h
              exact h
            · have h := outPg33 ⟨i-2112,by omega⟩
              rw [show 2112+(i-2112)=i by omega] at h
              exact h
          · by_cases he34_35 : i<2240
            · have h := outPg34 ⟨i-2176,by omega⟩
              rw [show 2176+(i-2176)=i by omega] at h
              exact h
            · by_cases he35_36 : i<2304
              · have h := outPg35 ⟨i-2240,by omega⟩
                rw [show 2240+(i-2240)=i by omega] at h
                exact h
              · have h := outPg36 ⟨i-2304,by omega⟩
                rw [show 2304+(i-2304)=i by omega] at h
                exact h
  · by_cases he37_56 : i<3584
    · by_cases he37_46 : i<2944
      · by_cases he37_41 : i<2624
        · by_cases he37_39 : i<2496
          · by_cases he37_38 : i<2432
            · have h := outPg37 ⟨i-2368,by omega⟩
              rw [show 2368+(i-2368)=i by omega] at h
              exact h
            · have h := outPg38 ⟨i-2432,by omega⟩
              rw [show 2432+(i-2432)=i by omega] at h
              exact h
          · by_cases he39_40 : i<2560
            · have h := outPg39 ⟨i-2496,by omega⟩
              rw [show 2496+(i-2496)=i by omega] at h
              exact h
            · have h := outPg40 ⟨i-2560,by omega⟩
              rw [show 2560+(i-2560)=i by omega] at h
              exact h
        · by_cases he41_43 : i<2752
          · by_cases he41_42 : i<2688
            · have h := outPg41 ⟨i-2624,by omega⟩
              rw [show 2624+(i-2624)=i by omega] at h
              exact h
            · have h := outPg42 ⟨i-2688,by omega⟩
              rw [show 2688+(i-2688)=i by omega] at h
              exact h
          · by_cases he43_44 : i<2816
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
      · by_cases he46_51 : i<3264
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
            · by_cases he54_55 : i<3520
              · have h := outPg54 ⟨i-3456,by omega⟩
                rw [show 3456+(i-3456)=i by omega] at h
                exact h
              · have h := outPg55 ⟨i-3520,by omega⟩
                rw [show 3520+(i-3520)=i by omega] at h
                exact h
    · by_cases he56_65 : i<4160
      · by_cases he56_60 : i<3840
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
            · have h := outPg59 ⟨i-3776,by omega⟩
              rw [show 3776+(i-3776)=i by omega] at h
              exact h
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
      · by_cases he65_70 : i<4480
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

end CollectiveLeaf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  unfold OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2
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
